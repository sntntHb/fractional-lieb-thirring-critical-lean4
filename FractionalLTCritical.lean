/-
Formalization of the finite-dimensional algebraic, variational, spectral,
and matrix-majorization theorems underlying the resolution of the critical 1D
fractional Lieb-Thirring one-particle-constant question (Frank 2020, Section 5.3).

Zero external imports (Lean 4.36.0 Init only).
Only standard axioms: [propext, Classical.choice, Quot.sound].
-/

namespace FractionalLTCritical

/-- Linearly ordered commutative field axioms. -/
class LinOrdField (F : Type) where
  zero : F
  one : F
  add : F -> F -> F
  neg : F -> F
  mul : F -> F -> F
  inv : F -> F
  le : F -> F -> Prop
  lt : F -> F -> Prop
  add_assoc : ∀ a b c : F, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : F, add a b = add b a
  zero_add : ∀ a : F, add zero a = a
  add_left_neg : ∀ a : F, add (neg a) a = zero
  mul_assoc : ∀ a b c : F, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : F, mul a b = mul b a
  one_mul : ∀ a : F, mul one a = a
  left_distrib : ∀ a b c : F, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv_cancel : ∀ a : F, a ≠ zero -> mul a (inv a) = one
  zero_ne_one : zero ≠ one
  le_refl : ∀ a : F, le a a
  le_trans : ∀ a b c : F, le a b -> le b c -> le a c
  le_antisymm : ∀ a b : F, le a b -> le b a -> a = b
  le_total : ∀ a b : F, le a b ∨ le b a
  lt_iff_le_not_le : ∀ a b : F, lt a b ↔ (le a b ∧ ¬ le b a)
  add_le_add_left : ∀ a b c : F, le a b -> le (add c a) (add c b)
  mul_pos : ∀ a b : F, lt zero a -> lt zero b -> lt zero (mul a b)

section FieldLemmas

variable {F : Type} [F_inst : LinOrdField F]

local notation "𝟘" => LinOrdField.zero
local notation "𝟙" => LinOrdField.one
local infixl:65 " +f " => LinOrdField.add
local prefix:75 "-f " => LinOrdField.neg
local infixl:70 " *f " => LinOrdField.mul
local infix:50 " ≤f " => LinOrdField.le
local infix:50 " <f " => LinOrdField.lt

def fsub (a b : F) : F := a +f (-f b)
local infixl:65 " -f " => fsub

def fdiv (a b : F) : F := a *f LinOrdField.inv b
local infixl:70 " /f " => fdiv

def ftwo : F := 𝟙 +f 𝟙

theorem add_zero_f (a : F) : a +f 𝟘 = a := by
  rw [LinOrdField.add_comm, LinOrdField.zero_add]

theorem add_right_neg_f (a : F) : a +f (-f a) = 𝟘 := by
  rw [LinOrdField.add_comm, LinOrdField.add_left_neg]

theorem mul_one_f (a : F) : a *f 𝟙 = a := by
  rw [LinOrdField.mul_comm, LinOrdField.one_mul]

theorem right_distrib_f (a b c : F) : (a +f b) *f c = (a *f c) +f (b *f c) := by
  rw [LinOrdField.mul_comm, LinOrdField.left_distrib, LinOrdField.mul_comm c a, LinOrdField.mul_comm c b]

theorem zero_mul_f (a : F) : 𝟘 *f a = 𝟘 := by
  have h : (𝟘 *f a) +f (𝟘 *f a) = (𝟘 +f 𝟘) *f a := (right_distrib_f 𝟘 𝟘 a).symm
  rw [LinOrdField.zero_add] at h
  have h2 := congrArg (fun x => (-f (𝟘 *f a)) +f x) h
  rw [← LinOrdField.add_assoc, LinOrdField.add_left_neg, LinOrdField.zero_add] at h2
  exact h2

theorem mul_zero_f (a : F) : a *f 𝟘 = 𝟘 := by
  rw [LinOrdField.mul_comm, zero_mul_f]

theorem neg_mul_left_f (a b : F) : (-f a) *f b = -f (a *f b) := by
  have h : ((-f a) *f b) +f (a *f b) = 𝟘 := by
    rw [← right_distrib_f, LinOrdField.add_left_neg, zero_mul_f]
  have h2 := congrArg (fun x => x +f (-f (a *f b))) h
  rw [LinOrdField.add_assoc, add_right_neg_f, add_zero_f, LinOrdField.zero_add] at h2
  exact h2

theorem mul_neg_right_f (a b : F) : a *f (-f b) = -f (a *f b) := by
  rw [LinOrdField.mul_comm, neg_mul_left_f, LinOrdField.mul_comm]

theorem neg_neg_f (a : F) : -f (-f a) = a := by
  have h : (-f (-f a)) +f (-f a) = 𝟘 := LinOrdField.add_left_neg (-f a)
  have h2 := congrArg (fun x => x +f a) h
  rw [LinOrdField.add_assoc, LinOrdField.add_left_neg, add_zero_f, LinOrdField.zero_add] at h2
  exact h2

theorem neg_add_f (a b : F) : -f (a +f b) = (-f a) +f (-f b) := by
  have h : (a +f b) +f ((-f a) +f (-f b)) = 𝟘 := by
    calc (a +f b) +f ((-f a) +f (-f b))
        = (a +f (-f a)) +f (b +f (-f b)) := by
          rw [LinOrdField.add_assoc, ← LinOrdField.add_assoc b, LinOrdField.add_comm b (-f a),
              LinOrdField.add_assoc (-f a), ← LinOrdField.add_assoc]
      _ = 𝟘 +f 𝟘 := by rw [add_right_neg_f, add_right_neg_f]
      _ = 𝟘 := LinOrdField.zero_add 𝟘
  have h2 := congrArg (fun x => (-f (a +f b)) +f x) h
  rw [← LinOrdField.add_assoc, LinOrdField.add_left_neg, LinOrdField.zero_add, add_zero_f] at h2
  exact h2.symm

theorem neg_zero_f : (-f (𝟘 : F)) = 𝟘 := by
  have h : (-f (𝟘 : F)) +f 𝟘 = 𝟘 := LinOrdField.add_left_neg 𝟘
  rw [add_zero_f] at h
  exact h

theorem sub_self_f (a : F) : a -f a = 𝟘 := add_right_neg_f a

theorem add_le_add_right_f (a b c : F) (h : a ≤f b) : (a +f c) ≤f (b +f c) := by
  rw [LinOrdField.add_comm a c, LinOrdField.add_comm b c]
  exact LinOrdField.add_le_add_left a b c h

theorem add_le_add_f (a b c d : F) (h1 : a ≤f b) (h2 : c ≤f d) : (a +f c) ≤f (b +f d) :=
  LinOrdField.le_trans _ (b +f c) _ (add_le_add_right_f a b c h1) (LinOrdField.add_le_add_left c d b h2)

theorem add_lt_add_left_f (a b c : F) (h : a <f b) : (c +f a) <f (c +f b) := by
  rw [LinOrdField.lt_iff_le_not_le] at h ⊢
  refine ⟨LinOrdField.add_le_add_left a b c h.1, ?_⟩
  intro hle
  have := LinOrdField.add_le_add_left (c +f b) (c +f a) (-f c) hle
  rw [← LinOrdField.add_assoc, ← LinOrdField.add_assoc, LinOrdField.add_left_neg,
      LinOrdField.zero_add, LinOrdField.zero_add] at this
  exact h.2 this

theorem add_lt_add_right_f (a b c : F) (h : a <f b) : (a +f c) <f (b +f c) := by
  rw [LinOrdField.add_comm a c, LinOrdField.add_comm b c]
  exact add_lt_add_left_f a b c h

theorem add_lt_add_f (a b c d : F) (h1 : a <f b) (h2 : c <f d) : (a +f c) <f (b +f d) := by
  have h1' : (a +f c) <f (b +f c) := add_lt_add_right_f a b c h1
  have h2' : (b +f c) <f (b +f d) := add_lt_add_left_f c d b h2
  rw [LinOrdField.lt_iff_le_not_le] at h1' h2' ⊢
  refine ⟨LinOrdField.le_trans _ _ _ h1'.1 h2'.1, ?_⟩
  intro hle
  exact h1'.2 (LinOrdField.le_trans _ (b +f d) _ h2'.1 hle)

theorem lt_of_lt_of_le_f {a b c : F} (h1 : a <f b) (h2 : b ≤f c) : a <f c := by
  rw [LinOrdField.lt_iff_le_not_le] at h1 ⊢
  refine ⟨LinOrdField.le_trans _ _ _ h1.1 h2, ?_⟩
  intro hca
  exact h1.2 (LinOrdField.le_trans _ _ _ h2 hca)

theorem lt_of_le_of_lt_f {a b c : F} (h1 : a ≤f b) (h2 : b <f c) : a <f c := by
  rw [LinOrdField.lt_iff_le_not_le] at h2 ⊢
  refine ⟨LinOrdField.le_trans _ _ _ h1 h2.1, ?_⟩
  intro hca
  exact h2.2 (LinOrdField.le_trans _ _ _ hca h1)

theorem lt_asymm_f {a b : F} (h : a <f b) : ¬ (b <f a) := by
  rw [LinOrdField.lt_iff_le_not_le] at h
  intro hba
  rw [LinOrdField.lt_iff_le_not_le] at hba
  exact h.2 hba.1

theorem neg_le_neg_f {a b : F} (h : a ≤f b) : (-f b) ≤f (-f a) := by
  have h1 := LinOrdField.add_le_add_left a b (-f a) h
  rw [LinOrdField.add_left_neg] at h1
  have h2 := add_le_add_right_f 𝟘 ((-f a) +f b) (-f b) h1
  rw [LinOrdField.zero_add, LinOrdField.add_assoc, add_right_neg_f, add_zero_f] at h2
  exact h2

theorem neg_lt_neg_f {a b : F} (h : a <f b) : (-f b) <f (-f a) := by
  rw [LinOrdField.lt_iff_le_not_le] at h ⊢
  refine ⟨neg_le_neg_f h.1, ?_⟩
  intro hba
  have := neg_le_neg_f hba
  rw [neg_neg_f, neg_neg_f] at this
  exact h.2 this

theorem sub_pos_iff_lt_f (a b : F) : 𝟘 <f (b -f a) ↔ a <f b := by
  constructor
  · intro h
    have h1 := add_lt_add_right_f 𝟘 (b -f a) a h
    rw [LinOrdField.zero_add] at h1
    unfold fsub at h1
    rw [LinOrdField.add_assoc, LinOrdField.add_left_neg, add_zero_f] at h1
    exact h1
  · intro h
    have h1 := add_lt_add_right_f a b (-f a) h
    rw [add_right_neg_f] at h1
    exact h1

theorem sub_nonneg_iff_le_f (a b : F) : 𝟘 ≤f (b -f a) ↔ a ≤f b := by
  constructor
  · intro h
    have h1 := add_le_add_right_f 𝟘 (b -f a) a h
    rw [LinOrdField.zero_add] at h1
    unfold fsub at h1
    rw [LinOrdField.add_assoc, LinOrdField.add_left_neg, add_zero_f] at h1
    exact h1
  · intro h
    have h1 := add_le_add_right_f a b (-f a) h
    rw [add_right_neg_f] at h1
    exact h1

theorem mul_nonneg_f {a b : F} (ha : 𝟘 ≤f a) (hb : 𝟘 ≤f b) : 𝟘 ≤f (a *f b) := by
  by_cases ha0 : a = 𝟘
  · rw [ha0, zero_mul_f]; exact LinOrdField.le_refl 𝟘
  · by_cases hb0 : b = 𝟘
    · rw [hb0, mul_zero_f]; exact LinOrdField.le_refl 𝟘
    · have ha_pos : 𝟘 <f a := by
        rw [LinOrdField.lt_iff_le_not_le]
        exact ⟨ha, fun hle => ha0 (LinOrdField.le_antisymm a 𝟘 hle ha)⟩
      have hb_pos : 𝟘 <f b := by
        rw [LinOrdField.lt_iff_le_not_le]
        exact ⟨hb, fun hle => hb0 (LinOrdField.le_antisymm b 𝟘 hle hb)⟩
      exact ((LinOrdField.lt_iff_le_not_le 𝟘 (a *f b)).mp (LinOrdField.mul_pos a b ha_pos hb_pos)).1

theorem mul_le_mul_of_nonneg_left_f {a b c : F} (h : a ≤f b) (hc : 𝟘 ≤f c) : (c *f a) ≤f (c *f b) := by
  rw [← sub_nonneg_iff_le_f]
  have h1 : (c *f b) -f (c *f a) = c *f (b -f a) := by
    unfold fsub
    rw [LinOrdField.left_distrib, mul_neg_right_f]
  rw [h1]
  exact mul_nonneg_f hc ((sub_nonneg_iff_le_f a b).mpr h)

theorem mul_le_mul_of_nonneg_right_f {a b c : F} (h : a ≤f b) (hc : 𝟘 ≤f c) : (a *f c) ≤f (b *f c) := by
  rw [LinOrdField.mul_comm a c, LinOrdField.mul_comm b c]
  exact mul_le_mul_of_nonneg_left_f h hc

theorem mul_lt_mul_of_pos_left_f {a b c : F} (h : a <f b) (hc : 𝟘 <f c) : (c *f a) <f (c *f b) := by
  rw [← sub_pos_iff_lt_f]
  have h1 : (c *f b) -f (c *f a) = c *f (b -f a) := by
    unfold fsub
    rw [LinOrdField.left_distrib, mul_neg_right_f]
  rw [h1]
  exact LinOrdField.mul_pos c (b -f a) hc ((sub_pos_iff_lt_f a b).mpr h)

theorem mul_lt_mul_of_pos_right_f {a b c : F} (h : a <f b) (hc : 𝟘 <f c) : (a *f c) <f (b *f c) := by
  rw [LinOrdField.mul_comm a c, LinOrdField.mul_comm b c]
  exact mul_lt_mul_of_pos_left_f h hc

theorem zero_lt_one_f : (𝟘 : F) <f 𝟙 := by
  rcases LinOrdField.le_total 𝟘 (𝟙 : F) with h | h
  · rw [LinOrdField.lt_iff_le_not_le]
    refine ⟨h, fun h10 => LinOrdField.zero_ne_one (LinOrdField.le_antisymm 𝟘 𝟙 h h10)⟩
  · have hneg : 𝟘 ≤f (-f (𝟙 : F)) := by
      have := neg_le_neg_f h; rw [neg_zero_f] at this; exact this
    have hsq : 𝟘 ≤f ((-f (𝟙 : F)) *f (-f (𝟙 : F))) := mul_nonneg_f hneg hneg
    have hsq1 : (-f (𝟙 : F)) *f (-f (𝟙 : F)) = 𝟙 := by
      rw [neg_mul_left_f, mul_neg_right_f, neg_neg_f, LinOrdField.one_mul]
    rw [hsq1] at hsq
    exact False.elim (LinOrdField.zero_ne_one (LinOrdField.le_antisymm 𝟘 𝟙 hsq h))

theorem zero_lt_two_f : (𝟘 : F) <f (ftwo : F) := by
  have h := add_lt_add_f (𝟘 : F) 𝟙 𝟘 𝟙 zero_lt_one_f zero_lt_one_f
  rw [LinOrdField.zero_add] at h
  exact h

theorem inv_pos_f {a : F} (ha : 𝟘 <f a) : 𝟘 <f LinOrdField.inv a := by
  have hne : a ≠ 𝟘 := fun heq => by rw [heq] at ha; exact lt_asymm_f ha ha
  rcases LinOrdField.le_total (LinOrdField.inv a) 𝟘 with hle | hge
  · have hneg : 𝟘 ≤f (-f LinOrdField.inv a) := by
      have := neg_le_neg_f hle; rw [neg_zero_f] at this; exact this
    have ha_nn : 𝟘 ≤f a := ((LinOrdField.lt_iff_le_not_le 𝟘 a).mp ha).1
    have hp : 𝟘 ≤f a *f (-f LinOrdField.inv a) := mul_nonneg_f ha_nn hneg
    rw [mul_neg_right_f, LinOrdField.mul_inv_cancel a hne] at hp
    have h01 := neg_le_neg_f hp
    rw [neg_neg_f, neg_zero_f] at h01
    have h00 : (𝟘 : F) <f 𝟘 := lt_of_lt_of_le_f zero_lt_one_f h01
    exact False.elim (lt_asymm_f h00 h00)
  · rw [LinOrdField.lt_iff_le_not_le]
    refine ⟨hge, fun h0 => ?_⟩
    have heq : LinOrdField.inv a = 𝟘 := LinOrdField.le_antisymm _ _ h0 hge
    have hc : a *f LinOrdField.inv a = 𝟙 := LinOrdField.mul_inv_cancel a hne
    rw [heq, mul_zero_f] at hc
    exact LinOrdField.zero_ne_one hc

theorem div_lt_div_of_pos_right_f {a b c : F} (h : a <f b) (hc : 𝟘 <f c) : (a /f c) <f (b /f c) :=
  mul_lt_mul_of_pos_right_f h (inv_pos_f hc)

theorem div_le_div_of_nonneg_right_f {a b c : F} (h : a ≤f b) (hc : 𝟘 <f c) : (a /f c) ≤f (b /f c) :=
  mul_le_mul_of_nonneg_right_f h ((LinOrdField.lt_iff_le_not_le 𝟘 (LinOrdField.inv c)).mp (inv_pos_f hc)).1

theorem sq_nonneg_f (a : F) : 𝟘 ≤f (a *f a) := by
  rcases LinOrdField.le_total 𝟘 a with h | h
  · exact mul_nonneg_f h h
  · have hneg : 𝟘 ≤f (-f a) := by
      have := neg_le_neg_f h; rw [neg_zero_f] at this; exact this
    have heq : (-f a) *f (-f a) = a *f a := by
      rw [neg_mul_left_f, mul_neg_right_f, neg_neg_f]
    rw [← heq]
    exact mul_nonneg_f hneg hneg

end FieldLemmas

-- ============================================================================
-- PART I: TWO-WELL SIGN-CHANGE BINDING CRITERION (Section 5.3 Disproof Core)
-- ============================================================================

section TwoWellBinding

variable {F : Type} [F_inst : LinOrdField F]

local notation "𝟘" => LinOrdField.zero
local notation "𝟙" => LinOrdField.one
local infixl:65 " +f " => LinOrdField.add
local prefix:75 "-f " => LinOrdField.neg
local infixl:70 " *f " => LinOrdField.mul
local infixl:65 " -f " => fsub
local infixl:70 " /f " => fdiv
local infix:50 " ≤f " => LinOrdField.le
local infix:50 " <f " => LinOrdField.lt

/--
Core Two-Well Binding Criterion (used for all s > 1 in Section 5.3):
Given a normalized kernel `g : F -> F` with a global minimum `m = g y_min < 0`
attained first at `y_min > 0` (`g y > m` on `[0, y_min)`), and two eigenvalues
`k1, k2` satisfying `0 < k1 < k2`, `2 * k2 * R = y_min`,
`pow k1 = 1 + g (2 * k1 * R)`, and `pow k2 = 1 - m`,
we have `(pow k1 + pow k2) / 2 > 1`.
-/
theorem two_well_binding_exceeds_one
    (g pow : F -> F)
    (y_min m R k1 k2 : F)
    (_hm_neg : m <f 𝟘)
    (_hy_min_pos : 𝟘 <f y_min)
    (h_first_min : ∀ y : F, 𝟘 ≤f y -> y <f y_min -> m <f g y)
    (hk1_pos : 𝟘 <f k1)
    (hk1_lt_k2 : k1 <f k2)
    (hR_pos : 𝟘 <f R)
    (h_y_min_eq : ftwo *f k2 *f R = y_min)
    (h_k1_eq : pow k1 = 𝟙 +f g (ftwo *f k1 *f R))
    (h_k2_eq : pow k2 = 𝟙 -f m) :
    𝟙 <f ((pow k1 +f pow k2) /f ftwo) := by
  have hy1_nonneg : 𝟘 ≤f (ftwo *f k1 *f R) := by
    have h2nn : 𝟘 ≤f (ftwo : F) := ((LinOrdField.lt_iff_le_not_le 𝟘 ftwo).mp zero_lt_two_f).1
    have hk1nn : 𝟘 ≤f k1 := ((LinOrdField.lt_iff_le_not_le 𝟘 k1).mp hk1_pos).1
    have hRnn : 𝟘 ≤f R := ((LinOrdField.lt_iff_le_not_le 𝟘 R).mp hR_pos).1
    exact mul_nonneg_f (mul_nonneg_f h2nn hk1nn) hRnn
  have hy1_lt_ymin : (ftwo *f k1 *f R) <f y_min := by
    rw [← h_y_min_eq]
    have h2k : (ftwo *f k1) <f (ftwo *f k2) := mul_lt_mul_of_pos_left_f hk1_lt_k2 zero_lt_two_f
    exact mul_lt_mul_of_pos_right_f h2k hR_pos
  have hg1_gt_m : m <f g (ftwo *f k1 *f R) := h_first_min (ftwo *f k1 *f R) hy1_nonneg hy1_lt_ymin
  have hdiff_pos : 𝟘 <f (g (ftwo *f k1 *f R) -f m) := (sub_pos_iff_lt_f m (g (ftwo *f k1 *f R))).mpr hg1_gt_m
  have hsum_eq : pow k1 +f pow k2 = ftwo +f (g (ftwo *f k1 *f R) -f m) := by
    rw [h_k1_eq, h_k2_eq]
    unfold fsub
    change (𝟙 +f g (ftwo *f k1 *f R)) +f (𝟙 +f (-f m)) = (𝟙 +f 𝟙) +f (g (ftwo *f k1 *f R) +f (-f m))
    rw [LinOrdField.add_assoc 𝟙 (g (ftwo *f k1 *f R)),
        ← LinOrdField.add_assoc (g (ftwo *f k1 *f R)) 𝟙 (-f m),
        LinOrdField.add_comm (g (ftwo *f k1 *f R)) 𝟙,
        LinOrdField.add_assoc 𝟙 (g (ftwo *f k1 *f R)) (-f m),
        ← LinOrdField.add_assoc 𝟙 𝟙]
  have hsum_gt_two : (ftwo : F) <f (pow k1 +f pow k2) := by
    rw [hsum_eq]
    have h0 := add_lt_add_left_f 𝟘 (g (ftwo *f k1 *f R) -f m) (ftwo : F) hdiff_pos
    rw [add_zero_f] at h0
    exact h0
  have hdiv : ((ftwo : F) /f ftwo) <f ((pow k1 +f pow k2) /f ftwo) :=
    div_lt_div_of_pos_right_f hsum_gt_two zero_lt_two_f
  have htwo_ne : (ftwo : F) ≠ 𝟘 := fun heq => by
    have h0 := zero_lt_two_f (F := F)
    rw [heq] at h0
    exact lt_asymm_f h0 h0
  have hdiv_one : (ftwo : F) /f ftwo = 𝟙 := LinOrdField.mul_inv_cancel ftwo htwo_ne
  rw [hdiv_one] at hdiv
  exact hdiv

/--
Moment-to-constant inequality:
If `|E1|^gamma + |E2|^gamma >= pow1 + pow2`, `(pow1 + pow2) / 2 > 1`,
and `alpha * G0 = 1`, then `(|E1|^gamma + |E2|^gamma) / (2 * alpha) > G0`.
-/
theorem spectral_ratio_exceeds_one_particle
    (e1_pow e2_pow pow1 pow2 alpha G0 : F)
    (h_dom : (pow1 +f pow2) ≤f (e1_pow +f e2_pow))
    (h_pow_gt : 𝟙 <f ((pow1 +f pow2) /f ftwo))
    (_hG0_pos : 𝟘 <f G0)
    (halpha_pos : 𝟘 <f alpha)
    (h_alpha_G0 : alpha *f G0 = 𝟙) :
    G0 <f ((e1_pow +f e2_pow) /f (ftwo *f alpha)) := by
  have h_sum_gt_two : (ftwo : F) <f (pow1 +f pow2) := by
    have hmul := mul_lt_mul_of_pos_right_f h_pow_gt zero_lt_two_f
    rw [LinOrdField.one_mul] at hmul
    unfold fdiv at hmul
    have htwo_ne : (ftwo : F) ≠ 𝟘 := fun heq => by
      have h0 := zero_lt_two_f (F := F)
      rw [heq] at h0
      exact lt_asymm_f h0 h0
    rw [LinOrdField.mul_assoc, LinOrdField.mul_comm (LinOrdField.inv ftwo) ftwo,
        LinOrdField.mul_inv_cancel ftwo htwo_ne, mul_one_f] at hmul
    exact hmul
  have h_e_gt_two : (ftwo : F) <f (e1_pow +f e2_pow) := lt_of_lt_of_le_f h_sum_gt_two h_dom
  have h2a_pos : 𝟘 <f (ftwo *f alpha) := LinOrdField.mul_pos ftwo alpha zero_lt_two_f halpha_pos
  have hdiv := div_lt_div_of_pos_right_f h_e_gt_two h2a_pos
  have h_lhs : (ftwo : F) /f (ftwo *f alpha) = G0 := by
    unfold fdiv
    have htwo_ne : (ftwo : F) ≠ 𝟘 := fun heq => by
      have h0 := zero_lt_two_f (F := F)
      rw [heq] at h0
      exact lt_asymm_f h0 h0
    have ha_ne : alpha ≠ 𝟘 := fun heq => by
      rw [heq] at halpha_pos
      exact lt_asymm_f halpha_pos halpha_pos
    have h_inv_prod : LinOrdField.inv (ftwo *f alpha) = LinOrdField.inv alpha *f LinOrdField.inv ftwo := by
      have hmul : (ftwo *f alpha) *f (LinOrdField.inv alpha *f LinOrdField.inv ftwo) = 𝟙 := by
        calc (ftwo *f alpha) *f (LinOrdField.inv alpha *f LinOrdField.inv ftwo)
            = ftwo *f (alpha *f (LinOrdField.inv alpha *f LinOrdField.inv ftwo)) := LinOrdField.mul_assoc _ _ _
          _ = ftwo *f ((alpha *f LinOrdField.inv alpha) *f LinOrdField.inv ftwo) := by rw [← LinOrdField.mul_assoc alpha]
          _ = ftwo *f (𝟙 *f LinOrdField.inv ftwo) := by rw [LinOrdField.mul_inv_cancel alpha ha_ne]
          _ = ftwo *f LinOrdField.inv ftwo := by rw [LinOrdField.one_mul]
          _ = 𝟙 := LinOrdField.mul_inv_cancel ftwo htwo_ne
      have h2 := congrArg (fun x => LinOrdField.inv (ftwo *f alpha) *f x) hmul
      have h2a_ne : (ftwo *f alpha) ≠ 𝟘 := fun heq => by
        rw [heq] at h2a_pos
        exact lt_asymm_f h2a_pos h2a_pos
      rw [← LinOrdField.mul_assoc, LinOrdField.mul_comm (LinOrdField.inv (ftwo *f alpha)) (ftwo *f alpha),
          LinOrdField.mul_inv_cancel (ftwo *f alpha) h2a_ne, LinOrdField.one_mul, mul_one_f] at h2
      exact h2.symm
    have h_inv_alpha : LinOrdField.inv alpha = G0 := by
      have h2 := congrArg (fun x => LinOrdField.inv alpha *f x) h_alpha_G0
      rw [← LinOrdField.mul_assoc, LinOrdField.mul_comm (LinOrdField.inv alpha) alpha,
          LinOrdField.mul_inv_cancel alpha ha_ne, LinOrdField.one_mul, mul_one_f] at h2
      exact h2.symm
    rw [h_inv_prod, h_inv_alpha, LinOrdField.mul_comm G0 (LinOrdField.inv ftwo),
        ← LinOrdField.mul_assoc, LinOrdField.mul_inv_cancel ftwo htwo_ne, LinOrdField.one_mul]
  rw [h_lhs] at hdiv
  exact hdiv

def finSum {F : Type} [LinOrdField F] : (n : Nat) -> (Fin n -> F) -> F
  | 0, _ => LinOrdField.zero
  | n + 1, f => LinOrdField.add (finSum n (fun i => f i.castSucc)) (f (Fin.last n))

theorem finSum_nonneg {n : Nat} {f : Fin n -> F} (h : ∀ i, 𝟘 ≤f f i) : 𝟘 ≤f finSum n f := by
  induction n with
  | zero => exact LinOrdField.le_refl 𝟘
  | succ m ih =>
    unfold finSum
    have h1 := add_le_add_f 𝟘 (finSum m (fun i => f i.castSucc)) 𝟘 (f (Fin.last m))
                 (ih (fun i => h i.castSucc)) (h (Fin.last m))
    rw [LinOrdField.zero_add] at h1
    exact h1

theorem finSum_single_le {n : Nat} {f : Fin n -> F} (h : ∀ i, 𝟘 ≤f f i) (k : Fin n) :
    f k ≤f finSum n f := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ m ih =>
    unfold finSum
    cases k using Fin.lastCases with
    | last =>
      have hsum_nn : 𝟘 ≤f finSum m (fun i => f i.castSucc) := finSum_nonneg (fun i => h i.castSucc)
      have h1 := add_le_add_right_f 𝟘 (finSum m (fun i => f i.castSucc)) (f (Fin.last m)) hsum_nn
      rw [LinOrdField.zero_add] at h1
      exact h1
    | cast j =>
      have hj := ih (fun i => h i.castSucc) j
      have hlast_nn : 𝟘 ≤f f (Fin.last m) := h (Fin.last m)
      have h1 := LinOrdField.add_le_add_left 𝟘 (f (Fin.last m)) (finSum m (fun i => f i.castSucc)) hlast_nn
      rw [add_zero_f] at h1
      exact LinOrdField.le_trans _ _ _ hj h1

/-- Sign-change moment obstruction (finite-approximation / Fatou core). -/
theorem sign_change_obstruction
    {n : Nat} (G w : Fin n -> F) (k : Fin n) (c_k eps : F)
    (hG_nn : ∀ i, 𝟘 ≤f G i)
    (hw_nn : ∀ i, 𝟘 ≤f w i)
    (hw_k : c_k ≤f w k)
    (hc_pos : 𝟘 <f c_k)
    (h_sum_lt : finSum n (fun i => w i *f G i) <f eps) :
    G k <f (eps /f c_k) := by
  have hprod_nn : ∀ i, 𝟘 ≤f (w i *f G i) := fun i => mul_nonneg_f (hw_nn i) (hG_nn i)
  have h_le_sum : (w k *f G k) ≤f finSum n (fun i => w i *f G i) := finSum_single_le hprod_nn k
  have h_ck_le : (c_k *f G k) ≤f (w k *f G k) := mul_le_mul_of_nonneg_right_f hw_k (hG_nn k)
  have h_lt : (c_k *f G k) <f eps :=
    lt_of_le_of_lt_f (LinOrdField.le_trans _ _ _ h_ck_le h_le_sum) h_sum_lt
  have h_div := div_lt_div_of_pos_right_f h_lt hc_pos
  have hc_ne : c_k ≠ 𝟘 := fun heq => by
    rw [heq] at hc_pos
    exact lt_asymm_f hc_pos hc_pos
  have h_cancel : (c_k *f G k) /f c_k = G k := by
    unfold fdiv
    rw [LinOrdField.mul_comm c_k (G k), LinOrdField.mul_assoc,
        LinOrdField.mul_inv_cancel c_k hc_ne, mul_one_f]
  rw [h_cancel] at h_div
  exact h_div

end TwoWellBinding

-- ============================================================================
-- PART II: PARITY-DECOUPLED 2x2 RAYLEIGH-RITZ VARIATIONAL THEOREM
-- ============================================================================

section ParityRayleighRitz

variable {F : Type} [F_inst : LinOrdField F]

local notation "𝟘" => LinOrdField.zero
local notation "𝟙" => LinOrdField.one
local infixl:65 " +f " => LinOrdField.add
local prefix:75 "-f " => LinOrdField.neg
local infixl:70 " *f " => LinOrdField.mul
local infixl:65 " -f " => fsub
local infixl:70 " /f " => fdiv
local infix:50 " ≤f " => LinOrdField.le
local infix:50 " <f " => LinOrdField.lt

theorem parity_rayleigh_upper_bound
    (ip_p ip_m q_p q_m a b : F)
    (hip_p : 𝟘 <f ip_p)
    (hip_m : 𝟘 <f ip_m)
    (hab : a ≠ 𝟘 ∨ b ≠ 𝟘) :
    let den := (a *f a) *f ip_p +f (b *f b) *f ip_m
    let num := (a *f a) *f q_p +f (b *f b) *f q_m
    let Rp := q_p /f ip_p
    let Rm := q_m /f ip_m
    𝟘 <f den ∧
    (∀ M : F, Rp ≤f M -> Rm ≤f M -> (num /f den) ≤f M) := by
  intro den num Rp Rm
  have ha2_nn : 𝟘 ≤f (a *f a) := sq_nonneg_f a
  have hb2_nn : 𝟘 ≤f (b *f b) := sq_nonneg_f b
  have hip_p_nn : 𝟘 ≤f ip_p := ((LinOrdField.lt_iff_le_not_le 𝟘 ip_p).mp hip_p).1
  have hip_m_nn : 𝟘 ≤f ip_m := ((LinOrdField.lt_iff_le_not_le 𝟘 ip_m).mp hip_m).1
  have t1_nn : 𝟘 ≤f ((a *f a) *f ip_p) := mul_nonneg_f ha2_nn hip_p_nn
  have t2_nn : 𝟘 ≤f ((b *f b) *f ip_m) := mul_nonneg_f hb2_nn hip_m_nn
  have sq_pos : ∀ x : F, x ≠ 𝟘 -> 𝟘 <f (x *f x) := by
    intro x hx
    rcases LinOrdField.le_total 𝟘 x with h | h
    · have hx_pos : 𝟘 <f x := by
        rw [LinOrdField.lt_iff_le_not_le]
        exact ⟨h, fun hle => hx (LinOrdField.le_antisymm x 𝟘 hle h)⟩
      exact LinOrdField.mul_pos x x hx_pos hx_pos
    · have hnx_pos : 𝟘 <f (-f x) := by
        have hnx_nn : 𝟘 ≤f (-f x) := by
          have := neg_le_neg_f h; rw [neg_zero_f] at this; exact this
        rw [LinOrdField.lt_iff_le_not_le]
        refine ⟨hnx_nn, fun hle => hx ?_⟩
        have hnx0 : -f x = 𝟘 := LinOrdField.le_antisymm (-f x) 𝟘 hle hnx_nn
        have := congrArg LinOrdField.neg hnx0
        rw [neg_neg_f, neg_zero_f] at this
        exact this
      have heq : (-f x) *f (-f x) = x *f x := by
        rw [neg_mul_left_f, mul_neg_right_f, neg_neg_f]
      rw [← heq]
      exact LinOrdField.mul_pos (-f x) (-f x) hnx_pos hnx_pos
  have hden_pos : 𝟘 <f den := by
    rcases hab with ha | hb
    · have ht1_pos : 𝟘 <f ((a *f a) *f ip_p) := LinOrdField.mul_pos (a *f a) ip_p (sq_pos a ha) hip_p
      exact lt_of_lt_of_le_f ht1_pos (by
        have h := LinOrdField.add_le_add_left 𝟘 ((b *f b) *f ip_m) ((a *f a) *f ip_p) t2_nn
        rw [add_zero_f] at h; exact h)
    · have ht2_pos : 𝟘 <f ((b *f b) *f ip_m) := LinOrdField.mul_pos (b *f b) ip_m (sq_pos b hb) hip_m
      exact lt_of_lt_of_le_f ht2_pos (by
        have h := add_le_add_right_f 𝟘 ((a *f a) *f ip_p) ((b *f b) *f ip_m) t1_nn
        rw [LinOrdField.zero_add] at h; exact h)
  refine ⟨hden_pos, ?_⟩
  intro M hRp hRm
  have hip_p_ne : ip_p ≠ 𝟘 := fun heq => by rw [heq] at hip_p; exact lt_asymm_f hip_p hip_p
  have hip_m_ne : ip_m ≠ 𝟘 := fun heq => by rw [heq] at hip_m; exact lt_asymm_f hip_m hip_m
  have hqp : q_p ≤f (M *f ip_p) := by
    have := mul_le_mul_of_nonneg_right_f hRp hip_p_nn
    have heq : Rp *f ip_p = q_p := by
      dsimp [Rp]; unfold fdiv
      rw [LinOrdField.mul_assoc, LinOrdField.mul_comm (LinOrdField.inv ip_p) ip_p,
          LinOrdField.mul_inv_cancel ip_p hip_p_ne, mul_one_f]
    rw [heq] at this
    exact this
  have hqm : q_m ≤f (M *f ip_m) := by
    have := mul_le_mul_of_nonneg_right_f hRm hip_m_nn
    have heq : Rm *f ip_m = q_m := by
      dsimp [Rm]; unfold fdiv
      rw [LinOrdField.mul_assoc, LinOrdField.mul_comm (LinOrdField.inv ip_m) ip_m,
          LinOrdField.mul_inv_cancel ip_m hip_m_ne, mul_one_f]
    rw [heq] at this
    exact this
  have h1 : ((a *f a) *f q_p) ≤f ((a *f a) *f (M *f ip_p)) := mul_le_mul_of_nonneg_left_f hqp ha2_nn
  have h2 : ((b *f b) *f q_m) ≤f ((b *f b) *f (M *f ip_m)) := mul_le_mul_of_nonneg_left_f hqm hb2_nn
  have hsum : num ≤f (M *f den) := by
    have heq : M *f den = ((a *f a) *f (M *f ip_p)) +f ((b *f b) *f (M *f ip_m)) := by
      dsimp [den]
      rw [LinOrdField.left_distrib]
      congr 1
      · rw [← LinOrdField.mul_assoc, LinOrdField.mul_comm M (a *f a), LinOrdField.mul_assoc]
      · rw [← LinOrdField.mul_assoc, LinOrdField.mul_comm M (b *f b), LinOrdField.mul_assoc]
    rw [heq]
    exact add_le_add_f _ _ _ _ h1 h2
  have hdiv := div_le_div_of_nonneg_right_f hsum hden_pos
  have hden_ne : den ≠ 𝟘 := fun heq => by rw [heq] at hden_pos; exact lt_asymm_f hden_pos hden_pos
  have heq_m : (M *f den) /f den = M := by
    unfold fdiv
    rw [LinOrdField.mul_assoc, LinOrdField.mul_inv_cancel den hden_ne, mul_one_f]
  rw [heq_m] at hdiv
  exact hdiv

theorem eigenvalue_moment_lower_bound
    (psi : F -> F)
    (h_mono : ∀ x y : F, 𝟘 <f x -> x ≤f y -> psi x ≤f psi y)
    (E1 E2 Rp Rm : F)
    (hRp_neg : Rp <f 𝟘)
    (hRm_neg : Rm <f 𝟘)
    (_hE1_neg : E1 <f 𝟘)
    (_hE2_neg : E2 <f 𝟘)
    (hE1_le : E1 ≤f Rp ∧ E1 ≤f Rm)
    (hE2_le : E2 ≤f Rp ∨ E2 ≤f Rm) :
    (psi (-f Rp) +f psi (-f Rm)) ≤f (psi (-f E1) +f psi (-f E2)) := by
  have hRp_pos : 𝟘 <f (-f Rp) := by
    have := neg_lt_neg_f hRp_neg; rw [neg_zero_f] at this; exact this
  have hRm_pos : 𝟘 <f (-f Rm) := by
    have := neg_lt_neg_f hRm_neg; rw [neg_zero_f] at this; exact this
  rcases hE2_le with hE2_p | hE2_m
  · have h1 : (-f Rm) ≤f (-f E1) := neg_le_neg_f hE1_le.2
    have h2 : (-f Rp) ≤f (-f E2) := neg_le_neg_f hE2_p
    have hp1 := h_mono (-f Rm) (-f E1) hRm_pos h1
    have hp2 := h_mono (-f Rp) (-f E2) hRp_pos h2
    rw [LinOrdField.add_comm (psi (-f Rp)) (psi (-f Rm))]
    exact add_le_add_f _ _ _ _ hp1 hp2
  · have h1 : (-f Rp) ≤f (-f E1) := neg_le_neg_f hE1_le.1
    have h2 : (-f Rm) ≤f (-f E2) := neg_le_neg_f hE2_m
    have hp1 := h_mono (-f Rp) (-f E1) hRp_pos h1
    have hp2 := h_mono (-f Rm) (-f E2) hRm_pos h2
    exact add_le_add_f _ _ _ _ hp1 hp2

end ParityRayleighRitz

-- ============================================================================
-- PART III: RANK-2 MONOTONICITY & KY FAN / SCHUR HADAMARD MAJORIZATION
-- ============================================================================

section MatrixMajorization

variable {F : Type} [F_inst : LinOrdField F]

local notation "𝟘" => LinOrdField.zero
local notation "𝟙" => LinOrdField.one
local infixl:65 " +f " => LinOrdField.add
local prefix:75 "-f " => LinOrdField.neg
local infixl:70 " *f " => LinOrdField.mul
local infixl:65 " -f " => fsub
local infixl:70 " /f " => fdiv
local infix:50 " ≤f " => LinOrdField.le
local infix:50 " <f " => LinOrdField.lt

theorem finSum_zero (n : Nat) : finSum n (fun _ => (𝟘 : F)) = 𝟘 := by
  induction n with
  | zero => rfl
  | succ m ih => unfold finSum; rw [ih, LinOrdField.zero_add]

theorem finSum_neg {n : Nat} (f : Fin n -> F) :
    finSum n (fun i => -f f i) = -f finSum n f := by
  induction n with
  | zero => exact neg_zero_f.symm
  | succ m ih =>
    unfold finSum
    rw [ih (fun i => f i.castSucc), neg_add_f]

theorem finSum_add {n : Nat} (f g : Fin n -> F) :
    finSum n (fun i => f i +f g i) = finSum n f +f finSum n g := by
  induction n with
  | zero => unfold finSum; rw [LinOrdField.zero_add]
  | succ m ih =>
    unfold finSum
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    calc (finSum m (fun i => f i.castSucc) +f finSum m (fun i => g i.castSucc)) +f (f (Fin.last m) +f g (Fin.last m))
        = (finSum m (fun i => f i.castSucc) +f f (Fin.last m)) +f
          (finSum m (fun i => g i.castSucc) +f g (Fin.last m)) := by
          rw [LinOrdField.add_assoc, ← LinOrdField.add_assoc (finSum m (fun i => g i.castSucc)),
              LinOrdField.add_comm (finSum m (fun i => g i.castSucc)) (f (Fin.last m)),
              LinOrdField.add_assoc (f (Fin.last m)), ← LinOrdField.add_assoc]

theorem finSum_mul_left {n : Nat} (c : F) (f : Fin n -> F) :
    finSum n (fun i => c *f f i) = c *f finSum n f := by
  induction n with
  | zero => unfold finSum; rw [mul_zero_f]
  | succ m ih =>
    unfold finSum
    rw [ih (fun i => f i.castSucc), LinOrdField.left_distrib]

theorem finSum_mul_right {n : Nat} (f : Fin n -> F) (c : F) :
    finSum n (fun i => f i *f c) = finSum n f *f c := by
  induction n with
  | zero => unfold finSum; rw [zero_mul_f]
  | succ m ih =>
    unfold finSum
    rw [ih (fun i => f i.castSucc), right_distrib_f]

theorem finSum_le_finSum {n : Nat} {f g : Fin n -> F} (h : ∀ i, f i ≤f g i) :
    finSum n f ≤f finSum n g := by
  induction n with
  | zero => exact LinOrdField.le_refl 𝟘
  | succ m ih =>
    unfold finSum
    exact add_le_add_f _ _ _ _ (ih (fun i => h i.castSucc)) (h (Fin.last m))

theorem finSum_congr {n : Nat} {f g : Fin n -> F} (h : ∀ i, f i = g i) :
    finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    unfold finSum
    rw [ih (fun i => h i.castSucc), h (Fin.last m)]

theorem finSum_comm {n m : Nat} (f : Fin n -> Fin m -> F) :
    finSum n (fun i => finSum m (fun j => f i j)) =
    finSum m (fun j => finSum n (fun i => f i j)) := by
  induction n with
  | zero =>
    change (𝟘 : F) = finSum m (fun _ => 𝟘)
    exact (finSum_zero m).symm
  | succ k ih =>
    change finSum k (fun i => finSum m (fun j => f i.castSucc j)) +f finSum m (fun j => f (Fin.last k) j) =
           finSum m (fun j => finSum k (fun i => f i.castSucc j) +f f (Fin.last k) j)
    rw [ih (fun i j => f i.castSucc j)]
    exact (finSum_add (fun j => finSum k (fun i => f i.castSucc j)) (fun j => f (Fin.last k) j)).symm

section AbsSection
open Classical

noncomputable def fabs (x : F) : F :=
  if 𝟘 ≤f x then x else -f x

theorem fabs_nonneg (x : F) : 𝟘 ≤f fabs x := by
  unfold fabs
  by_cases h : 𝟘 ≤f x
  · simp [h]
  · simp [h]
    rcases LinOrdField.le_total 𝟘 x with h0 | h0
    · exact False.elim (h h0)
    · have := neg_le_neg_f h0; rw [neg_zero_f] at this; exact this

theorem le_fabs (x : F) : x ≤f fabs x := by
  unfold fabs
  by_cases h : 𝟘 ≤f x
  · simp [h, LinOrdField.le_refl]
  · simp [h]
    rcases LinOrdField.le_total 𝟘 x with h0 | h0
    · exact False.elim (h h0)
    · have hneg := neg_le_neg_f h0; rw [neg_zero_f] at hneg
      exact LinOrdField.le_trans x 𝟘 (-f x) h0 hneg

theorem neg_le_fabs (x : F) : (-f x) ≤f fabs x := by
  unfold fabs
  by_cases h : 𝟘 ≤f x
  · simp [h]
    have hneg := neg_le_neg_f h; rw [neg_zero_f] at hneg
    exact LinOrdField.le_trans (-f x) 𝟘 x hneg h
  · simp [h, LinOrdField.le_refl]

end AbsSection

def quadForm (n : Nat) (M : Fin n -> Fin n -> F) (v : Fin n -> F) : F :=
  finSum n (fun i => finSum n (fun j => v i *f (M i j *f v j)))

theorem quadForm_monotone_entrywise
    (n : Nat) (M N : Fin n -> Fin n -> F) (v : Fin n -> F)
    (hM_nn : ∀ i j, 𝟘 ≤f M i j)
    (hMN : ∀ i j, M i j ≤f N i j) :
    quadForm n M v ≤f quadForm n N (fun i => fabs (v i)) := by
  unfold quadForm
  apply finSum_le_finSum
  intro i
  apply finSum_le_finSum
  intro j
  have hv_le : (v i *f v j) ≤f (fabs (v i) *f fabs (v j)) := by
    have hvi : v i ≤f fabs (v i) := le_fabs (v i)
    have hvj : v j ≤f fabs (v j) := le_fabs (v j)
    have hnvi : (-f v i) ≤f fabs (v i) := neg_le_fabs (v i)
    have hnvj : (-f v j) ≤f fabs (v j) := neg_le_fabs (v j)
    rcases LinOrdField.le_total 𝟘 (v i) with hi0 | hi0
    · rcases LinOrdField.le_total 𝟘 (v j) with hj0 | hj0
      · exact LinOrdField.le_trans _ (fabs (v i) *f v j) _
          (mul_le_mul_of_nonneg_right_f hvi hj0)
          (mul_le_mul_of_nonneg_left_f hvj (fabs_nonneg (v i)))
      · have hneg_prod : v i *f v j ≤f 𝟘 := by
          have h1 := mul_le_mul_of_nonneg_left_f hj0 hi0
          rw [mul_zero_f] at h1
          exact h1
        exact LinOrdField.le_trans _ 𝟘 _ hneg_prod (mul_nonneg_f (fabs_nonneg (v i)) (fabs_nonneg (v j)))
    · rcases LinOrdField.le_total 𝟘 (v j) with hj0 | hj0
      · have hneg_prod : v i *f v j ≤f 𝟘 := by
          have h1 := mul_le_mul_of_nonneg_right_f hi0 hj0
          rw [zero_mul_f] at h1
          exact h1
        exact LinOrdField.le_trans _ 𝟘 _ hneg_prod (mul_nonneg_f (fabs_nonneg (v i)) (fabs_nonneg (v j)))
      · have heq : v i *f v j = (-f v i) *f (-f v j) := by
          rw [neg_mul_left_f, mul_neg_right_f, neg_neg_f]
        rw [heq]
        have hnvj_nn : 𝟘 ≤f (-f v j) := by
          have := neg_le_neg_f hj0; rw [neg_zero_f] at this; exact this
        exact LinOrdField.le_trans _ (fabs (v i) *f (-f v j)) _
          (mul_le_mul_of_nonneg_right_f hnvi hnvj_nn)
          (mul_le_mul_of_nonneg_left_f hnvj (fabs_nonneg (v i)))
  have h1 : v i *f (M i j *f v j) = M i j *f (v i *f v j) := by
    rw [LinOrdField.mul_comm (M i j) (v j), ← LinOrdField.mul_assoc,
        LinOrdField.mul_comm (v i *f v j) (M i j)]
  have h2 : fabs (v i) *f (N i j *f fabs (v j)) = N i j *f (fabs (v i) *f fabs (v j)) := by
    rw [LinOrdField.mul_comm (N i j) (fabs (v j)), ← LinOrdField.mul_assoc,
        LinOrdField.mul_comm (fabs (v i) *f fabs (v j)) (N i j)]
  rw [h1, h2]
  have hM_le : M i j *f (v i *f v j) ≤f M i j *f (fabs (v i) *f fabs (v j)) :=
    mul_le_mul_of_nonneg_left_f hv_le (hM_nn i j)
  have hN_le : M i j *f (fabs (v i) *f fabs (v j)) ≤f N i j *f (fabs (v i) *f fabs (v j)) :=
    mul_le_mul_of_nonneg_right_f (hMN i j) (mul_nonneg_f (fabs_nonneg (v i)) (fabs_nonneg (v j)))
  exact LinOrdField.le_trans _ _ _ hM_le hN_le

theorem rank2_critical_bound
    (k1_pow k2_pow lam1_k1 lam1_k2 lam2_k2 G0 W : F)
    (h1 : k1_pow ≤f lam1_k1)
    (h_mono : lam1_k1 ≤f lam1_k2)
    (h2 : k2_pow ≤f lam2_k2)
    (h_tr : (lam1_k2 +f lam2_k2) ≤f (G0 *f W)) :
    (k1_pow +f k2_pow) ≤f (G0 *f W) := by
  have hk1 : k1_pow ≤f lam1_k2 := LinOrdField.le_trans _ _ _ h1 h_mono
  have hsum : (k1_pow +f k2_pow) ≤f (lam1_k2 +f lam2_k2) := add_le_add_f _ _ _ _ hk1 h2
  exact LinOrdField.le_trans _ _ _ hsum h_tr

theorem finSum_indicator_ones (n k : Nat) (hk : k ≤ n) :
    finSum n (fun r : Fin n => if r.val < k then (𝟙 : F) else 𝟘) = finSum k (fun _ => 𝟙) := by
  induction n with
  | zero =>
    have hk0 : k = 0 := Nat.le_zero.mp hk
    subst hk0; rfl
  | succ m ih =>
    change finSum m (fun i : Fin m => if i.castSucc.val < k then (𝟙 : F) else 𝟘) +f
           (if (Fin.last m).val < k then (𝟙 : F) else 𝟘) = finSum k (fun _ => 𝟙)
    cases Nat.eq_or_lt_of_le hk with
    | inl hmk =>
      subst hmk
      have h_last : (if (Fin.last m).val < m + 1 then (𝟙 : F) else 𝟘) = 𝟙 := by simp
      rw [h_last]
      have h_cast : finSum m (fun i : Fin m => if i.castSucc.val < m + 1 then (𝟙 : F) else 𝟘) =
                    finSum m (fun _ => 𝟙) := by
        apply finSum_congr
        intro i
        have hi : i.castSucc.val < m + 1 := Nat.lt_succ_of_lt i.isLt
        split
        · rfl
        · contradiction
      rw [h_cast]
      rfl
    | inr hmk =>
      have hk_le : k ≤ m := Nat.le_of_lt_succ hmk
      have h_last : (if (Fin.last m).val < k then (𝟙 : F) else 𝟘) = 𝟘 := by
        have hnot : ¬ (m < k) := Nat.not_lt_of_ge hk_le
        simp [hnot]
      rw [h_last, add_zero_f]
      exact ih hk_le

theorem finSum_mul_indicator {n k : Nat} (hk : k ≤ n) (lam : Fin n -> F) :
    finSum n (fun r : Fin n => lam r *f (if r.val < k then (𝟙 : F) else 𝟘)) =
    finSum k (fun j => lam ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩) := by
  induction n with
  | zero =>
    have hk0 : k = 0 := Nat.le_zero.mp hk
    subst hk0; rfl
  | succ m ih =>
    change finSum m (fun i : Fin m => lam i.castSucc *f (if i.castSucc.val < k then (𝟙 : F) else 𝟘)) +f
           (lam (Fin.last m) *f (if (Fin.last m).val < k then (𝟙 : F) else 𝟘)) =
           finSum k (fun j => lam ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩)
    cases Nat.eq_or_lt_of_le hk with
    | inl hmk =>
      subst hmk
      have h_last : (if (Fin.last m).val < m + 1 then (𝟙 : F) else 𝟘) = 𝟙 := by simp
      rw [h_last, mul_one_f]
      have h_cast : finSum m (fun i : Fin m => lam i.castSucc *f (if i.castSucc.val < m + 1 then (𝟙 : F) else 𝟘)) =
                    finSum m (fun i => lam ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) := by
        apply finSum_congr
        intro i
        have hi : i.castSucc.val < m + 1 := Nat.lt_succ_of_lt i.isLt
        have hite : (if i.castSucc.val < m + 1 then (𝟙 : F) else 𝟘) = 𝟙 := by
          split
          · rfl
          · contradiction
        rw [hite, mul_one_f]
        rfl
      rw [h_cast]
      rfl
    | inr hmk =>
      have hk_le : k ≤ m := Nat.le_of_lt_succ hmk
      have h_last : (if (Fin.last m).val < k then (𝟙 : F) else 𝟘) = 𝟘 := by
        have hnot : ¬ (m < k) := Nat.not_lt_of_ge hk_le
        simp [hnot]
      rw [h_last, mul_zero_f, add_zero_f]
      exact ih hk_le (fun i => lam i.castSucc)

theorem abel_summation_majorization
    (n k : Nat) (hk : k ≤ n)
    (lam alpha : Fin n -> F)
    (h_lam_nn : ∀ r, 𝟘 ≤f lam r)
    (h_lam_dec : ∀ r1 r2 : Fin n, r1.val ≤ r2.val -> lam r2 ≤f lam r1)
    (h_alpha_nn : ∀ r, 𝟘 ≤f alpha r)
    (h_alpha_le1 : ∀ r, alpha r ≤f 𝟙)
    (h_alpha_sum : finSum n alpha = finSum k (fun _ => 𝟙)) :
    finSum n (fun r => lam r *f alpha r) ≤f finSum k (fun j => lam ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩) := by
  cases Nat.eq_or_lt_of_le hk with
  | inl heq =>
    subst heq
    have h1 : finSum k (fun r => lam r *f alpha r) ≤f finSum k (fun r => lam r *f 𝟙) := by
      apply finSum_le_finSum
      intro r
      exact mul_le_mul_of_nonneg_left_f (h_alpha_le1 r) (h_lam_nn r)
    have h2 : finSum k (fun r => lam r *f 𝟙) = finSum k (fun j => lam ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_refl k)⟩) := by
      apply finSum_congr; intro r; rw [mul_one_f]
    rw [h2] at h1
    exact h1
  | inr hlt =>
    let kFin : Fin n := ⟨k, hlt⟩
    let piv : F := lam kFin
    let chi : Fin n -> F := fun r => if r.val < k then 𝟙 else 𝟘
    have h_chi_sum : finSum n chi = finSum k (fun _ => 𝟙) := finSum_indicator_ones n k hk
    have h_chi_lam : finSum n (fun r => lam r *f chi r) =
        finSum k (fun j => lam ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩) :=
      finSum_mul_indicator hk lam
    rw [← h_chi_lam]
    have h_term_le : ∀ r : Fin n, ((lam r -f piv) *f (alpha r -f chi r)) ≤f 𝟘 := by
      intro r
      by_cases hr : r.val < k
      · have hchi1 : chi r = 𝟙 := by dsimp [chi]; simp [hr]
        rw [hchi1]
        have hpiv_le : piv ≤f lam r := h_lam_dec r kFin (Nat.le_of_lt hr)
        have hd1 : 𝟘 ≤f (lam r -f piv) := (sub_nonneg_iff_le_f piv (lam r)).mpr hpiv_le
        have hd2 : 𝟘 ≤f (𝟙 -f alpha r) := (sub_nonneg_iff_le_f (alpha r) 𝟙).mpr (h_alpha_le1 r)
        have hp_nn : 𝟘 ≤f ((lam r -f piv) *f (𝟙 -f alpha r)) := mul_nonneg_f hd1 hd2
        have hneg := neg_le_neg_f hp_nn
        rw [neg_zero_f] at hneg
        have heq : -f ((lam r -f piv) *f (𝟙 -f alpha r)) = (lam r -f piv) *f (alpha r -f 𝟙) := by
          rw [← mul_neg_right_f]
          congr 1
          unfold fsub
          rw [neg_add_f, neg_neg_f, LinOrdField.add_comm]
        rw [heq] at hneg
        exact hneg
      · have hchi0 : chi r = 𝟘 := by dsimp [chi]; simp [hr]
        rw [hchi0]
        have hkr : kFin.val ≤ r.val := Nat.le_of_not_lt hr
        have hlam_le : lam r ≤f piv := h_lam_dec kFin r hkr
        have hd1 : 𝟘 ≤f (piv -f lam r) := (sub_nonneg_iff_le_f (lam r) piv).mpr hlam_le
        have hd2 : 𝟘 ≤f (alpha r -f 𝟘) := by
          unfold fsub; rw [neg_zero_f, add_zero_f]; exact h_alpha_nn r
        have hp_nn : 𝟘 ≤f ((piv -f lam r) *f (alpha r -f 𝟘)) := mul_nonneg_f hd1 hd2
        have hneg := neg_le_neg_f hp_nn
        rw [neg_zero_f] at hneg
        have heq : -f ((piv -f lam r) *f (alpha r -f 𝟘)) = (lam r -f piv) *f (alpha r -f 𝟘) := by
          rw [← neg_mul_left_f]
          congr 1
          unfold fsub
          rw [neg_add_f, neg_neg_f, LinOrdField.add_comm]
        rw [heq] at hneg
        exact hneg
    have h_sum_le0 : finSum n (fun r => (lam r -f piv) *f (alpha r -f chi r)) ≤f 𝟘 := by
      rw [← finSum_zero n]
      exact finSum_le_finSum h_term_le
    have h_sum_diff0 : finSum n (fun r => alpha r -f chi r) = 𝟘 := by
      unfold fsub
      rw [finSum_add alpha (fun r => -f chi r), finSum_neg chi, h_alpha_sum, h_chi_sum]
      exact sub_self_f (finSum k (fun _ => 𝟙))
    have h_diff_id : finSum n (fun r => (lam r -f piv) *f (alpha r -f chi r)) =
        finSum n (fun r => lam r *f alpha r) -f finSum n (fun r => lam r *f chi r) := by
      have hpoint : ∀ r, (lam r -f piv) *f (alpha r -f chi r) =
          (lam r *f alpha r +f (-f (lam r *f chi r))) +f (-f (piv *f (alpha r -f chi r))) := by
        intro r
        unfold fsub
        rw [right_distrib_f, LinOrdField.left_distrib, LinOrdField.left_distrib,
            mul_neg_right_f, mul_neg_right_f, neg_mul_left_f, neg_mul_left_f]
        have h1 : ((-f (piv *f alpha r)) +f (-f (-f (piv *f chi r)))) = -f (piv *f (alpha r +f (-f chi r))) := by
          rw [LinOrdField.left_distrib, mul_neg_right_f, neg_add_f]
        rw [h1, LinOrdField.add_assoc (lam r *f alpha r)]
      rw [finSum_congr hpoint, finSum_add, finSum_add]
      have hneg_chi : finSum n (fun r => -f (lam r *f chi r)) = -f finSum n (fun r => lam r *f chi r) :=
        finSum_neg (fun r => lam r *f chi r)
      have hneg_piv : finSum n (fun r => -f (piv *f (alpha r -f chi r))) = 𝟘 := by
        rw [finSum_neg (fun r => piv *f (alpha r -f chi r)),
            finSum_mul_left piv (fun r => alpha r -f chi r),
            h_sum_diff0, mul_zero_f, neg_zero_f]
      rw [hneg_chi, hneg_piv, add_zero_f]
      rfl
    rw [h_diff_id] at h_sum_le0
    have h1 := add_le_add_right_f (finSum n (fun r => lam r *f alpha r) -f finSum n (fun r => lam r *f chi r)) 𝟘
               (finSum n (fun r => lam r *f chi r)) h_sum_le0
    unfold fsub at h1
    rw [LinOrdField.add_assoc, LinOrdField.add_left_neg, add_zero_f, LinOrdField.zero_add] at h1
    exact h1

theorem finSum_delta {m : Nat} (i0 : Fin m) (f : Fin m -> F) :
    finSum m (fun l => (if i0 = l then (𝟙 : F) else 𝟘) *f f l) = f i0 := by
  induction m with
  | zero => exact Fin.elim0 i0
  | succ p ih =>
    change finSum p (fun l : Fin p => (if i0 = l.castSucc then (𝟙 : F) else 𝟘) *f f l.castSucc) +f
           ((if i0 = Fin.last p then (𝟙 : F) else 𝟘) *f f (Fin.last p)) = f i0
    cases i0 using Fin.lastCases with
    | last =>
      have h1 : finSum p (fun l : Fin p => (if Fin.last p = l.castSucc then (𝟙 : F) else 𝟘) *f f l.castSucc) = 𝟘 := by
        have hz : finSum p (fun l : Fin p => (if Fin.last p = l.castSucc then (𝟙 : F) else 𝟘) *f f l.castSucc) =
                  finSum p (fun _ => (𝟘 : F)) := by
          apply finSum_congr
          intro l
          have hne : Fin.last p ≠ l.castSucc := fun h => Nat.ne_of_gt l.isLt (congrArg Fin.val h)
          simp [hne, zero_mul_f]
        rw [hz, finSum_zero]
      rw [h1, LinOrdField.zero_add]
      simp [LinOrdField.one_mul]
    | cast j0 =>
      have hne : j0.castSucc ≠ Fin.last p := fun h => Nat.ne_of_lt j0.isLt (congrArg Fin.val h)
      have hlast : (if j0.castSucc = Fin.last p then (𝟙 : F) else 𝟘) *f f (Fin.last p) = 𝟘 := by
        simp [hne, zero_mul_f]
      rw [hlast, add_zero_f]
      have hc : ∀ l : Fin p, (if j0.castSucc = l.castSucc then (𝟙 : F) else 𝟘) *f f l.castSucc =
          (if j0 = l then (𝟙 : F) else 𝟘) *f f l.castSucc := by
        intro l
        by_cases hjl : j0 = l
        · subst hjl; simp
        · have hjl' : j0.castSucc ≠ l.castSucc := fun h => hjl (Fin.ext (congrArg (@Fin.val (p + 1)) h))
          simp [hjl, hjl']
      rw [finSum_congr hc]
      exact ih j0 (fun l => f l.castSucc)

theorem finSum_prefix_le {n : Nat} (m : Nat) (hm : m ≤ n) (f : Fin n -> F)
    (hf : ∀ j, 𝟘 ≤f f j) :
    finSum m (fun j => f ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩) ≤f finSum n f := by
  induction n with
  | zero =>
    have hm0 : m = 0 := Nat.le_zero.mp hm
    subst hm0; exact LinOrdField.le_refl 𝟘
  | succ p ih =>
    cases Nat.eq_or_lt_of_le hm with
    | inl hmp =>
      subst hmp
      have heq : finSum (p + 1) (fun j => f ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_refl (p + 1))⟩) =
                 finSum (p + 1) f := by
        apply finSum_congr; intro j; rfl
      rw [heq]
      exact LinOrdField.le_refl _
    | inr hmp =>
      have hle_p : m ≤ p := Nat.le_of_lt_succ hmp
      have ih_res := ih hle_p (fun (j : Fin p) => f j.castSucc) (fun (j : Fin p) => hf j.castSucc)
      have heq : finSum m (fun j => f ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩) =
                 finSum m (fun j => (fun (x : Fin p) => f x.castSucc) ⟨j.val, Nat.lt_of_lt_of_le j.isLt hle_p⟩) := by
        apply finSum_congr; intro j; rfl
      rw [heq]
      change _ ≤f (finSum p (fun i => f i.castSucc) +f f (Fin.last p))
      have hlast : 𝟘 ≤f f (Fin.last p) := hf (Fin.last p)
      have hstep := LinOrdField.add_le_add_left 𝟘 (f (Fin.last p)) (finSum p (fun i => f i.castSucc)) hlast
      rw [add_zero_f] at hstep
      exact LinOrdField.le_trans _ _ _ ih_res hstep

theorem ky_fan_hadamard_majorization
    (n k : Nat) (hk : k ≤ n)
    (lam : Fin n -> F)
    (v : Fin n -> Fin n -> F)
    (C : Fin n -> Fin n -> F)
    (w : Fin n -> Fin n -> F)
    (h_lam_nn : ∀ r, 𝟘 ≤f lam r)
    (h_lam_dec : ∀ r1 r2 : Fin n, r1.val ≤ r2.val -> lam r2 ≤f lam r1)
    (hv_norm : ∀ r, finSum n (fun i => v r i *f v r i) = 𝟙)
    (hv_compl : ∀ i l, finSum n (fun r => v r i *f v r l) = if i = l then 𝟙 else 𝟘)
    (hC_psd : ∀ u : Fin n -> F, 𝟘 ≤f quadForm n C u)
    (hC_diag : ∀ i, C i i = 𝟙)
    (hw_norm : ∀ j, finSum n (fun i => w j i *f w j i) = 𝟙)
    (hw_compl : ∀ i l, finSum n (fun j => w j i *f w j l) = if i = l then 𝟙 else 𝟘) :
    let A : Fin n -> Fin n -> F := fun i l => finSum n (fun r => lam r *f (v r i *f v r l))
    finSum k (fun j => quadForm n (fun i l => A i l *f C i l) (w ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩)) ≤f
    finSum k (fun j => lam ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩) := by
  intro A
  let wK : Fin k -> Fin n -> F := fun j => w ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩
  let alpha : Fin n -> F := fun r =>
    finSum k (fun j => quadForm n C (fun i => v r i *f wK j i))
  have h_id : finSum k (fun j => quadForm n (fun i l => A i l *f C i l) (wK j)) =
              finSum n (fun r => lam r *f alpha r) := by
    have h_inner : ∀ j : Fin k,
        quadForm n (fun i l => A i l *f C i l) (wK j) =
        finSum n (fun r => lam r *f quadForm n C (fun i => v r i *f wK j i)) := by
      intro j
      unfold quadForm
      have h_i : ∀ i : Fin n,
          finSum n (fun l => wK j i *f ((A i l *f C i l) *f wK j l)) =
          finSum n (fun r => lam r *f finSum n (fun l => (v r i *f wK j i) *f (C i l *f (v r l *f wK j l)))) := by
        intro i
        have h_l : ∀ l : Fin n,
            wK j i *f ((A i l *f C i l) *f wK j l) =
            finSum n (fun r => lam r *f ((v r i *f wK j i) *f (C i l *f (v r l *f wK j l)))) := by
          intro l
          dsimp [A]
          rw [← finSum_mul_right (fun r => lam r *f (v r i *f v r l)) (C i l),
              ← finSum_mul_right (fun r => (lam r *f (v r i *f v r l)) *f C i l) (wK j l),
              ← finSum_mul_left (wK j i)]
          apply finSum_congr
          intro r
          calc wK j i *f ((lam r *f (v r i *f v r l) *f C i l) *f wK j l)
              = lam r *f (wK j i *f ((v r i *f v r l) *f (C i l *f wK j l))) := by
                rw [LinOrdField.mul_assoc (lam r) _ (C i l), LinOrdField.mul_assoc (lam r) _ (wK j l),
                    ← LinOrdField.mul_assoc (wK j i) (lam r), LinOrdField.mul_comm (wK j i) (lam r),
                    LinOrdField.mul_assoc (lam r), LinOrdField.mul_assoc (v r i *f v r l) (C i l) (wK j l)]
            _ = lam r *f ((v r i *f wK j i) *f (C i l *f (v r l *f wK j l))) := by
                congr 1
                calc wK j i *f ((v r i *f v r l) *f (C i l *f wK j l))
                    = wK j i *f (v r i *f (v r l *f (C i l *f wK j l))) := by rw [LinOrdField.mul_assoc (v r i)]
                  _ = (wK j i *f v r i) *f (v r l *f (C i l *f wK j l)) := by rw [← LinOrdField.mul_assoc]
                  _ = (v r i *f wK j i) *f (C i l *f (v r l *f wK j l)) := by
                    rw [LinOrdField.mul_comm (wK j i) (v r i)]
                    congr 1
                    rw [← LinOrdField.mul_assoc (v r l), LinOrdField.mul_comm (v r l) (C i l),
                        LinOrdField.mul_assoc (C i l)]
        rw [finSum_congr h_l, finSum_comm (fun l r => lam r *f ((v r i *f wK j i) *f (C i l *f (v r l *f wK j l))))]
        apply finSum_congr
        intro r
        rw [finSum_mul_left (lam r)]
      rw [finSum_congr h_i, finSum_comm (fun i r => lam r *f finSum n (fun l => (v r i *f wK j i) *f (C i l *f (v r l *f wK j l))))]
      apply finSum_congr
      intro r
      rw [finSum_mul_left (lam r)]
    rw [finSum_congr h_inner, finSum_comm (fun j r => lam r *f quadForm n C (fun i => v r i *f wK j i))]
    apply finSum_congr
    intro r
    dsimp [alpha]
    rw [finSum_mul_left (lam r)]
  rw [h_id]
  have h_alpha_nn : ∀ r, 𝟘 ≤f alpha r := by
    intro r; dsimp [alpha]
    exact finSum_nonneg (fun j => hC_psd (fun i => v r i *f wK j i))
  have h_full_trace : ∀ (M : Fin n -> Fin n -> F),
      finSum n (fun j => quadForm n M (w j)) = finSum n (fun i => M i i) := by
    intro M
    unfold quadForm
    rw [finSum_comm (fun j i => finSum n (fun l => w j i *f (M i l *f w j l)))]
    apply finSum_congr
    intro i
    rw [finSum_comm (fun j l => w j i *f (M i l *f w j l))]
    have h_l : ∀ l : Fin n,
        finSum n (fun j => w j i *f (M i l *f w j l)) = (if i = l then (𝟙 : F) else 𝟘) *f M i l := by
      intro l
      have heq : ∀ j : Fin n, w j i *f (M i l *f w j l) = (w j i *f w j l) *f M i l := by
        intro j
        rw [LinOrdField.mul_comm (M i l) (w j l), ← LinOrdField.mul_assoc]
      rw [finSum_congr heq, finSum_mul_right _ (M i l), hw_compl i l]
    rw [finSum_congr h_l]
    exact finSum_delta i (fun l => M i l)
  have h_alpha_le1 : ∀ r : Fin n, alpha r ≤f 𝟙 := by
    intro r
    let Mr : Fin n -> Fin n -> F := fun i l => v r i *f (C i l *f v r l)
    have h_quad_eq : ∀ j : Fin n,
        quadForm n C (fun i => v r i *f w j i) = quadForm n Mr (w j) := by
      intro j
      unfold quadForm
      apply finSum_congr; intro i
      apply finSum_congr; intro l
      dsimp [Mr]
      calc (v r i *f w j i) *f (C i l *f (v r l *f w j l))
          = w j i *f (v r i *f (C i l *f (v r l *f w j l))) := by
            rw [LinOrdField.mul_comm (v r i) (w j i), LinOrdField.mul_assoc]
        _ = w j i *f ((v r i *f (C i l *f v r l)) *f w j l) := by
            congr 1
            rw [← LinOrdField.mul_assoc (C i l) (v r l) (w j l),
                ← LinOrdField.mul_assoc (v r i) (C i l *f v r l) (w j l)]
    have h_alpha_eq : alpha r = finSum k (fun j => quadForm n Mr (w ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩)) := by
      dsimp [alpha]
      apply finSum_congr; intro j
      exact h_quad_eq ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩
    have h_Mr_nn : ∀ j : Fin n, 𝟘 ≤f quadForm n Mr (w j) := by
      intro j
      rw [← h_quad_eq j]
      exact hC_psd (fun i => v r i *f w j i)
    rw [h_alpha_eq]
    have h_le_full := finSum_prefix_le k hk (fun j => quadForm n Mr (w j)) h_Mr_nn
    rw [h_full_trace Mr] at h_le_full
    have h_tr_eq : finSum n (fun i => Mr i i) = 𝟙 := by
      have hc : ∀ i : Fin n, Mr i i = v r i *f v r i := by
        intro i; dsimp [Mr]; rw [hC_diag i, LinOrdField.one_mul]
      rw [finSum_congr hc, hv_norm r]
    rw [h_tr_eq] at h_le_full
    exact h_le_full
  have h_alpha_sum : finSum n alpha = finSum k (fun _ => 𝟙) := by
    dsimp [alpha]
    rw [finSum_comm (fun r j => quadForm n C (fun i => v r i *f wK j i))]
    have h_each_j : ∀ j : Fin k,
        finSum n (fun r => quadForm n C (fun i => v r i *f wK j i)) = 𝟙 := by
      intro j
      unfold quadForm
      rw [finSum_comm (fun r i => finSum n (fun l => (v r i *f wK j i) *f (C i l *f (v r l *f wK j l))))]
      have h_i : ∀ i : Fin n,
          finSum n (fun r => finSum n (fun l => (v r i *f wK j i) *f (C i l *f (v r l *f wK j l)))) =
          wK j i *f (C i i *f wK j i) := by
        intro i
        rw [finSum_comm (fun r l => (v r i *f wK j i) *f (C i l *f (v r l *f wK j l)))]
        have h_l : ∀ l : Fin n,
            finSum n (fun r => (v r i *f wK j i) *f (C i l *f (v r l *f wK j l))) =
            (if i = l then (𝟙 : F) else 𝟘) *f (wK j i *f (C i l *f wK j l)) := by
          intro l
          have hc : ∀ r : Fin n,
              (v r i *f wK j i) *f (C i l *f (v r l *f wK j l)) =
              (v r i *f v r l) *f (wK j i *f (C i l *f wK j l)) := by
            intro r
            calc (v r i *f wK j i) *f (C i l *f (v r l *f wK j l))
                = v r i *f (wK j i *f (C i l *f (v r l *f wK j l))) := LinOrdField.mul_assoc _ _ _
              _ = v r i *f (v r l *f (wK j i *f (C i l *f wK j l))) := by
                  congr 1
                  calc wK j i *f (C i l *f (v r l *f wK j l))
                      = (wK j i *f C i l) *f (v r l *f wK j l) := (LinOrdField.mul_assoc _ _ _).symm
                    _ = ((wK j i *f C i l) *f v r l) *f wK j l := (LinOrdField.mul_assoc _ _ _).symm
                    _ = (v r l *f (wK j i *f C i l)) *f wK j l := by rw [LinOrdField.mul_comm (wK j i *f C i l) (v r l)]
                    _ = v r l *f ((wK j i *f C i l) *f wK j l) := LinOrdField.mul_assoc _ _ _
                    _ = v r l *f (wK j i *f (C i l *f wK j l)) := by rw [LinOrdField.mul_assoc (wK j i)]
              _ = (v r i *f v r l) *f (wK j i *f (C i l *f wK j l)) := (LinOrdField.mul_assoc _ _ _).symm
          rw [finSum_congr hc, finSum_mul_right _ (wK j i *f (C i l *f wK j l)), hv_compl i l]
        rw [finSum_congr h_l]
        exact finSum_delta i (fun l => wK j i *f (C i l *f wK j l))
      rw [finSum_congr h_i]
      have h_diag : ∀ i : Fin n, wK j i *f (C i i *f wK j i) = wK j i *f wK j i := by
        intro i; rw [hC_diag i, LinOrdField.one_mul]
      rw [finSum_congr h_diag]
      exact hw_norm ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩
    rw [finSum_congr h_each_j]
  exact abel_summation_majorization n k hk lam alpha h_lam_nn h_lam_dec h_alpha_nn h_alpha_le1 h_alpha_sum

end MatrixMajorization

-- ============================================================================
-- PART IV: CONCRETE RATIONAL INSTANCE (INHABITING LinOrdField) & AXIOM CHECK
-- ============================================================================

section RationalModel

private theorem ofNat_mul_eq (m n : Nat) : Int.ofNat (m * n) = Int.ofNat m * Int.ofNat n := rfl
private theorem ofNat_pos_of_pos {n : Nat} (h : 0 < n) : (0 : Int) < Int.ofNat n := Int.ofNat_lt.mpr h
private theorem ofNat_ne_zero_of_pos {n : Nat} (h : 0 < n) : Int.ofNat n ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.ne_of_gt h)
private theorem rearr4 (a b c d : Int) : (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [Int.mul_assoc a, Int.mul_left_comm b c d, ← Int.mul_assoc]
private theorem rearr4_swap (a b c d : Int) : (a * b) * (c * d) = (a * d) * (b * c) := by
  rw [Int.mul_comm c d]; exact rearr4 a b d c
private theorem rearr3 (a b c : Int) : (a * b) * c = (a * c) * b := by
  rw [Int.mul_assoc, Int.mul_comm b c, ← Int.mul_assoc]

structure QRep where
  num : Int
  den : Nat
  den_pos : 0 < den

def qEquiv (a b : QRep) : Prop :=
  a.num * Int.ofNat b.den = b.num * Int.ofNat a.den

theorem qEquiv_refl (a : QRep) : qEquiv a a := rfl

theorem qEquiv_symm {a b : QRep} (h : qEquiv a b) : qEquiv b a := h.symm

theorem qEquiv_trans {a b c : QRep} (hab : qEquiv a b) (hbc : qEquiv b c) : qEquiv a c := by
  unfold qEquiv at hab hbc ⊢
  have hb_ne : Int.ofNat b.den ≠ 0 := ofNat_ne_zero_of_pos b.den_pos
  have hmul : (a.num * Int.ofNat c.den) * Int.ofNat b.den = (c.num * Int.ofNat a.den) * Int.ofNat b.den := by
    calc (a.num * Int.ofNat c.den) * Int.ofNat b.den
        = (a.num * Int.ofNat b.den) * Int.ofNat c.den := rearr3 _ _ _
      _ = (b.num * Int.ofNat a.den) * Int.ofNat c.den := by rw [hab]
      _ = (b.num * Int.ofNat c.den) * Int.ofNat a.den := rearr3 _ _ _
      _ = (c.num * Int.ofNat b.den) * Int.ofNat a.den := by rw [hbc]
      _ = (c.num * Int.ofNat a.den) * Int.ofNat b.den := rearr3 _ _ _
  exact Int.eq_of_mul_eq_mul_right hb_ne hmul

instance qSetoid : Setoid QRep where
  r := qEquiv
  iseqv := ⟨qEquiv_refl, qEquiv_symm, qEquiv_trans⟩

def Q : Type := Quotient qSetoid

def qZero : Q := Quotient.mk qSetoid ⟨0, 1, Nat.zero_lt_one⟩
def qOne : Q := Quotient.mk qSetoid ⟨1, 1, Nat.zero_lt_one⟩

def qAddRep (a b : QRep) : QRep :=
  ⟨a.num * Int.ofNat b.den + b.num * Int.ofNat a.den, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def qNegRep (a : QRep) : QRep :=
  ⟨-a.num, a.den, a.den_pos⟩

def qMulRep (a b : QRep) : QRep :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def qInvRep (a : QRep) : QRep :=
  if h : a.num = 0 then ⟨0, 1, Nat.zero_lt_one⟩
  else if _hp : 0 < a.num then ⟨Int.ofNat a.den, a.num.natAbs, Int.natAbs_pos.mpr h⟩
  else ⟨-Int.ofNat a.den, a.num.natAbs, Int.natAbs_pos.mpr h⟩

def qLeRep (a b : QRep) : Prop :=
  a.num * Int.ofNat b.den ≤ b.num * Int.ofNat a.den

def qLtRep (a b : QRep) : Prop :=
  a.num * Int.ofNat b.den < b.num * Int.ofNat a.den

theorem qAdd_wd {a a' b b' : QRep} (ha : qEquiv a a') (hb : qEquiv b b') :
    qEquiv (qAddRep a b) (qAddRep a' b') := by
  unfold qEquiv at ha hb ⊢
  dsimp only [qAddRep]
  rw [ofNat_mul_eq, ofNat_mul_eq, Int.add_mul, Int.add_mul]
  rw [rearr4 a.num (Int.ofNat b.den) (Int.ofNat a'.den) (Int.ofNat b'.den),
      rearr4_swap b.num (Int.ofNat a.den) (Int.ofNat a'.den) (Int.ofNat b'.den),
      ha, hb,
      rearr4_swap a'.num (Int.ofNat a.den) (Int.ofNat b.den) (Int.ofNat b'.den),
      Int.mul_comm (Int.ofNat a.den) (Int.ofNat b.den),
      rearr4_swap b'.num (Int.ofNat b.den) (Int.ofNat a.den) (Int.ofNat a'.den),
      Int.mul_comm (Int.ofNat b.den) (Int.ofNat a.den)]

theorem qNeg_wd {a a' : QRep} (ha : qEquiv a a') : qEquiv (qNegRep a) (qNegRep a') := by
  unfold qEquiv at ha ⊢
  dsimp only [qNegRep]
  rw [Int.neg_mul, Int.neg_mul, ha]

theorem qMul_wd {a a' b b' : QRep} (ha : qEquiv a a') (hb : qEquiv b b') :
    qEquiv (qMulRep a b) (qMulRep a' b') := by
  unfold qEquiv at ha hb ⊢
  dsimp only [qMulRep]
  rw [ofNat_mul_eq, ofNat_mul_eq,
      rearr4 a.num b.num (Int.ofNat a'.den) (Int.ofNat b'.den), ha, hb,
      ← rearr4 a'.num (Int.ofNat a.den) b'.num (Int.ofNat b.den)]

theorem qInvRep_prop (a : QRep) (h : a.num ≠ 0) :
    (qInvRep a).num * a.num = Int.ofNat (qInvRep a).den * Int.ofNat a.den := by
  unfold qInvRep
  by_cases hp : 0 < a.num
  · simp [h, hp]
    have hna : (a.num.natAbs : Int) = a.num := Int.natAbs_of_nonneg (Int.le_of_lt hp)
    rw [hna, Int.mul_comm]
  · simp [h, hp]
    have hle : a.num ≤ 0 := Int.not_lt.mp hp
    have hna : (a.num.natAbs : Int) = -a.num := Int.ofNat_natAbs_of_nonpos hle
    rw [hna, Int.neg_mul, Int.neg_mul, Int.mul_comm]

theorem qInv_wd {a a' : QRep} (ha : qEquiv a a') : qEquiv (qInvRep a) (qInvRep a') := by
  by_cases h0 : a.num = 0
  · have h0' : a'.num = 0 := by
      unfold qEquiv at ha
      rw [h0, Int.zero_mul] at ha
      have hd : Int.ofNat a.den ≠ 0 := ofNat_ne_zero_of_pos a.den_pos
      rcases Int.mul_eq_zero.mp ha.symm with h | h
      · exact h
      · exact False.elim (hd h)
    unfold qEquiv qInvRep
    simp [h0, h0']
  · have h0' : a'.num ≠ 0 := by
      intro h0'
      unfold qEquiv at ha
      rw [h0', Int.zero_mul] at ha
      have hd : Int.ofNat a'.den ≠ 0 := ofNat_ne_zero_of_pos a'.den_pos
      rcases Int.mul_eq_zero.mp ha with h | h
      · exact h0 h
      · exact hd h
    unfold qEquiv
    have p1 := qInvRep_prop a h0
    have p2 := qInvRep_prop a' h0'
    have hmul : ((qInvRep a).num * Int.ofNat (qInvRep a').den) * (a.num * Int.ofNat a'.den) =
                ((qInvRep a').num * Int.ofNat (qInvRep a).den) * (a'.num * Int.ofNat a.den) := by
      calc ((qInvRep a).num * Int.ofNat (qInvRep a').den) * (a.num * Int.ofNat a'.den)
          = ((qInvRep a).num * a.num) * (Int.ofNat (qInvRep a').den * Int.ofNat a'.den) := rearr4 _ _ _ _
        _ = (Int.ofNat (qInvRep a).den * Int.ofNat a.den) * ((qInvRep a').num * a'.num) := by rw [p1, p2]
        _ = ((qInvRep a').num * Int.ofNat (qInvRep a).den) * (a'.num * Int.ofNat a.den) := by
              rw [Int.mul_comm (Int.ofNat (qInvRep a).den * Int.ofNat a.den)]
              exact rearr4 _ _ _ _
    unfold qEquiv at ha
    rw [ha] at hmul
    have hne : a'.num * Int.ofNat a.den ≠ 0 := by
      intro hz
      rcases Int.mul_eq_zero.mp hz with h | h
      · exact h0' h
      · exact ofNat_ne_zero_of_pos a.den_pos h
    exact Int.eq_of_mul_eq_mul_right hne hmul

theorem qLe_wd {a a' b b' : QRep} (ha : qEquiv a a') (hb : qEquiv b b') :
    qLeRep a b = qLeRep a' b' := by
  apply propext
  unfold qEquiv at ha hb
  unfold qLeRep
  have hd_pos : 0 < Int.ofNat a'.den * Int.ofNat b'.den :=
    Int.mul_pos (ofNat_pos_of_pos a'.den_pos) (ofNat_pos_of_pos b'.den_pos)
  have hd_pos2 : 0 < Int.ofNat a.den * Int.ofNat b.den :=
    Int.mul_pos (ofNat_pos_of_pos a.den_pos) (ofNat_pos_of_pos b.den_pos)
  constructor
  · intro h
    have h1 := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hd_pos)
    rw [rearr4 a.num (Int.ofNat b.den) (Int.ofNat a'.den) (Int.ofNat b'.den),
        rearr4_swap b.num (Int.ofNat a.den) (Int.ofNat a'.den) (Int.ofNat b'.den),
        ha, hb,
        rearr4_swap a'.num (Int.ofNat a.den) (Int.ofNat b.den) (Int.ofNat b'.den),
        Int.mul_comm (Int.ofNat a.den) (Int.ofNat b.den),
        rearr4_swap b'.num (Int.ofNat b.den) (Int.ofNat a.den) (Int.ofNat a'.den),
        Int.mul_comm (Int.ofNat b.den) (Int.ofNat a.den)] at h1
    exact Int.le_of_mul_le_mul_right h1 hd_pos2
  · intro h
    have h1 := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hd_pos2)
    rw [rearr4 a'.num (Int.ofNat b'.den) (Int.ofNat a.den) (Int.ofNat b.den),
        rearr4_swap b'.num (Int.ofNat a'.den) (Int.ofNat a.den) (Int.ofNat b.den),
        ← ha, ← hb,
        rearr4_swap a.num (Int.ofNat a'.den) (Int.ofNat b'.den) (Int.ofNat b.den),
        Int.mul_comm (Int.ofNat a'.den) (Int.ofNat b'.den),
        rearr4_swap b.num (Int.ofNat b'.den) (Int.ofNat a'.den) (Int.ofNat a.den),
        Int.mul_comm (Int.ofNat b'.den) (Int.ofNat a'.den)] at h1
    exact Int.le_of_mul_le_mul_right h1 hd_pos

def qAdd : Q -> Q -> Q := Quotient.lift₂ (fun a b => Quotient.mk qSetoid (qAddRep a b))
  (fun _ _ _ _ ha hb => Quotient.sound (qAdd_wd ha hb))

def qNeg : Q -> Q := Quotient.lift (fun a => Quotient.mk qSetoid (qNegRep a))
  (fun _ _ ha => Quotient.sound (qNeg_wd ha))

def qMul : Q -> Q -> Q := Quotient.lift₂ (fun a b => Quotient.mk qSetoid (qMulRep a b))
  (fun _ _ _ _ ha hb => Quotient.sound (qMul_wd ha hb))

def qInv : Q -> Q := Quotient.lift (fun a => Quotient.mk qSetoid (qInvRep a))
  (fun _ _ ha => Quotient.sound (qInv_wd ha))

def qLe : Q -> Q -> Prop := Quotient.lift₂ qLeRep (fun _ _ _ _ ha hb => qLe_wd ha hb)

def qLt (a b : Q) : Prop := qLe a b ∧ ¬ qLe b a

private theorem qLe_mk (x y : QRep) :
    qLe (Quotient.mk qSetoid x) (Quotient.mk qSetoid y) = qLeRep x y := rfl

private theorem qLt_mk (x y : QRep) :
    qLt (Quotient.mk qSetoid x) (Quotient.mk qSetoid y) = qLtRep x y := by
  unfold qLt qLtRep
  rw [qLe_mk, qLe_mk]
  apply propext
  unfold qLeRep
  omega

private theorem rearr_dist1 (a b c d e : Int) :
    a * (b * c) * (d * e * (d * c)) = a * b * (d * c) * (d * (e * c)) := by
  rw [← Int.mul_assoc a b c, rearr3 (a * b) c (d * e * (d * c)),
      Int.mul_assoc (a * b) (d * e * (d * c)) c,
      Int.mul_comm (d * e) (d * c),
      Int.mul_assoc (d * c) (d * e) c,
      Int.mul_assoc d e c,
      ← Int.mul_assoc (a * b) (d * c)]

private theorem rearr_dist2 (a b c d e : Int) :
    a * (b * e) * (d * e * (d * c)) = a * b * (d * e) * (d * (e * c)) := by
  rw [← Int.mul_assoc a b e, rearr3 (a * b) e (d * e * (d * c)),
      Int.mul_assoc (a * b) (d * e * (d * c)) e,
      Int.mul_assoc (d * e) (d * c) e,
      Int.mul_assoc d c e, Int.mul_comm c e,
      ← Int.mul_assoc (a * b) (d * e)]

instance : LinOrdField Q where
  zero := qZero
  one := qOne
  add := qAdd
  neg := qNeg
  mul := qMul
  inv := qInv
  le := qLe
  lt := qLt
  add_assoc := by
    intro a b c
    refine Quotient.inductionOn₃ a b c (fun x y z => Quotient.sound ?_)
    change qEquiv (qAddRep (qAddRep x y) z) (qAddRep x (qAddRep y z))
    unfold qEquiv
    dsimp only [qAddRep]
    repeat rw [ofNat_mul_eq]
    rw [Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_assoc]
    congr 1
    · rw [Int.mul_assoc x.num (Int.ofNat y.den) (Int.ofNat z.den),
          Int.mul_assoc (Int.ofNat x.den) (Int.ofNat y.den) (Int.ofNat z.den)]
    · rw [Int.add_mul]
      congr 1
      · rw [Int.mul_assoc y.num (Int.ofNat x.den) (Int.ofNat z.den),
            Int.mul_comm (Int.ofNat x.den) (Int.ofNat z.den),
            ← Int.mul_assoc y.num (Int.ofNat z.den) (Int.ofNat x.den),
            Int.mul_assoc (Int.ofNat x.den) (Int.ofNat y.den) (Int.ofNat z.den)]
      · rw [Int.mul_assoc (Int.ofNat x.den) (Int.ofNat y.den) (Int.ofNat z.den),
            Int.mul_comm (Int.ofNat x.den) (Int.ofNat y.den),
            ← Int.mul_assoc z.num (Int.ofNat y.den) (Int.ofNat x.den)]
  add_comm := by
    intro a b
    refine Quotient.inductionOn₂ a b (fun x y => Quotient.sound ?_)
    change qEquiv (qAddRep x y) (qAddRep y x)
    unfold qEquiv
    dsimp only [qAddRep]
    rw [ofNat_mul_eq, ofNat_mul_eq, Int.add_comm (x.num * Int.ofNat y.den), Int.mul_comm (Int.ofNat x.den) (Int.ofNat y.den)]
  zero_add := by
    intro a
    refine Quotient.inductionOn a (fun x => Quotient.sound ?_)
    change qEquiv (qAddRep ⟨0, 1, Nat.zero_lt_one⟩ x) x
    unfold qEquiv
    dsimp only [qAddRep]
    simp [Int.zero_mul, Int.zero_add, Nat.one_mul]
  add_left_neg := by
    intro a
    refine Quotient.inductionOn a (fun x => Quotient.sound ?_)
    change qEquiv (qAddRep (qNegRep x) x) ⟨0, 1, Nat.zero_lt_one⟩
    unfold qEquiv
    dsimp only [qAddRep, qNegRep]
    simp only [Int.neg_mul, Int.add_left_neg, Int.zero_mul]
  mul_assoc := by
    intro a b c
    refine Quotient.inductionOn₃ a b c (fun x y z => Quotient.sound ?_)
    change qEquiv (qMulRep (qMulRep x y) z) (qMulRep x (qMulRep y z))
    unfold qEquiv
    dsimp only [qMulRep]
    repeat rw [ofNat_mul_eq]
    rw [Int.mul_assoc x.num, Int.mul_assoc (Int.ofNat x.den)]
  mul_comm := by
    intro a b
    refine Quotient.inductionOn₂ a b (fun x y => Quotient.sound ?_)
    change qEquiv (qMulRep x y) (qMulRep y x)
    unfold qEquiv
    dsimp only [qMulRep]
    rw [ofNat_mul_eq, ofNat_mul_eq, Int.mul_comm x.num y.num, Int.mul_comm (Int.ofNat x.den) (Int.ofNat y.den)]
  one_mul := by
    intro a
    refine Quotient.inductionOn a (fun x => Quotient.sound ?_)
    change qEquiv (qMulRep ⟨1, 1, Nat.zero_lt_one⟩ x) x
    unfold qEquiv
    dsimp only [qMulRep]
    simp [Int.one_mul, Nat.one_mul]
  left_distrib := by
    intro a b c
    refine Quotient.inductionOn₃ a b c (fun x y z => Quotient.sound ?_)
    change qEquiv (qMulRep x (qAddRep y z)) (qAddRep (qMulRep x y) (qMulRep x z))
    unfold qEquiv
    dsimp only [qAddRep, qMulRep]
    repeat rw [ofNat_mul_eq]
    rw [Int.mul_add, Int.add_mul, Int.add_mul]
    congr 1
    · exact rearr_dist1 x.num y.num (Int.ofNat z.den) (Int.ofNat x.den) (Int.ofNat y.den)
    · exact rearr_dist2 x.num z.num (Int.ofNat z.den) (Int.ofNat x.den) (Int.ofNat y.den)
  mul_inv_cancel := by
    intro a ha
    refine Quotient.inductionOn a (fun x hx => Quotient.sound ?_) ha
    have hx_ne : x.num ≠ 0 := by
      intro h0
      apply hx
      apply Quotient.sound
      change qEquiv x ⟨0, 1, Nat.zero_lt_one⟩
      unfold qEquiv
      simp [h0, Int.zero_mul]
    change qEquiv (qMulRep x (qInvRep x)) ⟨1, 1, Nat.zero_lt_one⟩
    unfold qEquiv
    dsimp only [qMulRep]
    rw [ofNat_mul_eq]
    have h1 : Int.ofNat 1 = (1 : Int) := rfl
    rw [h1, Int.mul_one, Int.one_mul]
    rw [Int.mul_comm x.num (qInvRep x).num, qInvRep_prop x hx_ne, Int.mul_comm]
  zero_ne_one := by
    intro h
    have heq := Quotient.exact h
    change qEquiv ⟨0, 1, Nat.zero_lt_one⟩ ⟨1, 1, Nat.zero_lt_one⟩ at heq
    unfold qEquiv at heq
    have hc : (0 : Int) = 1 := heq
    exact absurd hc (by decide)
  le_refl := by
    intro a
    refine Quotient.inductionOn a (fun x => Int.le_refl _)
  le_trans := by
    intro a b c
    refine Quotient.inductionOn₃ a b c (fun x y z hxy hyz => ?_)
    rw [qLe_mk] at hxy hyz ⊢
    unfold qLeRep at hxy hyz ⊢
    have hyd : 0 < Int.ofNat y.den := ofNat_pos_of_pos y.den_pos
    have h1 := Int.mul_le_mul_of_nonneg_right hxy (Int.le_of_lt (ofNat_pos_of_pos z.den_pos))
    have h2 := Int.mul_le_mul_of_nonneg_right hyz (Int.le_of_lt (ofNat_pos_of_pos x.den_pos))
    rw [rearr3 y.num (Int.ofNat x.den) (Int.ofNat z.den)] at h1
    have h3 := Int.le_trans h1 h2
    rw [rearr3 x.num (Int.ofNat y.den) (Int.ofNat z.den),
        rearr3 z.num (Int.ofNat y.den) (Int.ofNat x.den)] at h3
    exact Int.le_of_mul_le_mul_right h3 hyd
  le_antisymm := by
    intro a b
    refine Quotient.inductionOn₂ a b (fun x y hxy hyx => Quotient.sound ?_)
    exact Int.le_antisymm hxy hyx
  le_total := by
    intro a b
    refine Quotient.inductionOn₂ a b (fun x y => Int.le_total _ _)
  lt_iff_le_not_le := fun _ _ => Iff.rfl
  add_le_add_left := by
    intro a b c hab
    refine Quotient.inductionOn₃ a b c (fun x y z hxy => ?_) hab
    change qLe (Quotient.mk qSetoid (qAddRep z x)) (Quotient.mk qSetoid (qAddRep z y))
    rw [qLe_mk]
    rw [qLe_mk] at hxy
    unfold qLeRep at hxy ⊢
    dsimp only [qAddRep]
    rw [ofNat_mul_eq, ofNat_mul_eq, Int.add_mul, Int.add_mul]
    have h1 := Int.mul_le_mul_of_nonneg_right hxy
      (Int.le_of_lt (Int.mul_pos (ofNat_pos_of_pos z.den_pos) (ofNat_pos_of_pos z.den_pos)))
    rw [rearr4_swap z.num (Int.ofNat x.den) (Int.ofNat z.den) (Int.ofNat y.den),
        Int.mul_comm (Int.ofNat x.den) (Int.ofNat z.den)]
    apply Int.add_le_add_left
    rw [rearr4_swap x.num (Int.ofNat z.den) (Int.ofNat z.den) (Int.ofNat y.den),
        rearr4_swap y.num (Int.ofNat z.den) (Int.ofNat z.den) (Int.ofNat x.den)]
    exact h1
  mul_pos := by
    intro a b ha hb
    refine Quotient.inductionOn₂ a b (fun x y hax hby => ?_) ha hb
    change qLt (Quotient.mk qSetoid ⟨0, 1, Nat.zero_lt_one⟩) (Quotient.mk qSetoid x) at hax
    change qLt (Quotient.mk qSetoid ⟨0, 1, Nat.zero_lt_one⟩) (Quotient.mk qSetoid y) at hby
    change qLt (Quotient.mk qSetoid ⟨0, 1, Nat.zero_lt_one⟩) (Quotient.mk qSetoid (qMulRep x y))
    rw [qLt_mk] at hax hby ⊢
    unfold qLtRep at hax hby ⊢
    dsimp only [qMulRep]
    have h1 : Int.ofNat 1 = (1 : Int) := rfl
    simp only [Int.zero_mul] at hax hby ⊢
    rw [h1, Int.mul_one] at hax hby ⊢
    exact Int.mul_pos hax hby

end RationalModel

end FractionalLTCritical

#print axioms FractionalLTCritical.two_well_binding_exceeds_one
#print axioms FractionalLTCritical.spectral_ratio_exceeds_one_particle
#print axioms FractionalLTCritical.sign_change_obstruction
#print axioms FractionalLTCritical.parity_rayleigh_upper_bound
#print axioms FractionalLTCritical.eigenvalue_moment_lower_bound
#print axioms FractionalLTCritical.quadForm_monotone_entrywise
#print axioms FractionalLTCritical.rank2_critical_bound
#print axioms FractionalLTCritical.abel_summation_majorization
#print axioms FractionalLTCritical.ky_fan_hadamard_majorization
