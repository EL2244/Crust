import SeedEngine.Statement.Link
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! # The link in the exponent: sums, quotients, the two coins and the leaves -/
noncomputable section
namespace SeedEngine.Proof
open Finset Function Classical Common
open scoped ENNReal

/-! ## Uniform values of a group -/

/-- A uniform element of a group may be shifted by any function of a further uniform value. -/
theorem link_mean_shift {α β : Type} [Fintype α] [AddCommGroup α] [Fintype β] [Nonempty β] (s : β → α) (g : α → ℝ≥0∞) :
    mean (unif α) g = mean (unif α) fun a => mean (unif β) fun b => g (a + s b) := by
  rw [mean_comm, ← mean_const (unif β) (mean (unif α) g)]
  exact congrArg _ (funext fun b => (mean_unif_equiv (Equiv.addRight (s b)) g).symm)

/-- An additive map onto a group keeps the uniform distribution. -/
theorem link_mean_onto {α β : Type} [Fintype α] [Fintype β] [AddCommGroup α] [AddCommGroup β] (f : α →+ β)
    (hf : Surjective f) (g : β → ℝ≥0∞) : mean (unif α) (fun a => g (f a)) = mean (unif β) g := by
  rw [link_mean_shift (surjInv hf), ← mean_const (unif α) (mean (unif β) g)]
  refine congrArg _ (funext fun a => ?_)
  simp only [map_add, surjInv_eq hf]
  exact mean_unif_equiv (Equiv.addLeft (f a)) g

/-! ## The tested residue -/

theorem cast_hat {q : ℕ} [NeZero q] {T : Type} [Fintype T] (lam a : T → ZMod q) :
    (hat lam a : ZMod q) = ∑ ι, lam ι * a ι := ZMod.natCast_zmod_val _

theorem hat_lt {q : ℕ} [NeZero q] {T : Type} [Fintype T] (lam a : T → ZMod q) : hat lam a < q := ZMod.val_lt _

/-- Modulo `q` the quotient drops out of the slack. -/
theorem cast_slack (q Z e N k : ℕ) : (slack q Z e N k : ZMod q) = Z - e - N := by
  simp [slack]

theorem tieError : TieError := by
  intro q _ D L T _ _ _ V a B lam ν e N k
  have h : ∑ ι, lam ι * ∑ p, ∑ l, a p l ι * (V p l : ZMod q) = ∑ p, ∑ l, (∑ ι, lam ι * a p l ι) * (V p l : ZMod q) := by
    simp only [mul_sum, sum_mul, mul_assoc]
    rw [sum_comm]
    exact sum_congr rfl fun p _ => sum_comm
  simp only [cast_slack, Nat.cast_sum, Nat.cast_mul, cast_hat, ZMod.natCast_zmod_val, mul_sub, sum_sub_distrib,
    sum_add_distrib, h]
  ring

/-- If the tested residue is zero and the weighted gaps do not cancel the fixed values, some dealer has a slack other than
zero. -/
theorem exists_slack_ne_zero {q : ℕ} [NeZero q] {D L T : Type} [Fintype D] [Fintype L] [Fintype T] (V : D → L → ℕ)
    (a : D → L → T → ZMod q) (B lam : T → ZMod q) (ν e : D → ZMod q) (N k : D → ℕ)
    (h0 : ∑ p, (ν p + e p) - ∑ ι, lam ι * B ι = 0)
    (h : ∑ ι, lam ι * (∑ p, ∑ l, a p l ι * V p l - B ι) + ∑ p, (ν p - N p) ≠ 0) :
    ∃ p, slack q (∑ l, hat lam (a p l) * V p l) (e p).val (N p) (k p) ≠ 0 := by
  by_contra hn
  push Not at hn
  rw [tieError q D L T V a B lam ν e N k] at h0
  simp only [hn, Int.cast_zero, sum_const_zero, sub_zero] at h0
  exact h h0

/-- With true ties, true numbers `N` and no slack, the tested residue is zero. -/
theorem tie_zero {q : ℕ} [NeZero q] {D L T : Type} [Fintype D] [Fintype L] [Fintype T] (V : D → L → ℕ)
    (a : D → L → T → ZMod q) (B lam : T → ZMod q) (ν e : D → ZMod q) (N k : D → ℕ)
    (hg : ∀ ι, ∑ p, ∑ l, a p l ι * V p l = B ι) (hN : ∀ p, (N p : ZMod q) = ν p)
    (hs : ∀ p, slack q (∑ l, hat lam (a p l) * V p l) (e p).val (N p) (k p) = 0) :
    ∑ p, (ν p + e p) - ∑ ι, lam ι * B ι = 0 := by
  rw [tieError q D L T V a B lam ν e N k]
  simp [hg, hN, hs]

/-! ## The first coin -/

theorem firstCoin : FirstCoin := by
  intro q n _ T _ gap c hg
  obtain ⟨b, hb⟩ := Function.ne_iff.1 hg
  have hb : gap b ≠ 0 := hb
  let φ : (Fin n → T → ZMod q) →+ (Fin n → ZMod q) :=
    ⟨⟨fun lam t => ∑ ι, lam t ι * gap ι, by funext t; simp⟩, fun x y => by funext t; simp [add_mul, sum_add_distrib]⟩
  have hφ : Surjective φ := fun w => ⟨fun t ι => if ι = b then w t * (gap b)⁻¹ else 0, by
    funext t
    simp [φ, hb]⟩
  have h := link_mean_onto φ hφ fun w => ind (w = -c)
  rw [mean_ind_eq, unif_apply] at h
  refine (congrArg _ (funext fun lam => ind_congr ?_)).trans (h.trans ?_)
  · simp only [funext_iff, ← add_eq_zero_iff_eq_neg]; rfl
  · simp [ZMod.card]

/-! ## Sizes -/

/-- The sum of a dealer is at most `2²⁰ (q - 1) (2²³ - 1)`. -/
theorem sum_numbers_le {L : Type} [Fintype L] (a V : L → ℕ) (hL : Fintype.card L ≤ 2 ^ 20) (ha : ∀ l, a l < 8380417)
    (hV : ∀ l, V l < 2 ^ 23) : ∑ l, a l * V l ≤ 2 ^ 20 * (8380416 * (2 ^ 23 - 1)) := by
  calc ∑ l, a l * V l ≤ ∑ _l : L, 8380416 * (2 ^ 23 - 1) :=
        sum_le_sum fun l _ => Nat.mul_le_mul (Nat.le_of_lt_succ (ha l)) (Nat.le_sub_one_of_lt (hV l))
    _ ≤ _ := by rw [sum_const, card_univ, smul_eq_mul]; exact Nat.mul_le_mul_right _ hL

theorem sizes : Sizes := by
  intro L _ a V e N hL ha hV he hN
  have hZ := sum_numbers_le a V hL ha hV
  generalize ∑ l, a l * V l = Z at *
  refine ⟨fun k hk => ?_, fun h => ?_⟩
  · rw [abs_lt]; unfold slack; omega
  · unfold Nat.ModEq at h
    unfold slack
    omega

/-- Any bits and notes give a slack below `2⁶⁶` in size. -/
theorem slack_lt {L : Type} [Fintype L] (a V : L → ℕ) {e N k : ℕ} (hL : Fintype.card L ≤ 2 ^ 20) (ha : ∀ l, a l < 8380417)
    (hV : ∀ l, V l < 2 ^ 23) (he : e < 8380417) (hN : N < 8380417) (hk : k < 2 ^ 43) :
    |slack 8380417 (∑ l, a l * V l) e N k| < 2 ^ 66 :=
  ((sizes L a V e N hL ha hV he hN).1 k hk).trans (by norm_num)

/-- The note `e = Z - ν` and a number `N ≡ ν` meet `Z ≡ e + N`. -/
theorem note_modEq {q : ℕ} [NeZero q] (Z N : ℕ) (ν : ZMod q) (h : (N : ZMod q) = ν) :
    Z ≡ ((Z : ZMod q) - ν).val + N [MOD q] := by
  rw [← ZMod.natCast_eq_natCast_iff]
  simp [h]

/-- A number whose weights total less than `b` lies below `b`. -/
theorem number_lt {B : Type} [Fintype B] (w : B → ℕ) (β : B → Bool) {b : ℕ} (h : ∑ i, w i < b) : number w β < b :=
  lt_of_le_of_lt (sum_le_sum fun i _ => by cases β i <;> simp) h

/-! ## The second coin -/

/-- At most `|ε|` residues `x` modulo `n` solve `c + x ε = 0`. -/
theorem encard_solutions (n : ℕ) [NeZero n] {ε : ℤ} (hε : ε ≠ 0) (c : ZMod n) :
    {x : ZMod n | c + x * (ε : ZMod n) = 0}.encard ≤ ε.natAbs := by
  rcases {x : ZMod n | c + x * (ε : ZMod n) = 0}.eq_empty_or_nonempty with h | ⟨x₀, h₀⟩
  · rw [h]; simp
  have hk := IsAddCyclic.card_nsmul_eq_zero_le (α := ZMod n) (Int.natAbs_pos.2 hε)
  calc {x : ZMod n | c + x * (ε : ZMod n) = 0}.encard
      ≤ (↑(univ.filter fun a : ZMod n => ε.natAbs • a = 0) : Set (ZMod n)).encard := by
        refine Set.encard_le_encard_of_injOn (f := fun x => x - x₀) (fun x hx => ?_) fun x _ y _ h => sub_left_injective h
        have h1 : (x - x₀) * (ε : ZMod n) = 0 := by
          have a : c + x * (ε : ZMod n) = 0 := hx
          have b : c + x₀ * (ε : ZMod n) = 0 := h₀
          linear_combination a - b
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, nsmul_eq_mul]
        rcases Int.natAbs_eq ε with e | e
        · rw [e, Int.cast_natCast] at h1; rw [mul_comm]; exact h1
        · rw [e, Int.cast_neg, Int.cast_natCast] at h1; linear_combination -h1
    _ ≤ ε.natAbs := by rw [Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast hk

/-- Uniform exponents bring `Σ χ_t ε_t` to a given value with chance at most `|ε_t| / n`, for each `ε_t` other than zero. -/
theorem mean_exponents (n : ℕ) [NeZero n] {T : Type} [Fintype T] (ε : T → ℤ) (c : ZMod n) {t₀ : T} (h : ε t₀ ≠ 0) :
    mean (unif (T → ZMod n)) (fun χ => ind (∑ t, χ t * (ε t : ZMod n) = c)) ≤ (ε t₀).natAbs / n := by
  rw [link_mean_shift (fun x : ZMod n => (Pi.single t₀ x : T → ZMod n))]
  refine mean_le _ fun χ _ => ?_
  have := mean_unif_set _ _ (encard_solutions n h (∑ t, χ t * (ε t : ZMod n) - c))
  rw [ZMod.card] at this
  refine le_trans (le_of_eq (congrArg _ (funext fun x => ind_congr ?_))) this
  have e : ∑ t, (χ + Pi.single t₀ x : T → ZMod n) t * (ε t : ZMod n) = ∑ t, χ t * (ε t : ZMod n) + x * ε t₀ := by
    simp [add_mul, sum_add_distrib, Pi.single_apply]
  rw [e, Set.mem_ofPred_eq, ← sub_eq_zero]
  exact Eq.congr_left (by ring)

theorem secondCoin : SecondCoin := by
  intro n b _ T _ ε hε hb
  obtain ⟨t₀, h⟩ := Function.ne_iff.1 hε
  refine (mean_exponents n ε 0 h).trans (ENNReal.div_le_div_right ?_ _)
  have := hb t₀
  rw [Int.abs_eq_natAbs] at this
  exact_mod_cast (by exact_mod_cast this.le : (ε t₀).natAbs ≤ b)

/-! ## Leaves -/

/-- The leaf of a bit is `w^(η β)`. -/
theorem leaf_bit {K : Type} [CommRing K] [CharP K 2] {n : ℕ} (w : K) (η : ZMod n) (β : Bool) :
    leaf w η β.toNat = w ^ (η.val * β.toNat) := by
  cases β
  · simp [leaf]
  · simp [leaf, add_comm (w ^ η.val), ← add_assoc, CharTwo.add_self_eq_zero]

/-- The leaves of bits multiply to `w` raised to the integer `Σ η_i β_i`. -/
theorem prod_leaf {K B : Type} [CommRing K] [CharP K 2] [Fintype B] {n : ℕ} (w : K) (η : B → ZMod n) (β : B → Bool) :
    ∏ i, leaf w (η i) (β i).toNat = w ^ ∑ i, (η i).val * (β i).toNat := by
  simp only [leaf_bit, prod_pow_eq_pow_sum]

theorem leaves : Leaves := by
  intro K B _ _ _ n _ w hw η β y
  have hf : IsOfFinOrder w := orderOf_pos_iff.1 (hw ▸ Nat.pos_of_neZero n)
  rw [prod_leaf, hf.pow_eq_pow_iff_modEq, hw, ← ZMod.natCast_eq_natCast_iff]
  simp

end SeedEngine.Proof
