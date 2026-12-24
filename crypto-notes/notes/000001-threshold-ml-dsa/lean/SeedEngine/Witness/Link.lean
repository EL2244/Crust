import SeedEngine.Proof.LinkCoins
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.NormNum.Prime

/-! # The link: premises that can be met, and rules that must not be dropped

The first part meets the premises of the claims on sums, coins and leaves at the sizes of the link. Each control of the second
part drops one premise or one rule, and shows that the claim fails or that a false tie passes. -/
noncomputable section
namespace SeedEngine.Witness
open Finset Function Classical Common Proof
open scoped ENNReal

/-! ## Premises -/

/-- The field with `2²⁵⁶` elements has an element of each order that divides `2²⁵⁶ - 1`. -/
theorem exists_link_order {m : ℕ} (h : m ∣ 2 ^ 256 - 1) : ∃ w : GaloisField 2 256, orderOf w = m := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (GaloisField 2 256)ˣ)
  rw [Nat.card_units, GaloisField.card 2 256 (by norm_num), ← orderOf_units] at hg
  exact ⟨_, orderOf_pow_orderOf_div (by rw [hg]; norm_num) (hg ▸ h)⟩

/-- The field with `2²⁵⁶` elements has an element of order `2²⁵⁶ - 1`, as the claim on leaves asks. -/
theorem linkGenerator : ∃ w : GaloisField 2 256, orderOf w = 2 ^ 256 - 1 := exists_link_order dvd_rfl

instance linkOrder : NeZero (2 ^ 256 - 1 : ℕ) := ⟨by norm_num⟩

instance linkPrime : Fact (Nat.Prime 8380417) := ⟨by norm_num⟩

/-- At the prime `q = 8380417`, one tie with the gap 1 passes nine sums with chance exactly `q⁻⁹`. -/
theorem nineSums : mean (unif (Fin 9 → Unit → ZMod 8380417)) (fun lam => ind (∀ t, ∑ ι, lam t ι * 1 + 0 = 0)) =
    1 / ((8380417 : ℕ) : ℝ≥0∞) ^ 9 :=
  first_coin (fun _ => 1) (fun _ => 0) fun h => one_ne_zero (congrFun h ())

/-- The premises on sizes can be met by `2²⁰` numbers whose true quotient fills 43 bits and has slack zero. -/
theorem largestSum : ∃ (a V : Fin (2 ^ 20) → ℕ) (e N k : ℕ), (∀ l, a l < 8380417) ∧ (∀ l, V l < 2 ^ 23) ∧ e < 8380417 ∧
    N < 8380417 ∧ (∑ l, a l * V l) ≡ e + N [MOD 8380417] ∧ 2 ^ 42 ≤ k ∧ k < 2 ^ 43 ∧
    slack 8380417 (∑ l, a l * V l) e N k = 0 := by
  refine ⟨fun _ => 8380416, fun _ => 2 ^ 23 - 1, 2 ^ 20 * (8380416 * (2 ^ 23 - 1)) % 8380417, 0,
    2 ^ 20 * (8380416 * (2 ^ 23 - 1)) / 8380417 + 1, ?_⟩
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  norm_num [slack, Nat.ModEq]

/-- A divisor `d` of `n = d m` is cancelled by a uniform exponent with chance exactly `1 / m`. -/
theorem mean_divisor (d m : ℕ) [NeZero d] [NeZero m] :
    mean (unif (Unit → ZMod (d * m))) (fun χ => ind (∑ t, χ t * ((d : ℤ) : ZMod (d * m)) = 0)) = 1 / m := by
  let c := ZMod.castHom (Dvd.intro_left d rfl) (ZMod m)
  let φ : (Unit → ZMod (d * m)) →+ ZMod m := c.toAddMonoidHom.comp (Pi.evalAddMonoidHom _ ())
  have hφ : Surjective φ := fun y => (ZMod.ringHom_surjective c y).elim fun x hx => ⟨fun _ => x, hx⟩
  have h := link_mean_onto φ hφ fun w => ind (w = 0)
  rw [mean_ind_eq, unif_apply, ZMod.card, ← one_div] at h
  refine (congrArg _ (funext fun χ => ind_congr ?_)).trans h
  have e : φ χ = ((χ ()).val : ZMod m) := by simp [φ, c]
  have e' : ∑ t, χ t * ((d : ℤ) : ZMod (d * m)) = ((d * (χ ()).val : ℕ) : ZMod (d * m)) := by simp [mul_comm]
  rw [e, e', ZMod.natCast_eq_zero_iff, ZMod.natCast_eq_zero_iff]
  exact Nat.mul_dvd_mul_iff_left (Nat.pos_of_neZero d)

/-- The premises on the second coin hold for the slack `2⁶⁴ - 1` and the size `2⁶⁶`. Modulo `n = 2²⁵⁶ - 1` this slack passes
with chance exactly `(2⁶⁴ - 1) / n`, so the bound is close. -/
theorem divisorSlack : ∃ ε : Unit → ℤ, ε ≠ 0 ∧ (∀ t, |ε t| < (2 ^ 66 : ℕ)) ∧
    mean (unif (Unit → ZMod (2 ^ 256 - 1))) (fun χ => ind (∑ t, χ t * (ε t : ZMod (2 ^ 256 - 1)) = 0)) *
      ((2 ^ 256 - 1 : ℕ) : ℝ≥0∞) = (2 ^ 64 - 1 : ℕ) := by
  refine ⟨fun _ => ((2 ^ 64 - 1 : ℕ) : ℤ), fun h => by simpa using congrFun h (), fun _ => by norm_num, ?_⟩
  have key : ∀ (n d m : ℕ) [NeZero n] [NeZero d] [NeZero m], n = d * m →
      mean (unif (Unit → ZMod n)) (fun χ => ind (∑ t, χ t * ((d : ℤ) : ZMod n) = 0)) * n = d := by
    rintro _ d m _ _ _ rfl
    rw [mean_divisor, Nat.cast_mul, one_div, mul_comm, mul_assoc, ENNReal.mul_inv_cancel (by simp [NeZero.ne m]) (by simp),
      mul_one]
  have : NeZero (2 ^ 64 - 1 : ℕ) := ⟨by norm_num⟩
  exact key _ _ ((2 ^ 64 + 1) * (2 ^ 128 + 1)) (by norm_num)

/-! ## Controls -/

/-- If no gap is asked to differ from zero, the claim on the first coin fails: all weights pass. -/
theorem zeroGap : mean (unif (Fin 9 → Unit → ZMod 8380417)) (fun lam => ind (∀ t, ∑ ι, lam t ι * 0 + 0 = 0)) = 1 := by
  simp

/-- With one weight for two ties, the gaps 1 and `-1` cancel in all sums for each coin. -/
theorem oneWeightGaps : ∃ gap : Bool → ZMod 8380417, (∀ ι, gap ι ≠ 0) ∧
    mean (unif (Fin 9 → ZMod 8380417)) (fun lam => ind (∀ t, ∑ ι, lam t * gap ι + 0 = 0)) = 1 :=
  ⟨fun ι => if ι then 1 else -1, fun ι => by cases ι <;> simp, by simp⟩

/-- With one weight for the ties of two dealers, two false ties pass: for each weight and all residues `ν`, notes and quotients
of 43 bits leave no slack, and the tested residue is zero. -/
theorem oneWeight : ∃ (V : Bool → Unit → ℕ) (a : Bool → Unit → Bool → ZMod 8380417) (B : Bool → ZMod 8380417),
    (∀ p l, V p l < 2 ^ 23) ∧ (∀ p l ι, ι ≠ p → a p l ι = 0) ∧ (∀ ι, ∑ p, ∑ l, a p l ι * V p l ≠ B ι) ∧
    ∀ (lam : ZMod 8380417) (ν : Bool → ZMod 8380417), ∃ (e : Bool → ZMod 8380417) (k : Bool → ℕ),
      (∀ p, k p < 2 ^ 43 ∧ slack 8380417 (∑ l, hat (fun _ => lam) (a p l) * V p l) (e p).val (ν p).val (k p) = 0) ∧
      ∑ p, (ν p + e p) - ∑ ι, lam * B ι = 0 := by
  refine ⟨fun _ _ => 1, fun p _ ι => if ι = p then 1 else 0, fun ι => if ι then 0 else 2, by simp, fun p _ ι h => if_neg h,
    fun ι => by cases ι <;> (simp; try decide), fun lam ν => ?_⟩
  obtain ⟨k, hk, h⟩ := link_complete (fun (_ : Bool) (_ : Unit) => 1) (fun p _ (ι : Bool) => if ι = p then 1 else 0) (fun _ => 1)
    (fun _ => lam) ν (fun p => (ν p).val) (fun ι => by cases ι <;> simp) (by simp) (by simp) (fun _ => ZMod.val_lt _)
    fun _ => ZMod.natCast_zmod_val _
  refine ⟨_, k, hk, ?_⟩
  refine Eq.trans (congrArg _ ?_) h
  simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false]
  ring

/-- Without the cap on the count of numbers, an honest dealer fails: for `2²¹` numbers no quotient of 43 bits clears the slack. -/
theorem noCap : ∃ (a V : Fin (2 ^ 21) → ℕ) (e N : ℕ), (∀ l, a l < 8380417) ∧ (∀ l, V l < 2 ^ 23) ∧ e < 8380417 ∧
    N < 8380417 ∧ (∑ l, a l * V l) ≡ e + N [MOD 8380417] ∧ ∀ k < 2 ^ 43, slack 8380417 (∑ l, a l * V l) e N k ≠ 0 := by
  refine ⟨fun _ => 8380416, fun _ => 2 ^ 23 - 1, 2 ^ 21 * (8380416 * (2 ^ 23 - 1)) % 8380417, 0, ?_⟩
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num [Nat.ModEq], fun k hk => ?_⟩
  unfold slack
  omega

/-- Without a bound on its size, a slack other than zero passes all exponents: take the modulus itself. -/
theorem largeSlack (n : ℕ) [NeZero n] : ∃ ε : Unit → ℤ, ε ≠ 0 ∧
    mean (unif (Unit → ZMod n)) (fun χ => ind (∑ t, χ t * (ε t : ZMod n) = 0)) = 1 :=
  ⟨fun _ => n, fun h => NeZero.ne n (by simpa using congrFun h ()), by simp⟩

/-- If the order of `w` divides `n` and all forms, the leaves multiply to `w^y` for all exponents. -/
theorem leaves_of_dvd {K R B : Type} [Field K] [CharP K 2] [Fintype R] [Fintype B] {n : ℕ} [NeZero n] {w : K}
    (hw : orderOf w ∣ n) (χ : R → ZMod n) (c : R → B → ℤ) (y ε : R → ℤ) (β : B → Bool)
    (h : ∀ t, ε t = ∑ i, c t i * (β i).toNat - y t) (hε : ∀ t, (ε t : ZMod (orderOf w)) = 0) :
    ∏ i, leaf w (leafExponent χ c i) (β i).toNat = w ^ (∑ t, χ t * (y t : ZMod n)).val := by
  have hf : IsOfFinOrder w := orderOf_pos_iff.1 (Nat.pos_of_dvd_of_pos hw (Nat.pos_of_neZero n))
  have := congrArg (ZMod.castHom hw (ZMod (orderOf w))) (sum_forms χ c y ε β h)
  simp only [map_sub, map_sum, map_mul, map_intCast, map_natCast, hε, mul_zero, sum_const_zero] at this
  rw [prod_leaf, hf.pow_eq_pow_iff_modEq, ← ZMod.natCast_eq_natCast_iff, ZMod.natCast_val, ← ZMod.castHom_apply (h := hw)]
  simp only [Nat.cast_sum, Nat.cast_mul, ZMod.natCast_val, ← ZMod.castHom_apply (h := hw), map_sum, map_mul, map_intCast]
  exact (sub_eq_zero.1 this.symm)

/-- A quotient below `m` brings any slack to a multiple of `m`, if `q` and `m` are coprime. -/
theorem exists_fitted {q m : ℕ} [NeZero m] (h : q.Coprime m) (Z e N : ℕ) : ∃ k < m, (slack q Z e N k : ZMod m) = 0 := by
  refine ⟨((Z - e - N : ZMod m) * (q : ZMod m)⁻¹ + 1).val, ZMod.val_lt _, ?_⟩
  have := ZMod.coe_mul_inv_eq_one q h
  simp only [slack, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_one, ZMod.natCast_zmod_val]
  linear_combination (-(Z - e - N : ZMod m)) * this

/-- For an element of order `2³² + 1` the claim on leaves fails: a leaf equals `w⁰`, and its exponent is not zero. -/
theorem smallOrderLeaf : ∃ (w : GaloisField 2 256) (η : ZMod (2 ^ 256 - 1)), orderOf w = 2 ^ 32 + 1 ∧
    leaf w η true.toNat = w ^ (0 : ZMod (2 ^ 256 - 1)).val ∧ η * true.toNat ≠ 0 := by
  obtain ⟨w, hw⟩ := exists_link_order (m := 2 ^ 32 + 1) (by norm_num)
  have hv : ((2 ^ 32 + 1 : ℕ) : ZMod (2 ^ 256 - 1)).val = 2 ^ 32 + 1 := ZMod.val_cast_of_lt (by norm_num)
  refine ⟨w, (2 ^ 32 + 1 : ℕ), hw, ?_, fun h => ?_⟩
  · rw [leaf_bit, hv, ZMod.val_zero, pow_zero, ← hw, pow_mul, pow_orderOf_eq_one, one_pow]
  · rw [Bool.toNat_true, Nat.cast_one, mul_one] at h
    rw [h, ZMod.val_zero] at hv
    norm_num at hv

/-- With an element `w` of order `2³² + 1`, fitted quotients pass. A dealer holds one number of one bit, and its note is false
modulo `q`. Its 43 bits of a quotient leave a slack other than zero, and the leaves multiply to `w^y` for all exponents. -/
theorem smallOrder : ∃ (w : GaloisField 2 256) (β : Option (Fin 43) → Bool), orderOf w = 2 ^ 32 + 1 ∧
    let wV : Unit → Option (Fin 43) → ℕ := fun _ i => i.elim 1 fun _ => 0
    let wk : Option (Fin 43) → ℕ := fun i => i.elim 0 fun j => 2 ^ j.val
    ¬ (∑ l, 1 * number (wV l) β) ≡ 0 + number 0 β [MOD 8380417] ∧
    slack 8380417 (∑ l, 1 * number (wV l) β) 0 (number 0 β) (number wk β) ≠ 0 ∧
    ∀ χ : Unit → ZMod (2 ^ 256 - 1),
      ∏ i, leaf w (leafExponent χ (fun _ => slackWeight 8380417 (fun _ => 1) wV 0 wk) i) (β i).toNat =
        w ^ (∑ t, χ t * (((0 : ℕ) - (8380417 : ℕ) : ℤ) : ZMod (2 ^ 256 - 1))).val := by
  obtain ⟨w, hw⟩ := exists_link_order (m := 2 ^ 32 + 1) (by norm_num)
  obtain ⟨k, hk, h⟩ := exists_fitted (q := 8380417) (m := 2 ^ 32 + 1) (by norm_num) 1 0 0
  obtain ⟨γ, hγ⟩ := exists_number_bits (n := 43) (hk.trans (by norm_num))
  refine ⟨w, fun i => i.elim true γ, hw, ?_⟩
  intro wV wk
  have e1 : ∑ l, 1 * number (wV l) (fun i => i.elim true γ) = 1 := by simp [number, wV]
  have e2 : number (0 : Option (Fin 43) → ℕ) (fun i => i.elim true γ) = 0 := by simp [number]
  have e3 : number wk (fun i => i.elim true γ) = k := by rw [← hγ]; simp [number, wk]
  refine ⟨by rw [e1, e2]; decide, by rw [e1, e2, e3]; unfold slack; omega, fun χ => ?_⟩
  refine leaves_of_dvd (by rw [hw]; norm_num) χ _ _ _ _ (fun _ => slack_bits 8380417 0 (fun _ => 1) wV 0 wk _) fun _ => ?_
  rw [e1, e2, e3, hw]
  exact h

end SeedEngine.Witness
