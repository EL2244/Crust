import Graupel.Proof.NoiseSlotClass
import Graupel.Proof.NoiseSlotRow
noncomputable section
namespace Graupel.Proof.Noise.Slots
open Finset Function Graupel.Proof.Rows

theorem sum_axes (f : Fin 4 → PairRing) (g h : ℕ → PairRing) : ∑ a, ∑ t : Fin 60, f a * (g (t / 10) * h (t % 10)) =
    (∑ a, f a) * ((∑ b : Fin 6, g b) * ∑ c : Fin 10, h c) := by
  simp only [← mul_sum, ← sum_mul]
  rw [sum_mul_sum (f := fun b : Fin 6 => g b), ← Fintype.sum_prod_type']
  refine congrArg _ (Fintype.sum_equiv (finProdFinEquiv (m := 6) (n := 10)) _ _ fun ⟨b, c⟩ => ?_).symm
  have e : (finProdFinEquiv (b, c)).val = c + 10 * b := rfl
  rw [e, show (c.val + 10 * b.val) / 10 = b by omega, show (c.val + 10 * b.val) % 10 = c by omega]
theorem flat_zero (n : Zeta5) (t r) : ∑ a, zeta5Mul (fourthPower tp) n a • basisAt a t r = 0 := by
  obtain ⟨u, -, hu⟩ := (named (r.1, r.2, 0)).2.2.1
  have := wide_five (r.1, r.2, 0) (zeta5Mul (fourthPower tp) n)
  rw [five_times5, five_fourth, map_mul, map_pow, ← Rows.tp, ← slots_apply, hu, mul_pow, four_zero, zero_mul, zero_mul] at this
  simp only [basisAt, ← smul_mul_assoc, ← sum_mul, ← this, zero_mul]
def dualAt (e : ℕ) : PairRing := pairRoot (385 - e % 385) - 1
theorem axes : (∀ q q' : Fin 2, ∑ a : Fin 4, dualAt (77 * 2 ^ (1 + 2 * q.val) * 2 ^ a.val) *
      pairRoot (77 * 2 ^ (1 + 2 * q'.val) * 2 ^ a.val) = if q = q' then 5 else 0) ∧
    (∀ z : Fin 3, ∑ b : Fin 6, dualAt (55 * 3 ^ b.val) * pairRoot (55 * 3 ^ (2 * z.val) * 3 ^ b.val) =
      (if z = 0 then 7 else 0) ∧
      ∑ b : Fin 6, star (dualAt (55 * 3 ^ b.val)) * pairRoot (55 * 3 ^ (2 * z.val) * 3 ^ b.val) = 0) ∧
    ∀ q q' : Fin 10, ∑ c : Fin 10, dualAt (35 * 2 ^ q.val * 2 ^ c.val) * pairRoot (35 * 2 ^ q'.val * 2 ^ c.val) =
      if q = q' then 11 else 0 := by
  unfold dualAt; rw [zeta_eq]; decide +kernel
theorem dual_sum (q : Fin 20) (c : PairRing) (r : Fin 3 × Fin 20) : 2 * ∑ a : Fin 4, ∑ t : Fin 60,
    ((((rootExponents (60 * a + t) (row (0, q))).foldl (fun y e => y * (pairRoot (385 - e) - 1)) c).re.val : ℕ) : ℤ) • basisAt a t r =
    if row (0, q) = row r then 385 * c else 0 := by
  have twice (x : PairRing) : 2 * ((x.re.val : ℤ) : PairRing) = x + star x := by
    rw [Int.cast_natCast, ← map_natCast (algebraMap (ZMod P4) PairRing), ZMod.natCast_zmod_val, two_mul]; ext <;> simp
  obtain ⟨five, seven, eleven⟩ := axes
  have a1 := sum_axes (fun a => dualAt (77 * 2 ^ (1 + 2 * (q.val / 10)) * 2 ^ a.val) * pairRoot (77 * 2 ^ (1 + 2 * (r.2.val / 10)) * 2 ^ a.val))
    (fun b => dualAt (55 * 3 ^ b) * pairRoot (55 * 3 ^ (2 * r.1.val) * 3 ^ b))
    fun c => dualAt (35 * 2 ^ (q.val % 10) * 2 ^ c) * pairRoot (35 * 2 ^ (r.2.val % 10) * 2 ^ c)
  have a2 := sum_axes (fun a => star (dualAt (77 * 2 ^ (1 + 2 * (q.val / 10)) * 2 ^ a.val)) * pairRoot (77 * 2 ^ (1 + 2 * (r.2.val / 10)) * 2 ^ a.val))
    (fun b => star (dualAt (55 * 3 ^ b)) * pairRoot (55 * 3 ^ (2 * r.1.val) * 3 ^ b))
    fun c => star (dualAt (35 * 2 ^ (q.val % 10) * 2 ^ c)) * pairRoot (35 * 2 ^ (r.2.val % 10) * 2 ^ c)
  rw [five ⟨q / 10, by omega⟩ ⟨r.2 / 10, by omega⟩, (seven r.1).1, eleven ⟨q % 10, by omega⟩ ⟨r.2 % 10, by omega⟩] at a1
  rw [(seven r.1).2, zero_mul, mul_zero] at a2
  have last : (if row (0, q) = row r then 385 else 0 : ℕ) = (if (⟨q / 10, by omega⟩ : Fin 2) = ⟨r.2 / 10, by omega⟩ then 5 else 0) *
      ((if r.1 = 0 then 7 else 0) * if (⟨q % 10, by omega⟩ : Fin 10) = ⟨r.2 % 10, by omega⟩ then 11 else 0) := by
    clear a1 a2; revert q r; decide +kernel
  replace last := congrArg (Nat.cast (R := PairRing)) last
  push_cast at last
  rw [← ite_zero_mul, last, ← a1, ← add_zero (_ * c), ← zero_mul (star c), ← a2]
  simp only [mul_sum, sum_mul, ← sum_add_distrib, zsmul_eq_mul, ← mul_assoc, twice, exponents_row, List.foldl, star_mul, basisAt]
  exact sum_congr rfl fun a _ => sum_congr rfl fun t _ => by simp only [dualAt, Fin.val_zero, mul_zero, pow_zero, mul_one]; ring
theorem sources : ∀ (i : Fin 5) j, let x := nonceSource (if i.val < 3 then i.val else 6) j
    x.2.2 < 2 ∧ ∃ q, x.2.1 = row (0, q) := by decide +kernel
theorem factor_at (i j r) : ∑ a, ∑ t : Fin 60, keyRowFactorAt i j t a • basisAt a t r = sbarAt i j r := by
  obtain ⟨part, q, hq⟩ := sources i j
  have halves : ∀ p < 2, 2 * (2 * keyRowCofactor * keyRowFactor * (7 * pairDelta) ^ p)⁻¹ = 385 * (keyRowCofactor * keyRowFactor * 385 * (7 * pairDelta) ^ p)⁻¹ := by
    rw [cofactor_eq, factor_eq, delta_eq]; decide +kernel
  have two : IsUnit (2 : PairRing) := unit_of_low (by decide +kernel)
  have := halves _ part
  unfold keyRowFactorAt sbarAt
  generalize nonceSource _ j = x at part hq this ⊢
  by_cases off : 3 ≤ i.val ∧ x.1 ≠ i.val - 3
  · simp [off]
  simp only [off, if_false, false_or, Pi.sub_apply, sub_smul, sum_sub_distrib]
  rw [sum_comm (f := fun a (t : Fin 60) => zeta5Mul _ _ a • basisAt a t r)]
  simp only [flat_zero, sum_const_zero, sub_zero]
  refine two.mul_left_cancel ?_
  rw [hq, dual_sum]
  generalize (Q * chainPrime 7 * 40 * if 5 ≤ j.val then 6 else 1 : ZMod P4) = N
  generalize (2 * keyRowCofactor * keyRowFactor * (7 * pairDelta) ^ x.2.2)⁻¹ = v, (keyRowCofactor * keyRowFactor * 385 * (7 * pairDelta) ^ x.2.2)⁻¹ = v' at this ⊢
  have k : 385 * (N * v') = 2 * (N * v) := by linear_combination -N * this
  rw [show (385 : PairRing) = ⟨385, 0⟩ from rfl, show (2 : PairRing) = ⟨2, 0⟩ from rfl]
  by_cases e : row (0, q) = row r <;> by_cases p : x.2.2 = 0 <;> ext <;> simp [e, p, k]
theorem sbar_held : Sbar := fun i s r a => by
  have (k : Fin 256) : ∑ a, ∑ t : Fin 60, keyRowSum i s a ⟨256 * t + k, by omega⟩ • basisAt a t r =
      ∑ j, sbarAt i j r * polyConj (keyPolynomial s j) k := by
    have e (t : Fin 60) : Fin.ofNat 256 (256 * t + k) = k := Fin.ext (by rw [Fin.val_ofNat]; omega)
    simp only [keyRowSum, e, fun t : Fin 60 => show (256 * t.val + k.val) / 256 = t by omega, ← factor_at, sum_smul, sum_mul]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]
    simp only [zsmul_eq_mul, Int.cast_mul, mul_right_comm]
  simp only [slots_elt, spell, this, sum_mul, mul_sum, mul_assoc]
  exact sum_comm
end Graupel.Proof.Noise.Slots
