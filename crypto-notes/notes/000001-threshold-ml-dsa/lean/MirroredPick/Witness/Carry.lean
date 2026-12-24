import MirroredPick.Statement.Carry
import MirroredPick.Statement.Prime
import PooledBatch.Proof.Field
/-! # The carry at the numbers of the engine, and two controls -/
noncomputable section
namespace MirroredPick.Witness
open Finset Polynomial

/-- The modulus of 213 bits of the engine at the prime `P`. -/
def Q₁ : ℕ := (2 ^ 43 - 175) * (2 ^ 34 - 143) * (2 ^ 34 - 207) * (2 ^ 51 - 495) * (2 ^ 51 - 559)

/-- The polynomial `Z^n + 1`. -/
def modulus (n : ℕ) : ℤ[X] := X ^ n + C 1

/-- The ring `ℤ[Z]/(Z^n + 1)`. The engine has `n = 16,384`. -/
abbrev O (n : ℕ) : Type := AdjoinRoot (modulus n)

/-- The coefficients on `1, Z, Z², …`. -/
def coefficients {n : ℕ} (hn : n ≠ 0) : O n ≃+ (Fin (modulus n).natDegree → ℤ) :=
  (AdjoinRoot.powerBasis' (monic_X_pow_add_C 1 hn)).basis.equivFun.toAddEquiv

/-- The slot at a root `r` of `Z^n + 1` modulo `P`. -/
def slotAt {n : ℕ} {r : ZMod P} (h : r ^ n = -1) : O n →+* ZMod P := AdjoinRoot.lift (Int.castRingHom _) r (by
  rw [modulus, eval₂_add, eval₂_X_pow, eval₂_C, h, map_one, neg_add_cancel])

/-- With 17 parties, the premises of `Carry` hold for some product with a nonzero slot, and each carry is 16. -/
def Met {n : ℕ} (coeff : O n ≃+ (Fin (modulus n).natDegree → ℤ)) (slot : O n →+* ZMod P) : Prop :=
  ∃ (ph ph' : O n) (ow pm pf : Fin 17 → O n), slot ph * slot ph' ≠ 0 ∧
    (∀ c, ∑ i, coeff (pf i) c ≡ coeff (ph * ph' - ∑ i, ow i + ∑ i, pm i) c [ZMOD Q₁]) ∧
    (∀ c, 4 * (17 : ℕ) * |coeff (ph * ph' - ∑ i, ow i + ∑ i, pm i) c| ≤ Q₁) ∧
    ∀ c, carry 17 (∑ i, digit 17 Q₁ (offset 17 Q₁ i) (rep Q₁ (offset 17 Q₁ i) (coeff (pf i) c))) = 16

theorem met {n : ℕ} (hn : n ≠ 0) {r : ZMod P} (h : r ^ n = -1) : Met (coefficients hn) (slotAt h) := by
  let z : O n := AdjoinRoot.root _
  generalize coefficients hn = coeff
  have sp (c) : coeff (z * z - ∑ i : Fin 17, (if i = 0 then z * z else 0) + ∑ _i : Fin 17, coeff.symm fun _ => 2 ^ 175) c =
      17 * 2 ^ 175 := by
    rw [sum_ite_eq' univ, if_pos (mem_univ _), sub_self, zero_add, map_sum, Finset.sum_apply]
    simp only [AddEquiv.apply_symm_apply, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  refine ⟨z, z, fun i => if i = 0 then z * z else 0, fun _ => coeff.symm fun _ => 2 ^ 175,
    fun i => coeff.symm fun _ => if i = 0 then 17 * 2 ^ 175 + 16 else Q₁ - 1, ?_, fun c => ?_, fun c => ?_, fun c => ?_⟩
  · have : slotAt h z ≠ 0 := by
      rw [slotAt, AdjoinRoot.lift_root]
      intro e
      rw [e, zero_pow hn] at h
      exact one_ne_zero (neg_eq_zero.1 h.symm)
    exact mul_ne_zero this this
  · rw [sp]; simp only [AddEquiv.apply_symm_apply]; decide +kernel
  · rw [sp]; decide +kernel
  · simp only [AddEquiv.apply_symm_apply]; decide +kernel

theorem root_pow : PooledBatch.generator (2 ^ 15) ^ 16384 = -1 := by
  rw [PooledBatch.generator, ← pow_mul, show (PooledBatch.P - 1) / 2 ^ 15 * 16384 = 524243 * 2 ^ 52 by decide +kernel]
  exact PooledBatch.three_pow_half

/-- In the ring of the engine, on its coefficients and the slot at `3^((P - 1)/2^15)`, the premises of `Carry` hold, with masks
of `2^175`. -/
theorem carry_met : Met (n := 16384) (coefficients (by norm_num)) (slotAt root_pow) := met _ _

/-- Integers of 17 parties: one lies under the range of exact representatives. -/
def held (i : Fin 17) : ℤ := if i = 0 then 16 else if i = 1 then -1 else Q₁ - 1
/-- Their fractions on 64 bits. -/
def fraction (i : Fin 17) : ℚ :=
  if i = 1 then 0 else ⌊(2 ^ 64 * (held i + offset 17 Q₁ i) : ℚ) / Q₁⌋ / 2 ^ 64

/-- The premises of `CarryInFractions` hold at `ε = 2^-60` on fractions of 64 bits, with the carry 15. The room also holds for
128 parties. -/
theorem fractions_met :
    ((17 : ℕ) : ℚ) ^ 2 * (1 / 2 ^ 60) + (17 : ℕ) / Q₁ ≤ 1 / 4 ∧ ((128 : ℕ) : ℚ) ^ 2 * (1 / 2 ^ 60) + (128 : ℕ) / Q₁ ≤ 1 / 4 ∧
    (∀ i, 0 ≤ fraction i ∧ fraction i < 1 ∧ |fraction i - (held i + offset 17 Q₁ i) / Q₁| ≤ 1 / 2 ^ 60) ∧
    ∑ i, held i ≡ 0 [ZMOD Q₁] ∧ carry 17 (∑ i, ⌊(17 : ℕ) * fraction i⌋) = 15 := by
  decide +kernel

/-- Control: with no offset, 17 terms `-1` have the small sum `-17`, and the carry is false. -/
theorem offset_needed : 4 * 17 * |∑ _i : Fin 17, (-1 : ℤ)| ≤ Q₁ ∧
    ∑ _i : Fin 17, rep Q₁ 0 (-1) ≠ ∑ _i : Fin 17, (-1 : ℤ) + carry 17 (∑ _i : Fin 17, digit 17 Q₁ 0 (rep Q₁ 0 (-1))) * Q₁ := by
  decide +kernel

/-- Control: for a sum just past `Q₁/2T`, held by the party of rank 0, the carry is false. -/
theorem size_needed :
    let x (i : Fin 17) : ℤ := if i = 0 then Q₁ / 34 + 2 else 0
    2 * 17 * |∑ i, x i| ≤ Q₁ + 68 ∧ ∑ i, rep Q₁ (offset 17 Q₁ i) (x i) ≠
      ∑ i, x i + carry 17 (∑ i, digit 17 Q₁ (offset 17 Q₁ i) (rep Q₁ (offset 17 Q₁ i) (x i))) * Q₁ := by
  decide +kernel

end MirroredPick.Witness
