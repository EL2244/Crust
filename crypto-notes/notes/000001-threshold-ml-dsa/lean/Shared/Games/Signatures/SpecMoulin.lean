import Common.MLDSA
import Common.Standard.Decode
open Common
noncomputable section
namespace Shared.GamesMoulin.Strong
open Classical Finset Function
/-- sigDecode (Algorithm 27), on strings of 3,309 bytes alone. -/
def sigDecode (y : Bytes) : Option Sig :=
  (Standard.sigDecode Standards.Fips204.ML_DSA_65 y).map fun σ => ⟨σ.1, σ.2.1, σ.2.2⟩

/-! The decoder in closed form, for proofs. -/
/-- BitUnpack (Algorithm 19) on the 3,200 bytes of z: value i is gamma1 less the i-th field of 20 bits, lowest bits first. -/
def unpackZ (v : Bytes) : Vec 5 Fq :=
  fun i => 524288 - (Nat.ofDigits 256 (v.map Fin.val) / 2 ^ (20 * i.val) % 2 ^ 20 : ℕ)
/-- HintBitUnpack (Algorithm 21) on 61 bytes, with its loops written as conditions. The standard makes both tests, so both
switches are true. -/
def unpackH (order padding : Bool) (y : Bytes) : Option (Vec 6 Bool) :=
  let b (j : ℕ) : ℕ := (y.getD j 0).val
  let last (i : ℕ) := b (55 + i)
  let first (i : ℕ) := if i = 0 then 0 else last (i - 1)
  if (∀ i < 6, first i ≤ last i ∧ last i ≤ 55) ∧
    (order → ∀ i < 6, ∀ j, first i < j → j < last i → b (j - 1) < b j) ∧
    (padding → ∀ j, last 5 ≤ j → j < 55 → b j = 0)
  then some fun c => decide (∃ j, first c.divNat ≤ j ∧ j < last c.divNat ∧ b j = c.modNat) else none
theorem sigDecode_form (y : Bytes) : sigDecode y = if y.length = 3309 then (unpackH true true (y.drop 3248)).map
    fun h => ⟨y.take 48, unpackZ ((y.drop 48).take 3200), h⟩ else none := by
  have e (x : Bytes) : Standard.hints 55 6 x = unpackH true true x := by
    simp only [Standard.hints, Standard.Rows, Standard.first, unpackH, forall_const, and_assoc]; congr!
  rw [sigDecode, Standard.sigDecode_eq _ (c := 20) (by decide +kernel), ← e]
  exact (apply_ite (Option.map _) ..).trans (if_congr .rfl (Option.map_map ..) rfl)
theorem sigDecode_fun : sigDecode = fun y => if y.length = 3309 then (unpackH true true (y.drop 3248)).map
    fun h => ⟨y.take 48, unpackZ ((y.drop 48).take 3200), h⟩ else none := funext sigDecode_form
def msis (B : Mat → P (Vec 5 Fq × Vec 6 Fq)) : ℝ := Pr do
  let A ← sample (unif Mat); let (x, u) ← B A
  pure ((x, u) ≠ 0 ∧ A.app x + u = 0 ∧ size (centred x) ≤ 1048182 ∧ size (centred u) ≤ 1047554)
end Shared.GamesMoulin.Strong
