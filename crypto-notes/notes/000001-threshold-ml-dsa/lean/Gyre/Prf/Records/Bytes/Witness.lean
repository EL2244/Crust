import Gyre.Prf.Records.Bytes.Main
import Gyre.Party.Many.Quantum.Witness
/-! # Witnesses: the premises on bytes hold where the terms for equal keys, failures and the hash are small, and the form is that of the bound with oracles -/
noncomputable section
namespace Gyre.Prf.Records.Witness
open Common Finset Gyre.Party Gyre.Party.Many Gyre.Party.Many.Lifted
open scoped BigOperators

/-- The premises on bytes and the sizes of `Corner` hold together, for either width of masks, with records of up to 25 members and eight honest parties
among 33. Equal identity keys are rare, the KEM does not fail, and the term of the hash is small. The proof takes toy primitives. -/
theorem bytes (w : Bool) : ∃ p κ dec, p.T = 25 ∧ p.f = 12 ∧ p.N = 33 ∧ #p.C = 25 ∧ Many.Lifted.Premises w p κ dec 6 (2 ^ 55) ∧
    Corner p κ (2 ^ 30) (2 ^ 96) (2 ^ 96) (2 ^ 96) (2 ^ 55) (2 ^ 77) (2 ^ 55) ∧ alike p κ ≤ 1 / 2 ^ 240 ∧ (primitives p κ (2 ^ 30)).failure = 0 ∧
    hashed p (2 ^ 96) (2 ^ 96) ≤ 1 / 2 ^ 52 :=
  have c : #(Many.Witness.setup w).C = 25 := by
    rw [show (Many.Witness.setup w).C = Ici (8 : Fin 33) by ext j; simp [Fin.le_def], Fin.card_Ici]; rfl
  let ⟨a, b, r⟩ := Many.Lifted.Witness.met w
  ⟨_, _, _, rfl, rfl, rfl, c, a, b _ (by norm_num) _ (by norm_num), r⟩
/-- The same at the largest caps: records of up to 128 members with bounds up to 63, and 128 honest parties. -/
theorem bytesLarge (w : Bool) : ∃ p κ dec, p.T = 128 ∧ p.f = 63 ∧ p.N = 256 ∧ #p.C = 128 ∧ Many.Lifted.Premises w p κ dec 6 (2 ^ 55) ∧
    Corner p κ (2 ^ 30) (2 ^ 96) (2 ^ 96) (2 ^ 96) (2 ^ 55) (2 ^ 77) (2 ^ 55) ∧ alike p κ ≤ 1 / 2 ^ 240 ∧ (primitives p κ (2 ^ 30)).failure = 0 ∧
    hashed p (2 ^ 96) (2 ^ 96) ≤ 1 / 2 ^ 21 :=
  let ⟨p, t, f, n, c, a, b, r⟩ := Many.Lifted.Witness.metLarge w
  ⟨p, _, _, t, f, n, c, a, b _ (by norm_num) _ (by norm_num), r⟩
example (p κ K H E win w Ends) (𝒜 : Many.Adversary p) (NG N L a b G q d h) : Many.Lifted.Quantumly κ K H E win w Ends 𝒜 NG N L a b G q d h =
    Records.Within p κ K win (𝔼 g, Many.Lifted.linkTerms κ K H E w (Many.Lifted.translatorOn κ K w H E Ends g 𝒜) NG N)
      (𝔼 g, Many.Lifted.keyTerms κ K H E w (Many.Lifted.translatorOn κ K w H E Ends g 𝒜) NG N L) a b G q d h := rfl
end Gyre.Prf.Records.Witness
