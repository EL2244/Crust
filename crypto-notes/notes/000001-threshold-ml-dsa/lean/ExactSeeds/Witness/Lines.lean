import ExactSeeds.Proof.LinesNonce
import ExactSeeds.Proof.LinesDigit
import ExactSeeds.Proof.LinesColumns
/-! # Witnesses and controls for folds, nonces and digits -/
noncomputable section
namespace ExactSeeds.Witness
open Classical ExactSeeds.Lines ExactSeeds.Proof
open Common hiding shown
open Finset hiding fold

/-- Both names occur: the lines 5 and `q + 5` have one residue and the folds `5 + 8191` and `5 + 2^23`. So the fold itself would
show the name if it opened, also on 23 digits. -/
theorem bothNamesOccur : 5 % q = (q + 5) % q ∧ (q + 5) / 2 ^ 23 ≤ 126 ∧ fold 23 8191 5 = 5 + 8191 ∧
    fold 23 8191 (q + 5) = 5 + 2 ^ 23 ∧ fold 23 8191 5 % 2 ^ 23 ≠ fold 23 8191 (q + 5) % 2 ^ 23 := by decide
/-- The bound on `Q` is met with equality by a line under its second name, and by a line whose place is kept and near. -/
theorem openTopMet : (∃ T, T / 2 ^ 23 = 126 ∧ fold 23 8191 T = T % q + 2 ^ 23) ∧
    ∃ T : ℕ, T / 2 ^ 23 = 126 ∧ window 8191 T = 7 ∧ kindY (nonceOf 8191 T) = .live :=
  ⟨⟨127 * 2 ^ 23 - 1, by decide⟩, 126 * 2 ^ 23 + 7348350, by decide +kernel⟩
/-- Control: at `Q = 127` the opened top differs from the top of the residue, so it reads the name. -/
theorem openTopFails : ∃ T : ℕ, T / 2 ^ 23 = 127 ∧
    topDigits (bit T) (bit T 20 + carry (below 23 (bit T)) (summandQ (bit T)) 0 20) ≠ (T % q + 8191) / 2 ^ 20 :=
  ⟨127 * 2 ^ 23 + 8380545, by decide +kernel⟩
/-- The premises of one ripple hold for three leaders with `c₀ = 17` and the largest numbers. -/
theorem oneRippleMet : 60 < 2 ^ (23 - 17) ∧
    ∑ _d : Fin (3 + 1), (2 ^ 23 - 1) / 2 ^ 17 = 60 + 2 ^ (23 - 17) * ∑ _j : Fin 3, (1 : Bit).val ∧
    (3 + 1) * 2 ^ 17 + 8191 * (3 + 1) + (8192 + 3) ≤ 2 ^ 20 := by decide
/-- Control: a dropped line shows its name if all its digits open. Two lines with one residue both drop, and the digits
from 5 up, or all ten, differ. -/
theorem droppedDigitShowsName : ∃ T T' : ℕ, T % 1021 = T' % 1021 ∧ T / 2 ^ 10 ≤ 19 ∧ T' / 2 ^ 10 ≤ 19 ∧
    shown 5 (fold 10 3 T % 2 ^ 10) = none ∧ shown 5 (fold 10 3 T' % 2 ^ 10) = none ∧
    fold 10 3 T % 2 ^ 10 / 2 ^ 5 ≠ fold 10 3 T' % 2 ^ 10 / 2 ^ 5 := ⟨30, 30 + 11 * 1021, by decide⟩
/-- Control: at `Q = 20` the top four digits differ from those of the residue. -/
theorem digitFails : ∃ T : ℕ, T / 2 ^ 10 = 20 ∧ fold 10 3 T % 2 ^ 10 / 64 ≠ (T % 1021 + 3) / 64 :=
  ⟨21 * 1024 - 1, by decide⟩
/-- A digit is kept at the largest `Q`. -/
theorem digitMet : ∃ T : ℕ, T / 2 ^ 10 = 19 ∧ shown 5 (fold 10 3 T % 2 ^ 10) = some 5 := ⟨19 * 1024 + 100, by decide⟩
/-- Control: at `Q = 127` a line for five coefficients may take its second name, and the digits are then not the key's. -/
theorem keyDigitsFail : ∃ T : ℕ, T / 2 ^ 23 = 127 ∧ (T : Fq) = ∑ i : Fin 5, 16 ^ i.val * ((coefficient (0, 0) : Fq) + 4) +
    2 ^ 20 - 8191 ∧ (num 4 fun j => foldQ (bit T) j) ≠ 0 := ⟨127 * 2 ^ 23 + 8380545, by decide +kernel⟩
/-- Full adders reach a state with one bit in each column: three ones at weight 1 become the digits of 3. -/
theorem stepsMet : Relation.ReflTransGen Step {(0, 1), (0, 1), (0, 1)} {(0, 1), (1, 1)} :=
  .single (by simpa using (show Step (0 + {(0, 1), (0, 1), (0, 1)}) (0 + {(0, 1), (1, 1)}) from Step.full 0 0 1 1 1))
end ExactSeeds.Witness
