import Rime.Counted.Proof.Answers.Nums
import Rime.Counted.Proof.Answers.ShaRun
noncomputable section
set_option linter.unusedVariables false
namespace Rime.Counted.Answers
open Rime (Row)

def spans (n : ℕ) (sis : Bool) : List (ℕ × ℕ) := (marks n sis).zip ((marks n sis).tail.map (· - 1) ++ [6657])
def dead (n : ℕ) (up sis : Bool) (Y : ℕ) : Bool := ((prog n up sis .zero).map Line.erase).all (·.dead (parts Y) (gm n up sis Y))
def covered (n : ℕ) (up sis : Bool) : Bool := goodRun n up sis && (adds n up sis).length = (more sis 0).length && (spans n sis).all fun p =>
  good n up sis p.2 && (tier n up sis 0 p.2).le (upto ((marks n sis).zip (adds n up sis)) p.1) && (rhoBits n ≤ p.1 || dead n up sis p.2)
theorem covered_low : [2, 3, 4, 5].all (covered · false false) := by decide +kernel
theorem covered_key : [2, 3, 4, 5].all (covered · true false) := by decide +kernel
theorem covered_sis : [2, 3, 4, 5].all (covered · true true) := by decide +kernel
end Rime.Counted.Answers
