import Refine.Graupel.Statement.Rate
/-! # The premises of the rate can be met, with a positive chance of signing

In both claims the circuit is written in Lean and is no program: it reads the secrets off the table by choice and holds
plaintexts in the clear. The last call reads the table. -/
noncomputable section
namespace Refine.Graupel
open Common graupel _root_.Graupel Finset Graupel.Luck Graupel.Live

/-- A deployment at 2 of 2 on the standard hash, whose engine is assembled from a circuit that passes each block and is
correct with error 2 ^ (-990). -/
def Deployment.PassesAll (D : Deployment) : Prop := D.T = 2 ∧ D.N = 2 ∧ Hash.StandardHash D.F.hash ∧
  (∃ (C B A : Type) (J : assembled.Circuit C B A), HEq D.I (assembled.Assembled.Insts.GraupelEngineEngine J)) ∧
  (∀ T α, D.E.passes (D.E.eval T α)) ∧ D.E.Correct (2 ^ (-990 : ℝ)) ∧ ReadsRows D.E ∧ Passing D.E (fun _ => True) 1 0
/-- On the crate's PRF, its advantage is the one term left. No claim bounds it, so the bound may be empty. -/
def RateMet : Prop := ∃ D : Deployment, D.PassesAll ∧ D.F.prf = Hash.standardPrf ∧ ∀ msg : Bytes, msg.length ≤ 2 ^ 30 →
  msg.head? ≠ some 255 → D.Runs ⟨{0, 1}, 0⟩ ∅ {0} msg ∧ D.SignsAt ⟨{0, 1}, 0⟩ ∅ {0} msg
    (0.965 * (1 / 1800 - 2 ^ (-990 : ℝ) - 2 ^ (-34 : ℝ)) - advPrf (ignoring D.F) D.T D.N ∅ ⟨{0, 1}, 0⟩ {0} msg 0 -
      (2 ^ (-990 : ℝ) + 2 ^ (-193 : ℝ)))
/-- For each message, on a PRF that is chosen by averaging, the run signs under the dealer's keys and on random oracles
with a mean chance of about 1 / 50,000 or more. -/
def SignsOften : Prop := ∀ msg : Bytes, msg.length ≤ 2 ^ 30 → msg.head? ≠ some 255 → ∃ D : Deployment, D.PassesAll ∧
  D.Runs ⟨{0, 1}, 0⟩ ∅ {0} msg ∧ D.SignsAt ⟨{0, 1}, 0⟩ ∅ {0} msg (1 / 50000 - (2 ^ (-990 : ℝ) + 2 ^ (-193 : ℝ)))
end Refine.Graupel
