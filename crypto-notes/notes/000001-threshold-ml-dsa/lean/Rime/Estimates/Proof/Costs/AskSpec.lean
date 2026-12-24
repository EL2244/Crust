import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Rime.Estimates.Model.Functions
import Rime.Model.Protocol
/-! # Suites 7 and 11: definitions for counts of calls to a problem's oracle

The counts themselves are in Rime.Estimates.Repair.Proof.Costs.AskSpec. -/
noncomputable section
namespace Rime.Estimates.Costs
open Classical Finset Function Shared.Games Common
variable {I Q α I' Q' α' : Type} {R : Q → Type} {R' : Q' → Type}
/-- The solver F makes at most n calls that c marks, whatever program it runs. -/
def Within (F : (I → Prog Q R α) → I' → Prog Q' R' α') (c : Q' → Bool) (n : ℕ) : Prop := ∀ A i, Law.Calls c (F A i) n
/-- The purpose at which a use reads F. -/
def purpose : Use → ℕ
  | .id .. => 1 | .nonce _ => 2 | .mask .. => 3 | .sd _ | .rnd _ | .tag .. => 4 | .coins _ => 5 | .piece _ => 7 | .seeds _ => 8 | .dither _ => 9
/-- Two functions that agree at the purpose of a use give it one value. -/
def Purposed : Prop := ∀ (F F' : Prf) K u, (∀ c lab, F K (purpose u) c lab = F' K (purpose u) c lab) → F.use K u = F'.use K u
end Rime.Estimates.Costs
