import Gyre.Async.Proof.Runs.RunTrue
import Gyre.Async.Proof.Signing.SignsOk
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Base.Ctl
open Gyre.Async.Arith Gyre.Async.JoinRun Classical

def withBit (b : Prop) : Forgery := ⟨if b then [] else [0], [], 0, fun _ => false⟩
theorem withBit_msg {b : Prop} : (withBit b).msg = [] ↔ b := by by_cases h : b <;> simp [withBit, h]

end Gyre.Async.Base.Ctl
