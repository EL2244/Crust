import Quantum.Count.Stmt
/-! Uses of the table of SampleInBall by the solvers of a reduction. -/
namespace Threshold.Target
open Skel Skel.Q Quant
open E2E (Y Sol)

/-- Registers with one state: algorithms on them are classical. -/
def still : Reg Bytes Y := ⟨Unit, [()], by simp, by simp, (), fun _ => 0, fun _ => [], fun _ b => b, fun _ _ => rfl, fun _ _ => rfl⟩
def ReadsQ (q : Nat) (B : QRed) : Prop := ∀ M t, Uses q (B.solve · M t)
end Threshold.Target
