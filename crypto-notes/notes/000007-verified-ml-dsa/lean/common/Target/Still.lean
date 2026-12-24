import Quant.Count.Stmt
/-! Uses of the table of SampleInBall by the solvers of a reduction. -/
namespace MlDsa.Target
open Skel Skel.Q Quant
open Problems (Y Sol)

/-- Registers with one state: algorithms on them are classical. -/
def still : Reg Bytes Y := ⟨Unit, [()], by simp, by simp, (), fun _ => 0, fun _ => [], fun _ b => b, fun _ _ => rfl, fun _ _ => rfl⟩
def Reads (q : Nat) (B : Red) : Prop := ∀ M t, Uses q fun sb => (.ofProg (B.solve sb M t) : QP still Bytes Y Sol)
def ReadsQ (q : Nat) (B : QRed) : Prop := ∀ M t, Uses q (B.solve · M t)
end MlDsa.Target
