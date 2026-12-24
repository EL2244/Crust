import Caller.Front
import CallerProg.Decides
import CallerBinary.End
import MoulinProg.SEntry
/-! The tests of the calling program decide as stated, on the program and on both binaries, and join the calling program to the game. -/
namespace Threshold.Caller
open Lang Processor CCode

/-- **An adversary against calling programs that run these tests is an adversary in the game.** -/
theorem fronts : Fronts entry JCode.entry (front entry) := fronts_of decides _
/-- On all strings, a call of a binary ends with the events of the program, which Decides names. -/
def DecidesOn (B : Bool → Binary Test) (code : Test → Proc) : Prop := ∀ i e (x : Args), x.Ok →
  let ins := [x.pub, [], x.inp, x.msg, x.priv, x.coins]; Ended (B i) code e ins (· = marks keccakOracle (code e) ins)
/-- **The binaries decide as stated.** -/
theorem On.decides : DecidesOn (Threshold.Processor.checks entry) entry := fun i e x ok => CCode.On.runs i e _ fun m => by
  obtain ⟨s, o, t, -, h, -⟩ := CCode.decides e keccakOracle x ok
  rw [h] at m; simp at m
end Threshold.Caller
