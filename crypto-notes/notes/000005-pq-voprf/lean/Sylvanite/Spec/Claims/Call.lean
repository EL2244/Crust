import Sylvanite.Spec.Leak.Sim
/-! The form of the claim of constant time. -/
open Aeneas.Std
namespace Sylvanite.Claim
open Leak

/-- A function of the code, what is public of its arguments and of its result, its trace, the simulator that lean/Meta
derives from it, and the values that it declassifies. The calls of api.rs have `none` there: `Marked` and
`MarkedAll` (Spec/Traced) state what they declassify, in the second part of `Claim.ct`. -/
structure Call where
  {X V W α : Type}
  (run : X → Result α) (view : X → V) (out : α → W) (trace : X → Trace) (sim : X → Sim α)
  (words : Option (X → Tape))

/-- The same function over each choice `ι` of what the caller supplies (stores, generator), if anything. -/
structure Calls where
  {ι : Type 1}
  over : ι → Call

/-- The simulator computes the trace, and a run that returns declassifies `words` where they are given. -/
def Calls.ConstantTime (c : Calls) : Prop := ∀ i,
  SimulatesTo (c.over i).view (c.over i).out (c.over i).run (c.over i).trace (c.over i).sim ∧
  ∀ w ∈ (c.over i).words, ∀ x a, (c.over i).run x = .ok a → pubs ((c.over i).trace x) = w x

end Sylvanite.Claim
