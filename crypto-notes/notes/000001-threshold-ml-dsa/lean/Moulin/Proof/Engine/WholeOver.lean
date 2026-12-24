import Moulin.Proof.Engine.Top
import Moulin.Proof.Engine.Toss
import Moulin.Proof.Engine.WholeJoin
import MoulinUnaided.Proof.Join.All
import MoulinUnaided.Proof.Placing.A5
import MoulinUnaided.Proof.Placing.Run
namespace MoulinUnaided.Whole.Parts.Layouts
open Moulin.Engine
theorem parts : Parts :=
  ⟨Bridge.gives theoremE, Toss.coined, Toss.passing, Join.lawful, fun _ => Proof.Names.layoutFits, Proof.Placing.placingOk⟩
end MoulinUnaided.Whole.Parts.Layouts
