import MoulinUnaided.Carries.Proof.Engine.Form
import MoulinUnaided.Carries.Proof.Shared.Bridge
import MoulinUnaided.Carries.Proof.Shared.EndRows
import MoulinUnaided.Carries.Proof.Shared.EndSum
import MoulinUnaided.Proof.Shared.Top
open Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Shared

theorem whole_ofC (h2 : StopsC) (h4 : SplitsC) (h5 : IsolatesC) (h9 : HopsC) (h10 : RedrawsC) : WholeC :=
  End.wholeC End.plantsC h2 End.drawsC h4 h5 (Hiding.covers_ofC Hint.hints) (Hiding.forms_ofC Hint.hints Tail.tails)
    Tail.tails h9 h10 End.endsC
theorem gives_ofC (h2 : StopsC) (h4 : SplitsC) (h5 : IsolatesC) (h9 : HopsC) (h10 : RedrawsC) : RealizesC :=
  Bridge.givesC (whole_ofC h2 h4 h5 h9 h10)
end MoulinUnaided.Engine.Shared
