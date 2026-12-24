import Refine.MoulinUnaided.Proof.BoxesBox
import Refine.MoulinUnaided.Proof.Engine.Top
import Refine.MoulinUnaided.Proof.Engine.Fields
/-! # The lattice engine and the crate's programs meet the premises of the claims on sessions -/
namespace Refine.MoulinUnaided.Met
theorem boxed [moulin_unaided.Ext] : Boxed := boxed_of ⟨Engine.runs, Engine.fields_spec, Engine.decodes, Engine.pads, Engine.strings⟩
end Refine.MoulinUnaided.Met
