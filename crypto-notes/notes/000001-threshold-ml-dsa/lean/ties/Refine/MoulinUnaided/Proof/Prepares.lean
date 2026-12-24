import Refine.MoulinUnaided.Proof.BatchCode
import Refine.MoulinUnaided.Proof.KeygenCode
import Refine.MoulinUnaided.Proof.ReshareCode
/-! # All claims on preprocessing and stored values -/
noncomputable section
namespace Refine.MoulinUnaided.Wire
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin _root_.MoulinUnaided Rust moulin_unaided moulin_mpc Classical
theorem prepares [Ext] : Prepares := fun w => ⟨names w, stores' w, batches w, keygens w, reshares w⟩
end Refine.MoulinUnaided.Wire
