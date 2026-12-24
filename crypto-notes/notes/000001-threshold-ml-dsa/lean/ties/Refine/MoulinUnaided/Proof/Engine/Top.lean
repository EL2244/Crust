import Refine.MoulinUnaided.Proof.Engine.Model
import Refine.MoulinUnaided.Proof.Engine.Fields
import Refine.MoulinUnaided.Proof.Engine.Key
import Refine.MoulinUnaided.Proof.Engine.Products
import Refine.MoulinUnaided.Proof.Engine.Commit
import Refine.MoulinUnaided.Proof.Engine.Respond
import Refine.MoulinUnaided.Proof.Engine.Check
import Refine.MoulinUnaided.Proof.Engine.Crs
/-! # The engine's claims -/
noncomputable section
namespace Refine.MoulinUnaided.Engine
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust moulin_unaided moulin_mpc Finset Common
open _root_.Moulin.Engine Refine.MoulinUnaided.Ring
open Refine.MoulinUnaided.Wire (Calls Stream purpose ascii Landed LandedIs Fits fieldOf formOf EngineStep Holding Ends check)
open _root_.Moulin (Fp)
open moulin_mpc.ring.prime (Modulus)
variable {G : Setup}
variable [X : Ext]
theorem runs : Runs := fun _ H P D hH hP => ⟨Is H P D, upload_step hH hP, key_step_meets hH hP, multiply_step hH hP,
  projected_step hH hP, commit_step hH hP, respond_step hH hP, check_step hH hP⟩
end Refine.MoulinUnaided.Engine
