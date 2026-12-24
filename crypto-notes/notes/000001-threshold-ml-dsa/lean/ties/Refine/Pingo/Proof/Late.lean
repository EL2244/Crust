import Refine.Pingo.Proof.Late.Radii
import Refine.Pingo.Proof.Late.Build
import Refine.Pingo.Proof.Late.Claim
import Refine.Pingo.Proof.Late.Weighs
import Refine.Pingo.Proof.Draws
import Refine.Pingo.Proof.Steps
/-! # The parts of late binding -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
namespace Late
theorem relates : Relates := fun hw => related (laws hw) hw

end Late
end Refine.Pingo
