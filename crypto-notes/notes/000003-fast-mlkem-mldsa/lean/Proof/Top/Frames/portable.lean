import Proof.Top.Frames.Check
import Proof.Link.Text
namespace PQ.Frames
open NistP.Edge
open Top (linked)
c_depths portableDepths [Port.image] (fun _ => 128)
theorem image_fits : fits Port.image (table (fun _ => 128) portableDepths) = true := by decide +kernel
theorem image_below : below Port.image (table (fun _ => 128) portableDepths) "portable" Text.cleared = true := by decide +kernel
theorem portable_frames : Below Port.library (fun _ => 128) "portable" Text.cleared := by
  rw [Port.library_eq]; exact .of _ image_fits image_below
end PQ.Frames
