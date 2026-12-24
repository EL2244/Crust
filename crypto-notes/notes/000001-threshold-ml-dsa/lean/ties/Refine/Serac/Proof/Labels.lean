import Refine.Serac.Proof.Labels.Shifted
import Refine.Serac.Proof.Labels.Signing
namespace Refine.Serac.Proof
open Trails
theorem labels_holds : Labels := ⟨fixed_holds, labelled_holds, trails_holds, reads_holds, unshared_holds, shifted_holds⟩
end Refine.Serac.Proof
