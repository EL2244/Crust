import Refine.FrazilRobust.Proof.Batch.Programs
import Refine.FrazilRobust.Proof.Batch.Aid
import Refine.FrazilRobust.Proof.Batch.Nonce
import Refine.Frazil.Proof.Batch.Kits
import Refine.SeedEngineFirm.Proof.Even
import Refine.SeedEngineFirm.Proof.Mirror.Named
namespace Refine.FrazilRobust.Proof
open frazil_robust (Ext)
theorem programs_holds [Ext] : Programs := fun W => Parts.programs ⟨Frazil.Batch.part_sim, Frazil.Batch.kits_sim⟩
  (fun G => ⟨_, (SeedEngineFirm.Proof.named_holds W).2.1 G⟩) W
theorem hearing_holds : Hearing := Parts.hearing
theorem describes_holds : Describes := Parts.describes
theorem nonces_holds : Nonces := Parts.nonces SeedEngineFirm.Proof.evenLifts
theorem cuts_holds : Cuts := Parts.cuts
end Refine.FrazilRobust.Proof
