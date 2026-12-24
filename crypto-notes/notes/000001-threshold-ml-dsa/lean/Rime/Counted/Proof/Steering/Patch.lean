import Rime.Counted.Proof.Chain.Stub
import Rime.Counted.Proof.Steering.StubHash
noncomputable section
set_option synthInstance.maxSize 4000
namespace Rime.Counted.Steering
open Rime
open Common (Bytes Mat Vec Fq Out Prog PK digest call)
open scoped ENNReal

theorem patchCert (x : Caps) : PatchCert x 9140 { a := 2744000000 } :=
  ⟨_, fun E φ _ δ Q R J A => (patch_made.spec x E φ δ Q R J A).mono (fun _ _ h => h.1) (by simp [Price.at]), _root_.Cost.Sized.out⟩
end Rime.Counted.Steering
