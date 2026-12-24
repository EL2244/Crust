import Proof.Port.KemBacks
import Proof.Port.Run.Kem
import Proof.Port.Run.Keccak
import Proof.Port.Run.Top
namespace PQ
open Kem.Portable
theorem kem_portable : ∃ K, Port.Proved Port.library fun _ : Perm => Kem.api K "portable" :=
  ⟨_, proved (done jobs_done selects_done) (Port.hashing Port.one136 Port.one168) top⟩
end PQ
