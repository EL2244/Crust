import Proof.Kem.Run.neon.row4_withLanes
import Proof.Kem.Join
import Proof.Keccak.ShareCert
namespace PQ.Kem.Run.neon
keccak_share row4_withShare row4_with (share (jobs neon 128 [rowFirst neon 4]).sig 0 16)
theorem row4_with_means : Means Code.kem_neon "fastpq_kem_row4_with_neon" (Top.Meaning.riding (jobs neon 128 [rowFirst neon 4]) 0 16) :=
  row4_with.routine (F := noCalls) (riding_use (by decide +kernel) (List.forall_mem_cons.2 ⟨row4_withLanes.met, List.forall_mem_nil _⟩) (by decide +kernel) (fun _ => row4_withShare.holds) (by decide +kernel) _)
end PQ.Kem.Run.neon
