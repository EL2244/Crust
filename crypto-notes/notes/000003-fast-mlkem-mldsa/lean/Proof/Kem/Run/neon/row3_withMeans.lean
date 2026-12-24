import Proof.Kem.Run.neon.row3_withLanes
import Proof.Kem.Join
import Proof.Keccak.ShareCert
namespace PQ.Kem.Run.neon
keccak_share row3_withShare row3_with (share (jobs neon 112 [rowFirst neon 3]).sig 0 16)
theorem row3_with_means : Means Code.kem_neon "fastpq_kem_row3_with_neon" (Top.Meaning.riding (jobs neon 112 [rowFirst neon 3]) 0 16) :=
  row3_with.routine (F := noCalls) (riding_use (by decide +kernel) (List.forall_mem_cons.2 ⟨row3_withLanes.met, List.forall_mem_nil _⟩) (by decide +kernel) (fun _ => row3_withShare.holds) (by decide +kernel) _)
end PQ.Kem.Run.neon
