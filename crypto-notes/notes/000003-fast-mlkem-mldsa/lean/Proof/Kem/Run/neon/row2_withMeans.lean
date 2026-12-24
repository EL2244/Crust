import Proof.Kem.Run.neon.row2_withLanes
import Proof.Kem.Join
import Proof.Keccak.ShareCert
namespace PQ.Kem.Run.neon
keccak_share row2_withShare row2_with (share (jobs neon 96 [rowFirst neon 2]).sig 0 16)
theorem row2_with_means : Means Code.kem_neon "fastpq_kem_row2_with_neon" (Top.Meaning.riding (jobs neon 96 [rowFirst neon 2]) 0 16) :=
  row2_with.routine (F := noCalls) (riding_use (by decide +kernel) (List.forall_mem_cons.2 ⟨row2_withLanes.met, List.forall_mem_nil _⟩) (by decide +kernel) (fun _ => row2_withShare.holds) (by decide +kernel) _)
end PQ.Kem.Run.neon
