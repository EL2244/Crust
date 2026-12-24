import Proof.Kem.Run.neon.middle_withLanes
import Proof.Kem.Join
import Proof.Keccak.ShareCert
namespace PQ.Kem.Run.neon
keccak_share middle_withShare middle_with (share (jobs neon 96 [middle]).sig 16 24)
theorem middle_with_means : Means Code.kem_neon "fastpq_kem_middle_with_neon" (Top.Meaning.riding (jobs neon 96 [middle]) 16 24) :=
  middle_with.routine (F := noCalls) (riding_use (by decide +kernel) (List.forall_mem_cons.2 ⟨middle_withLanes.met, List.forall_mem_nil _⟩) (by decide +kernel) (fun _ => middle_withShare.holds) (by decide +kernel) _)
end PQ.Kem.Run.neon
