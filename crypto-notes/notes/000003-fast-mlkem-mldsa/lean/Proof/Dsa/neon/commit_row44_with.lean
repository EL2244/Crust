import Proof.Keccak.ShareCert
import Proof.Code.dsa_neon
import Proof.Lanes.Command
import Proof.Lanes.Total
import Proof.Dsa.Claims.Carry
namespace PQ.Dsa.neon
open Spec.Dsa Lanes Isa
routine commit_row44_with Code.dsa_neon "fastpq_dsa_commit_row44_with_neon" (carrying (commitRow (neon).target 160 mldsa44).total).sig
lanes commit_row44_with.c0 commit_row44_with.fn (commitRowClaim (neon) mldsa44)
keccak_share commit_row44_with.falseShare commit_row44_with (carried ((commitRow (neon).target 160 mldsa44).total).sig false)
keccak_share commit_row44_with.trueShare commit_row44_with (carried ((commitRow (neon).target 160 mldsa44).total).sig true)
theorem commit_row44_with.means : Means Code.dsa_neon "fastpq_dsa_commit_row44_with_neon" (carrying (commitRow (neon).target 160 mldsa44).total) :=
  commit_row44_with.routine (F := noCalls) (commitRowWith_done (by decide +kernel) commit_row44_with.c0.met commit_row44_with.falseShare.holds commit_row44_with.trueShare.holds)
end PQ.Dsa.neon
