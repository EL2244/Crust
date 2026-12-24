import Proof.Keccak.ShareCert
import Proof.Code.dsa_neon
import Proof.Lanes.Command
import Proof.Lanes.Total
import Proof.Dsa.Claims.Carry
namespace PQ.Dsa.neon
open Spec.Dsa Lanes Isa
routine commit_row65_with Code.dsa_neon "fastpq_dsa_commit_row65_with_neon" (carrying (commitRow (neon).target 160 mldsa65).total).sig
lanes commit_row65_with.c0 commit_row65_with.fn (commitRowClaim (neon) mldsa65)
keccak_share commit_row65_with.falseShare commit_row65_with (carried ((commitRow (neon).target 160 mldsa65).total).sig false)
keccak_share commit_row65_with.trueShare commit_row65_with (carried ((commitRow (neon).target 160 mldsa65).total).sig true)
theorem commit_row65_with.means : Means Code.dsa_neon "fastpq_dsa_commit_row65_with_neon" (carrying (commitRow (neon).target 160 mldsa65).total) :=
  commit_row65_with.routine (F := noCalls) (commitRowWith_done (by decide +kernel) commit_row65_with.c0.met commit_row65_with.falseShare.holds commit_row65_with.trueShare.holds)
end PQ.Dsa.neon
