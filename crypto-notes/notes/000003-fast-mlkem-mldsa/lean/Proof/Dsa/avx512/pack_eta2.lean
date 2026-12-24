import Proof.Code.dsa_avx512
import Proof.Lanes.Command
import Proof.Lanes.Total
import Proof.Dsa.Claims.Small
namespace PQ.Dsa.avx512
open Spec.Dsa Lanes Isa
routine pack_eta2 Code.dsa_avx512 "fastpq_dsa_pack_eta2_avx512" (packEta (x86 16).target 64 2).sig
lanes pack_eta2.c0 pack_eta2.fn (packEtaClaim 2)
theorem pack_eta2.means : Means Code.dsa_avx512 "fastpq_dsa_pack_eta2_avx512" (packEta (x86 16).target 64 2).total :=
  pack_eta2.routine (F := noCalls) (Meaning.total_of (pre_of_plain (by decide +kernel) _) (packEta_done (by decide +kernel) pack_eta2.c0.met))
end PQ.Dsa.avx512
