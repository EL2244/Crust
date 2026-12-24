import Proof.Port.Run.select2
import Proof.Port.KemGives
namespace PQ.Kem.Portable
lanes select2Lanes select2.fn (selectClaim 768)
theorem select2_does : Does "fastpq_kem_select2_portable" (select T 768 0) :=
  selects (select_gives (by decide) (by decide +kernel)) select2Lanes.met select2.found select2.own select2.flat (by kernel_rfl) select2.wf
end PQ.Kem.Portable
