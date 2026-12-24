import Proof.Port.Run.select4
import Proof.Port.KemGives
namespace PQ.Kem.Portable
lanes select4Lanes select4.fn (selectClaim 1568)
theorem select4_does : Does "fastpq_kem_select4_portable" (select T 1568 0) :=
  selects (select_gives (by decide) (by decide +kernel)) select4Lanes.met select4.found select4.own select4.flat (by kernel_rfl) select4.wf
end PQ.Kem.Portable
