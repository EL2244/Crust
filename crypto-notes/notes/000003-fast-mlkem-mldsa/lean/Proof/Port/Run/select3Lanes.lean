import Proof.Port.Run.select3
import Proof.Port.KemGives
namespace PQ.Kem.Portable
lanes select3Lanes select3.fn (selectClaim 1088)
theorem select3_does : Does "fastpq_kem_select3_portable" (select T 1088 0) :=
  selects (select_gives (by decide) (by decide +kernel)) select3Lanes.met select3.found select3.own select3.flat (by kernel_rfl) select3.wf
end PQ.Kem.Portable
