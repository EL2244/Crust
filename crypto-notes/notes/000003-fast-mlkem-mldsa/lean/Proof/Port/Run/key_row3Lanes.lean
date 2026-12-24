import Proof.Port.Run.key_row3
import Proof.Port.KemGives
namespace PQ.Kem.Portable
lanes key_row3Lanes key_row3.fn ((keyRow T 3).claim T)
theorem key_row3_does : Does "fastpq_kem_key_row3_portable" (jobs T 0 [keyRow T 3]) :=
  does (Job.gives (by decide +kernel)) key_row3Lanes.met key_row3.found key_row3.own key_row3.flat (by kernel_rfl) key_row3.wf
end PQ.Kem.Portable
