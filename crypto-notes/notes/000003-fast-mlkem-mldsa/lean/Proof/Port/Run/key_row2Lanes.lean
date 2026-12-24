import Proof.Port.Run.key_row2
import Proof.Port.KemGives
namespace PQ.Kem.Portable
lanes key_row2Lanes key_row2.fn ((keyRow T 2).claim T)
theorem key_row2_does : Does "fastpq_kem_key_row2_portable" (jobs T 0 [keyRow T 2]) :=
  does (Job.gives (by decide +kernel)) key_row2Lanes.met key_row2.found key_row2.own key_row2.flat (by kernel_rfl) key_row2.wf
end PQ.Kem.Portable
