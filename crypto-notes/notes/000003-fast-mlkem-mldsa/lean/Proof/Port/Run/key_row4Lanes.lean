import Proof.Port.Run.key_row4
import Proof.Port.KemGives
namespace PQ.Kem.Portable
lanes key_row4Lanes key_row4.fn ((keyRow T 4).claim T)
theorem key_row4_does : Does "fastpq_kem_key_row4_portable" (jobs T 0 [keyRow T 4]) :=
  does (Job.gives (by decide +kernel)) key_row4Lanes.met key_row4.found key_row4.own key_row4.flat (by kernel_rfl) key_row4.wf
end PQ.Kem.Portable
