import MoulinMajority.Witness.Bytes.RunKeyLateLong
import MoulinMajority.Witness.Bytes.RunKeyLateSeat
noncomputable section
namespace MoulinMajority.OnBytes.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority MoulinMajority.Approvals
open MoulinMajority.ByteMove.Run (Sit kit)
open MoulinMajority.ByteMove.Run.OnBytes (Script Round Sound yOf lap)

theorem kl_long_of_sound {tab : ByteMove.Wit.Tab kit} {o : Oracles} {h : Bytes → Dig}
    {Lo : ByteMove.Run.Low ByteMove.Run.Below o h} (u : Sound tab Lo) : KlLong Lo :=
  fun _ _ _ _ _ _ _ _ _ hl ht hn htr hs h3 hp op => lt_of_lt_of_le (by norm_num) (kl_long u hl ht hn htr hs h3 hp op)

end MoulinMajority.OnBytes.Witness
