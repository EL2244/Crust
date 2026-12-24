import Refine.Gyre.Proof.EarlyJoin
import Refine.Gyre.Proof.Use
import Refine.Gyre.Proof.Records
import Refine.Gyre.Proof.Played
/-! # The claims on members and on the game -/
namespace Refine.Gyre
theorem singles [gyre.Ext] (O : _root_.Gyre.Party.Oracles) : Singles O :=
  ⟨join_spec, replay_step, start_spec, test_spec, answer_spec, answered_spec, count_spec, attest_step, rounds_of_lock lock_spec,
    voted_spec, used_stage, use_spec⟩
theorem simulates [gyre.Ext] {O : _root_.Gyre.Party.Oracles} (hW : Words64) (hA : Answers O) : Simulates O (Inv O) :=
  members_of hW hA (singles O)
theorem members [gyre.Ext] (O : _root_.Gyre.Party.Oracles) (hW : Words64) (hA : Answers O) : Members O := ⟨_, simulates hW hA⟩
theorem played : Played := played_of members
end Refine.Gyre
