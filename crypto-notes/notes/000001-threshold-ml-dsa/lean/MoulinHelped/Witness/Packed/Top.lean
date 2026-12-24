import MoulinHelped.Witness.Packed.HelpLocks
import MoulinHelped.Witness.Packed.Join
import MoulinHelped.Witness.Packed.KeyN
import MoulinHelped.Witness.Packed.Met
import MoulinHelped.Witness.Packed.Premises
import MoulinHelped.Witness.Packed.Sound2
noncomputable section
namespace MoulinHelped.Packed.Wit

theorem all : All :=
  all_of premises_hold five Moulin.Proof.Chain.table key_fiveN (batch_lifts soundK loadsK_table (helpLocks _)) (helpShows _)
end MoulinHelped.Packed.Wit
