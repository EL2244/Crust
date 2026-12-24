import MoulinMajority.Witness.Packed.HelpLocks
import MoulinMajority.Witness.Packed.Join
import MoulinMajority.Witness.Packed.KeyN
import MoulinMajority.Witness.Packed.Met
import MoulinMajority.Witness.Packed.Premises
import MoulinMajority.Witness.Packed.Sound2
noncomputable section
namespace MoulinMajority.Packed.Wit

theorem all : All :=
  all_of premises_hold five Moulin.Proof.Chain.table key_fiveN (batch_lifts soundK loadsK_table (helpLocks _)) (helpShows _)
end MoulinMajority.Packed.Wit
