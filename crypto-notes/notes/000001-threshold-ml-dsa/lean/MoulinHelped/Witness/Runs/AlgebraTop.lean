import MoulinHelped.Witness.Runs.Algebra
import MoulinHelped.Witness.Runs.Shows
import MoulinHelped.Witness.Runs.SignsTie2
noncomputable section
namespace MoulinHelped.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)

theorem keys' : Keys := keys_of_runs pins key_values'
theorem shows' : Shows := shows_of pins key_values'

theorem ready' : Ready := ready_fits key_values'

theorem signs' : Signs := signs_tied

theorem hands' : Hands := hands_rest
end MoulinHelped.Witness
