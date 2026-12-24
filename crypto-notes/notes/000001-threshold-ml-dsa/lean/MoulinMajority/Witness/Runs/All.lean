import MoulinMajority.Witness.Runs.AlgebraTop
import MoulinMajority.Witness.Runs.LiarsBase
import MoulinMajority.Witness.Runs.Open
import MoulinMajority.Witness.Runs.Refused
noncomputable section
namespace MoulinMajority.Witness

theorem all : All :=
  ⟨keys', ready', signs', hands', shows', hides, named_of_misfit misfit, paired, misfit, refuses, refused, setups, liars_exist⟩
end MoulinMajority.Witness
