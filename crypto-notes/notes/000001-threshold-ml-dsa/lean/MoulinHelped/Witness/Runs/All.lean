import MoulinHelped.Witness.Runs.AlgebraTop
import MoulinHelped.Witness.Runs.LiarsBase
import MoulinHelped.Witness.Runs.Open
import MoulinHelped.Witness.Runs.Refused
noncomputable section
namespace MoulinHelped.Witness

theorem all : All :=
  ⟨keys', ready', signs', hands', shows', hides, named_of_misfit misfit, paired, misfit, refuses, refused, setups, liars_exist⟩
end MoulinHelped.Witness
