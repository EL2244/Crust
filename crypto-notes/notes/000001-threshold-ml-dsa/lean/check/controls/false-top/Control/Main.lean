import Control.Statement
theorem Control.top : Control.Claim := fun h => by
  rcases MeasurableSpace.measurableSet_bot_iff.1 h with h | h
  · exact absurd h (Set.singleton_nonempty _).ne_empty
  · exact absurd (h ▸ Set.mem_univ false : false ∈ ({true} : Set Bool)) (by simp)
