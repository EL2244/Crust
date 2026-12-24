import RimeCapped.Levers.Proof.Any.Rows.CheckA
import RimeCapped.Levers.Proof.Any.Rows.CheckB
import RimeCapped.Levers.Proof.Any.Rows.CheckC
/-! # The checks at all nine rows -/
namespace RimeCapped.Levers.Any.Rows
theorem costsOk_rows : ∀ r ∈ rows, costsOk r = true := fun r hr => by
  obtain ⟨i, hi, e⟩ := List.getElem_of_mem hr
  have e' : rows[i]? = some r := by rw [List.getElem?_eq_getElem hi, e]
  have all : ∀ i < 9, rows[i]?.all costsOk = true := fun i hi => by
    interval_cases i
    exacts [costsOk_41, costsOk_42, costsOk_43, costsOk_44, costsOk_45, costsOk_46, costsOk_47, costsOk_48, costsOk_49]
  have := all i hi
  rwa [e'] at this
theorem levels_ok : ∀ r ∈ rows, levelsOk r = true := fun r hr => by
  obtain ⟨i, hi, e⟩ := List.getElem_of_mem hr
  have e' : rows[i]? = some r := by rw [List.getElem?_eq_getElem hi, e]
  have all : ∀ i < 9, rows[i]?.all levelsOk = true := fun i hi => by
    interval_cases i
    exacts [levelsOk_41, levelsOk_42, levelsOk_43, levelsOk_44, levelsOk_45, levelsOk_46, levelsOk_47, levelsOk_48, levelsOk_49]
  have := all i hi
  rwa [e'] at this
end RimeCapped.Levers.Any.Rows
