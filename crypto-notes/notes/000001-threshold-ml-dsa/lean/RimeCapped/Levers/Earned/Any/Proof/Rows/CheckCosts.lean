import RimeCapped.Levers.Earned.Any.Proof.Rows.Plan
/-! # The checks of costs and levels at row 5 -/
namespace RimeCapped.Levers.Earned.AnySet.Rows
theorem costsOk_5 : (rows[0]?.all costsOk) = true := by decide +kernel
theorem levelsOk_5 : (rows[0]?.all levelsOk) = true := by decide +kernel
theorem costsOk_rows : ∀ r ∈ rows, costsOk r = true := fun r hr => by
  obtain ⟨i, hi, e⟩ := List.getElem_of_mem hr
  have e' : rows[i]? = some r := by rw [List.getElem?_eq_getElem hi, e]
  have all : ∀ i < 1, rows[i]?.all costsOk = true := fun i hi => by
    interval_cases i
    exact costsOk_5
  have := all i hi
  rwa [e'] at this
theorem levels_ok : ∀ r ∈ rows, levelsOk r = true := fun r hr => by
  obtain ⟨i, hi, e⟩ := List.getElem_of_mem hr
  have e' : rows[i]? = some r := by rw [List.getElem?_eq_getElem hi, e]
  have all : ∀ i < 1, rows[i]?.all levelsOk = true := fun i hi => by
    interval_cases i
    exact levelsOk_5
  have := all i hi
  rwa [e'] at this
end RimeCapped.Levers.Earned.AnySet.Rows
