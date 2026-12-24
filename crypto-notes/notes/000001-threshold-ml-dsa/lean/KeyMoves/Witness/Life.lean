import KeyMoves.Witness.LifeStart

/-! # The life of a key, on one table

* `life_true`: three loads and erasure pass. Shift and pieces sum to the key, and the premises of `NotLost` hold after three erasures.
* `life_ideal`: the same script passes in the ideal world, with the same key at each read. -/
namespace KeyMoves.Witness
open Finset Function Common

/-- Each of three working keys opens to the key. Then the first committee erases, its point can no longer be read, and the second one holds true points.
The premises of `NotLost` hold with three erasures on record. This is one course on one table, and no preparer cheats in it. -/
theorem life_true : ∃ r ∈ life.ends steps₁ table, let G := r.1.1; let st := r.2.1
    r.1.2.1.map List.length = [4, 4, 3] ∧ (∀ x ∈ r.1.2.1, Opens x (5, 7)) ∧ Lie D₁ K₁ r.1.2.2 (5, 7) ∧ (∀ p ∈ [1, 2, 3], (st.place p).gone = true) ∧
    st.past.triggers = .replicate 3 (K₀.setting, K₁) ∧ Faults D₁ st K₀.setting G ∧ OneChain st K₀.setting G ∧ Serving st K₁ {1, 2, 3} 1 := by
  simp only [life, loaded, mended, moved, born, setUp, toRoots, reshare, toEcho, keyRun, inviteAll_count]
  decide +kernel
/-- In the ideal world the places run on a key of zeros, and the functionality answers each read with the key. This does not compare the two views. -/
theorem life_ideal : ∃ r ∈ life.run (idealIn D₁ (picks D₁) steps₁) (·.1.1) table (({}, {}), 0),
    (∀ x ∈ r.1.2.1, Opens x (5, 7)) ∧ Lie D₁ K₁ r.1.2.2 (5, 7) := by
  simp only [life, loaded, mended, moved, born, setUp, toRoots, reshare, toEcho, keyRun, inviteAll_count]
  decide +kernel

end KeyMoves.Witness
