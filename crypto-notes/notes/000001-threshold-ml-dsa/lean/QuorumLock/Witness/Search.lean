import QuorumLock.Proof.Opening.Search
/-! # Runs of the search -/
namespace QuorumLock.Opening

/-- The design's `r0 = ⌊f/2⌋ + 1` meets the two premises on `r0`, and gives at most `⌈f/2⌉ + 2` tests. -/
theorem r0_count (f L : ℕ) (h : L + (f / 2 + 1) ≤ f + 3) :
    L ≤ (f + 1) / 2 + 2 ∧ f < 2 * (f / 2 + 1) ∧ f / 2 + 1 ≤ f + 1 := by omega

/-- Four parties. The honest party 2 rejects the wrong row of the corrupt party 3. -/
def r4 (i j : Fin 4) : Prop := (i, j) = (2, 3)
instance : DecidableRel r4 := by unfold r4; infer_instance
instance (W : Finset (Fin 4)) : Decidable (Trimmed r4 3 W) := by unfold Trimmed; infer_instance

/-- **The count of tests is reached.** At `N = 4`, `f = 1`, `T = 3` and `r0 = 1` the premises hold, and a run makes three tests,
the last one on true rows. -/
theorem count_reached : Premises r4 3 1 Finset.univ {3} (fun j => j = 3) 1 ∧ 1 < 2 * 1 ∧
    Run r4 3 1 Finset.univ [{0, 1, 3}, {0, 1, 3}, {0, 1, 2}] := by
  refine ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide⟩, by decide, ?_⟩
  refine .mk {0, 1, 3} Finset.univ [{0, 1, 3}, {0, 1, 2}] (by decide) (by decide) ⟨.refl, by decide⟩ ?_
  exact .step Finset.univ 3 {0, 1, 3} {0, 1, 2} [{0, 1, 3}] [{0, 1, 2}] (by decide) (by decide) (by decide)
    ⟨by rw [show Finset.univ \ conflicts r4 Finset.univ 3 = ({0, 1, 3} : Finset (Fin 4)) by decide], by decide⟩
    (.test _ (by decide) (by decide) (by decide))
    ⟨by rw [show Finset.univ.erase (3 : Fin 4) = ({0, 1, 2} : Finset (Fin 4)) by decide], by decide⟩
    (.stop _ _ (by decide) (.test _ (by decide) (by decide) (by decide)))

/-- Seven parties, of which 5 and 6 are corrupt and send wrong rows. -/
def r7 (i j : Fin 7) : Prop := (i, j) = (0, 5) ∨ (i, j) = (0, 6) ∨ (i, j) = (6, 1)
instance : DecidableRel r7 := by unfold r7; infer_instance
instance (W : Finset (Fin 7)) : Decidable (Trimmed r7 5 W) := by unfold Trimmed; infer_instance

set_option maxRecDepth 100000 in
/-- **Control: the bound `f < 2 r0` is needed.** At `N = 7`, `f = 2`, `T = 5` and `r0 = 1` the other premises hold, and a run
tests no set of true rows. -/
theorem low_bar_fails : Premises r7 5 1 Finset.univ {5, 6} (fun j => j = 5 ∨ j = 6) 2 ∧ ¬ 2 < 2 * 1 ∧
    Run r7 5 1 Finset.univ [{0, 1, 2, 3, 5}, {1, 2, 3, 4, 5}, {2, 3, 4, 5, 6}] ∧
    ∀ J ∈ ([{0, 1, 2, 3, 5}, {1, 2, 3, 4, 5}, {2, 3, 4, 5, 6}] : List (Finset (Fin 7))), ∃ j ∈ J, j = 5 ∨ j = 6 := by
  refine ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide⟩, by decide, ?_, by decide⟩
  refine .mk {0, 1, 2, 3, 5} Finset.univ _ (by decide) (by decide) ⟨.refl, by decide⟩ ?_
  exact .step Finset.univ 1 {0, 2, 3, 4, 5, 1} {2, 3, 4, 5, 6} [{1, 2, 3, 4, 5}] [{2, 3, 4, 5, 6}] (by decide)
    (by decide) (by decide)
    ⟨by rw [show Finset.univ \ conflicts r7 Finset.univ 1 = ({0, 2, 3, 4, 5, 1} : Finset (Fin 7)) by decide], by decide⟩
    (.test _ (by decide) (by decide) (by decide))
    ⟨.single ⟨by decide, 0, by decide, by decide, by decide⟩, by decide⟩
    (.stop _ _ (by decide) (.test _ (by decide) (by decide) (by decide)))

end QuorumLock.Opening
