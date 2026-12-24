import Enrol.Witness.Lost

/-!
# Reused pads, and a committee below its threshold, over the field with 7 elements

The parties and committees are those of the two runs in `Witness.Committees`. When old party 1 deals
to both committees on one table of pads, each run alone meets the premises of `LostStep` and hides
the secret, and the two together fix it. With fresh pads for the second deal, as under a fresh order
number, the same two runs hide the secret. A deal to committee 0 from the first sharing hides the
secret too, and fixes it beside a deal from a known sharing on the same pads. A committee with one
member at threshold 2 never rebuilds the key.
-/

namespace Enrol.Witness

open Enrol Polynomial Finset

/-- Old party 0 and candidates 1 and 2 are exposed. -/
def readsBoth : Reads (Fin 3) (Fin 3) := ⟨{0}, {1, 2}, fun _ => ∅⟩

/-- Only old party 0 is exposed. -/
def readsOld : Reads (Fin 3) (Fin 3) := ⟨{0}, ∅, fun _ => ∅⟩

/-- One dealer, two committees, one table of pads: both runs meet the premises of `LostStep` with one
`U` that is 1 at 0, each run hides the secret, and the two views together fix it. -/
theorem stepsDoNotJoin :
    (∃ U : (ZMod 7)[X], U.eval 0 = 1 ∧ U.degree < old3.T ∧
      ∀ i, ∀ j ∈ lostWith (coms i) {1} readsBoth ∅, U.eval (old3.x j) = 0) ∧
    (∀ i, SameLaw (fun s (ω : Coins old3 (Fin 3)) => view old3 (coms i) {1} readsBoth s ω.1 ω.2)) ∧
    Fixes (fun s (ω : Coins old3 (Fin 3)) => twoViews old3 coms (fun _ => 1) {0} {1, 2} s ω.1 ω.2) := by
  refine ⟨⟨vanisher {0} old3.x, vanisher_eval_zero _ _, ?_, ?_⟩, ?_, ?_⟩
  · exact degree_lt_of_natDegree_le (n := 1) (natDegree_vanisher_le _ _)
  · intro i j hj
    have h : ∀ i, lostWith (coms i) {1} readsBoth ∅ = {0} := by decide
    rw [h i] at hj
    exact vanisher_eval_root _ _ hj (old3.x_ne j)
  · intro i
    exact Main.lostHides _ _ _ old3 (coms i) {1} _ (by revert i; decide)
  · exact Main.oneDealerFixes _ _ _ old3 coms 1 {0} {1, 2} 0 (by decide) (by decide) (by decide)
      (by decide) (by decide) vanishers_differ

/-- Committee `i` under the order number `i`: a pad is indexed by a candidate and an order number. -/
def comAt (i : Fin 2) : Committee (ZMod 7) (Fin 3 × Fin 2) where
  members := (coms i).members ×ˢ {i}
  y := fun k => pt3 k.1
  y_inj := by revert i; decide
  y_ne := by revert i; decide
  T' := 2
  B := (coms i).B ×ˢ {i}
  B_sub := by revert i; decide
  B_card := by revert i; decide

/-- Old party 0 is exposed, and so are candidates 1 and 2 under both order numbers. -/
def readsAt : Reads (Fin 3) (Fin 3 × Fin 2) := ⟨{0}, {1, 2} ×ˢ univ, fun _ => ∅⟩

/-- The control: when the second deal has fresh pads, the two runs of one dealer have one law for all
secrets. -/
theorem freshPadsJoin : SameLaw (fun s (ω : Coins old3 (Fin 3 × Fin 2)) (i : Fin 2) =>
    view old3 (comAt i) {1} readsAt s ω.1 ω.2) :=
  Main.forkHides _ _ _ _ old3 comAt (fun _ => {1}) readsAt (by unfold OneCommittee Committee.Same; decide) (by decide)

/-- One dealer, two source sharings, one table of pads: the deal from the first sharing hides the
secret, and beside the deal from any known sharing `g` it fixes the secret. -/
theorem sourcesDoNotJoin (g : (ZMod 7)[X]) :
    SameLaw (fun s (ω : Coins old3 (Fin 3)) => view old3 com0 {1} readsOld s ω.1 ω.2) ∧
    Fixes (fun s (ω : Coins old3 (Fin 3)) =>
      (view old3 com0 {1} readsOld s ω.1 ω.2, runView old3 com0 {1} readsOld g ω.2)) :=
  ⟨Main.lostHides _ _ _ old3 com0 {1} _ (by decide),
    Main.twoSourcesFix _ _ _ old3 com0 1 {0} g 0 (by decide) (by decide) (by decide) (by decide)⟩

/-- A committee with one member at threshold 2. -/
def tiny : Committee (ZMod 7) (Fin 3) where
  members := {0}
  y := pt3
  y_inj := pt3_injective.injOn
  y_ne := by decide
  T' := 2
  B := {0}
  B_sub := by decide
  B_card := rfl

/-- The control for `Rebuilds`: all old parties deal to a committee below its threshold, and all pads
of all candidates with all offsets show nothing of the secret. -/
theorem tinyNeverRebuilds : SameLaw (fun s (ω : Coins old3 (Fin 3)) =>
    view old3 tiny univ ⟨∅, univ, fun _ => ∅⟩ s ω.1 ω.2) :=
  Main.lostHides _ _ _ old3 tiny univ _ (by decide)

end Enrol.Witness
