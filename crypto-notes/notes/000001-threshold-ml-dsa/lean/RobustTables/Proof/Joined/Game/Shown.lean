import RobustTables.Proof.Chain.Shown

/-! # The run with its value shown early: the step for each key, test and host of the hash -/
namespace RobustTables.Knitting
open Common SeedEngine MoulinTables MoulinTables.Wire Run Firm Firm.Course

/-- The claim of `RunStep` for the game that shows the value of the run early. -/
def ShownEach : Prop := ∀ (p : Profile) (X : Firm p) (Y : X.Course) [Fintype X.R.Slot] [Fintype X.R.R₁] (C : Finset p.Party) (U : Sets p.Party p.f) (Q : ℕ) (ε : ℝ)
  (ν : Shares → PMF Pair) (key : KeyOnly.Key) (α : Type) (P : Y.Player C α) (test : X.Test α) (E : Firm.Hashing) (h h' m : ℕ), X.Fine C U.1 ε → Y.Ok → 0 < Y.least →
  P.Calls h h' m →
  E.Pr (do let r ← closed ν (shownRan U Q key P); pure ((← test r.1 r.2.1.2.1.toCore r.2.1.2.2) ∨ r.2.2.2.1)) ≤
    E.Pr (do let r ← closed ν (played C U.1 Q key (unshown U P)); test r.1 r.2.2.1.toCore r.2.2.2) + Y.price C h' m ∧ (unshown U P).Calls h h' m

theorem shownEach : ShownEach := fun _ X Y _ _ C U N ε ν key _ P test E _ _ _ fine ok least calls => by
  have tal : Tallied Y C U := by apply tallied
  have rd : Reads Y C U := by apply reads
  have good := goodStep_of Y C U tal
  have bare := bared_of Y C U good (by apply named) (by apply Run.sums) tal (spanned Y C U) (masked Y C U)
  exact ⟨Shown.step_of (by apply toolsHop) Shown.counts (by apply Shown.foldTrue_of (Shown.parted fine.ok) (noted X C) rd) (inner_of good (brokenFooled Y C U) (rare Y C U) bare)
    (by apply Shown.foldBlank_of (Shown.parted fine.ok) (noted X C) rd (by apply drawnLaw)) ⟨⟨ε, fine⟩, ok, least⟩ N ν key P test E calls, Shown.unshown_calls calls⟩

end RobustTables.Knitting
