import RobustTables.Proof.Chain.Shown.Count
import RobustTables.Proof.Chain.Shown.Fold
import RobustTables.Proof.Chain.Shown.Join
import RobustTables.Proof.Run

/-! # The run for `u` on messages, with `e_u` shown early -/
namespace RobustTables
open Common Run Firm Firm.Course

theorem shownStep : ShownStep := fun _ X Y _ _ C U N ε ν P h h' m fine ok least calls => by
  have tal : Tallied Y C U := by apply tallied
  have rd : Reads Y C U := by apply reads
  have good := goodStep_of Y C U tal
  have bare := bared_of Y C U good (by apply named) (by apply Run.sums) tal (spanned Y C U) (masked Y C U)
  refine ⟨?_, fun w => Shown.unshown_calls (calls w)⟩
  rw [add_comm, Run.pr_random, Run.pr_random]
  exact Run.pr_draws _ _ _ _ _ (by unfold price; positivity) fun key w =>
    Shown.step_of (by apply toolsHop) Shown.counts (by apply Shown.foldTrue_of (Shown.parted fine.ok) (noted X C) rd) (inner_of good (brokenFooled Y C U) (rare Y C U) bare)
      (by apply Shown.foldBlank_of (Shown.parted fine.ok) (noted X C) rd (by apply drawnLaw)) ⟨⟨ε, fine⟩, ok, least⟩ N ν key (P w) (fun y W _ => forged key W.desk.book y)
      (Env.random fun _ : Bytes => unif Out) (calls w)

end RobustTables
