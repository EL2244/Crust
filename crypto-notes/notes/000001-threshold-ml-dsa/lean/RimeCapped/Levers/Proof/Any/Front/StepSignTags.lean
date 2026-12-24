import RimeCapped.Levers.Proof.Any.Front.Rules
/-! # Any T of N: the test of the tags -/
noncomputable section
namespace RimeCapped.Levers.Any.Middle
open Classical Finset Function Common Levers.Row
open scoped ENNReal
open RimeCapped.Any (nearest Tag Masked)
open Levers.Mid (idx top lowPads highPads Secret secret Hidden hidden)
variable {G : Sharing} {D : Draws G} {α β : Type} {T : Table D} {vw : Dig} {i : Party G} {n : ℕ} {f : Fin n → Step D Unit}

theorem mean_tag_eq (x : Tag) : mean (unif Tag) (fun v => ind (x = v)) = (2 ^ 256)⁻¹ := by
  simp only [eq_comm (a := x)]
  rw [mean_ind_eq, unif_apply, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  norm_num
/-- The step compares a value with a tag that nobody has read. -/
def Guess (T : Table D) (vw : Dig) (i : Party G) (d : Step D Unit) : Prop := ∃ (l : Party G) (x : Tag), T.tag vw l i = none ∧
  d.run = call (sealed (.tag vw l i)) >>= fun v : Tag => pure (if x = v then some () else none)
theorem each_run_succ (f : Fin (n + 1) → Step D Unit) (k : Code D (Option α)) :
    ((each (n + 1) f).run >>= fun o => o.elim (pure none) fun _ => k) = (f 0).run >>= fun o => o.elim (pure none) fun _ =>
      (each n fun j => f j.succ).run >>= fun o => o.elim (pure none) fun _ => k := by
  rw [each_succ, step_bind, bind_assoc]
  refine bind_congr fun o => ?_
  rcases o with _ | v
  · exact pure_bind _ _
  simp only [Option.elim_some]
  rw [step_bind, bind_assoc]
  refine bind_congr fun o => ?_
  cases o <;> exact pure_bind _ _
/-- A loop of tests on known cells. -/
theorem run_tests {o : Fin n → Prop} (h : ∀ l, run (f l).run T = .pure (if o l then some () else none, T)) (k : Code D (Option α)) :
    run ((each n f).run >>= fun o => o.elim (pure none) fun _ => k) T = if ∀ l, o l then run k T else .pure (none, T) := by
  induction n with
  | zero => rw [if_pos fun l => l.elim0]; rfl
  | succ n ih =>
    rw [each_run_succ, run_bind, h, PMF.pure_bind]
    by_cases c : o 0
    · simp only [c, if_true, Option.elim_some]
      exact (ih (o := fun j => o j.succ) fun j => h j.succ).trans (if_congr (by simp [Fin.forall_fin_succ, c]) rfl rfl)
    · rw [if_neg c, if_neg fun p => c (p 0)]; rfl
/-- A loop of tests of which one is a guess. -/
theorem below_guess {post : Option α × Table D → β → Prop} {e : ℝ≥0∞} {q : PMF β} (h : ∀ l, (∃ o, run (f l).run T = .pure (o, T)) ∨ Guess T vw i (f l))
    (hg : ∃ l, Guess T vw i (f l)) (k : Code D (Option α)) (no : Below post e (pure none) T q) :
    Below post ((2 ^ 256)⁻¹ + e) ((each n f).run >>= fun o => o.elim (pure none) fun _ => k) T q := by
  induction n with
  | zero => exact hg.elim fun l => l.elim0
  | succ n ih =>
    rw [each_run_succ]
    by_cases c : Guess T vw i (f 0)
    · obtain ⟨l, x, h1, h2⟩ := c
      rw [h2, bind_assoc]
      refine Below.unread (z := sealed (.tag vw l i)) h1 (fun v : Tag => x = v) (mean_tag_eq x).le (fun v c => ?_) no
      simp only [pure_bind, if_neg c, Option.elim_none]
    obtain ⟨o, ho⟩ := (h 0).resolve_right c
    rcases o with _ | _
    · exact (no.weaken le_add_self).congr (by rw [run_bind, ho, PMF.pure_bind]; rfl) rfl
    · obtain ⟨l, hl⟩ := hg
      refine (ih (fun j => h j.succ) ?_).congr (by rw [run_bind, ho, PMF.pure_bind]; rfl) rfl
      exact Fin.cases (motive := fun l => Guess T vw i (f l) → ∃ j : Fin n, Guess T vw i (f j.succ)) (fun p => (c p).elim) (fun j p => ⟨j, p⟩) l hl

/-- The test of one tag. -/
def tagTest (D : Draws G) (i : Party G) (S : Signers G) (vw : Dig) (tags : Party G → Tag) (l : Party G) : Step D Unit :=
  if l ∈ S.honest.erase i then do test (tags l = (← Code.seal D (.tag vw l i))) else pure ()
variable {S : Signers G} {tags : Party G → Tag}
theorem tagged_run (k : Code D (Option α)) : ((tagged D i S vw tags).run >>= fun o => o.elim (pure none) fun _ => k) =
    (each _ (tagTest D i S vw tags)).run >>= fun o => o.elim (pure none) fun _ => k := by
  show ((((fun _ => ()) <$> each _ (tagTest D i S vw tags) : Step D Unit)).run >>= _) = _
  rw [← bind_pure_comp, step_bind, bind_assoc]
  refine bind_congr fun o => ?_
  cases o <;> exact pure_bind _ _
theorem tagTest_run {l} (hl : l ∈ S.honest.erase i) :
    (tagTest D i S vw tags l).run = call (sealed (.tag vw l i)) >>= fun v : Tag => pure (if tags l = v then some () else none) := by
  rw [tagTest, if_pos hl, lift_bind]
  refine bind_congr fun v => ?_
  unfold test; congr
theorem run_tagTest {l} (h : l ∈ S.honest.erase i → T.tag vw l i ≠ none) : run (tagTest D i S vw tags l).run T =
    .pure (if l ∈ S.honest.erase i → T.tag vw l i = some (tags l) then some () else none, T) := by
  by_cases hl : l ∈ S.honest.erase i
  · obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (h hl)
    rw [tagTest_run hl, run_bind, run_known (z := sealed (.tag vw l i)) hv, PMF.pure_bind, run_pure, hv]
    simp [hl, eq_comm]
  · rw [tagTest, if_neg hl, if_pos fun c => absurd c hl]; rfl
/-- The test of all tags passes if they are in the table, and else by a guess alone. -/
theorem below_tagged {post : Option α × Table D → β → Prop} {q : PMF β} (k : Code D (Option α))
    (yes : (∀ l ∈ S.honest.erase i, T.tag vw l i = some (tags l)) → Below post 0 k T q)
    (no : ¬ (∀ l ∈ S.honest.erase i, T.tag vw l i = some (tags l)) → Below post 0 (pure none) T q) :
    Below post (2 ^ 256)⁻¹ ((tagged D i S vw tags).run >>= fun o => o.elim (pure none) fun _ => k) T q := by
  rw [tagged_run]
  by_cases c : ∀ l ∈ S.honest.erase i, T.tag vw l i ≠ none
  · have := run_tests (fun l => by convert run_tagTest (tags := tags) (c l)) k (o := fun l => l ∈ S.honest.erase i → T.tag vw l i = some (tags l))
    by_cases p : ∀ l ∈ S.honest.erase i, T.tag vw l i = some (tags l)
    · exact ((yes p).weaken zero_le).congr (this.trans (if_pos p)) rfl
    · exact ((no p).weaken zero_le).congr (this.trans (if_neg p)) rfl
  · push Not at c
    obtain ⟨l, hl, e⟩ := c
    have := below_guess (vw := vw) (i := i) (f := tagTest D i S vw tags) (fun x => ?_) ⟨l, l, _, e, tagTest_run hl⟩ k
      (no fun p => by rw [p l hl] at e; cases e)
    · rwa [add_zero] at this
    by_cases p : x ∈ S.honest.erase i → T.tag vw x i ≠ none
    · exact .inl ⟨_, run_tagTest p⟩
    · push Not at p
      exact .inr ⟨x, _, p.2, tagTest_run p.1⟩
end RimeCapped.Levers.Any.Middle
