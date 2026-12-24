import MoulinMajority.Witness.Controls.GameSame
import MoulinMajority.Witness.Controls.RunShowSplitDith
import MoulinMajority.Witness.PackedCoordinator.Spec
import MoulinMajority.Witness.Runs.MoreJudgeGather
open MoulinMajority.Ablation MoulinMajority.Witness
noncomputable section
namespace MoulinMajority.Packed.CoordinatorWitness
open Classical Finset MoulinMajority Moulin.Proof Common
variable {G : Setup} {g : Oracles}

abbrev StartsBatch (x : Move G) : Bool := x matches .start _ (.batch ..)

theorem step_start {j : Party G} {t : Task G} {z : Play G} {r : Response G} {y : Play G}
    (h : (r, y) ∈ (step Task.plan (at' Task.plan g) (.start j t) z).support) : y = z ∨ ∃ b ∈ y.1.runs, b.transcript.task = t := by
  obtain ⟨w, sb⟩ := z
  simp only [step] at h
  erw [answer_start] at h
  simp only [at', mode', StateT.run, PMF.support_map] at h
  obtain ⟨u, hu, e⟩ := h
  simp only [bind, StateT.bind, pure, StateT.pure, PMF.pure_bind, PMF.support_pure, Set.mem_singleton_iff] at hu
  subst hu
  split_ifs at e
  · right
    cases e
    exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), rfl⟩
  · left
    cases e
    rfl

theorem step_grows {x : Move G} {z : Play G} {r : x.Reply} {y : Play G}
    (h : (r, y) ∈ (step Task.plan (at' Task.plan g) x z).support) : Game.RunsGrow z.1 y.1 := by
  simp only [step, PMF.support_map] at h
  obtain ⟨q, hq, e⟩ := h
  have hq' : q ∈ (Game.answerC Game.own true Task.plan (at' Task.plan g) x z.1 z.2).support := by
    rw [Game.answer_eq]; exact hq
  have := Game.answerC_grows Game.own true Task.plan (at' Task.plan g) x z.1 z.2 q hq'
  cases e
  exact this

theorem path_grows {z z' : Play G} {xs : List (Move G)} (h : Witness.Path Task.plan g z xs z') :
    Game.RunsGrow z.1 z'.1 := by
  induction h with
  | nil z => exact Game.runsGrow_refl _
  | cons x z r y xs z' hx _ ih => exact Game.runsGrow_trans (step_grows hx) ih

theorem path_filter {z z' : Play G} {xs : List (Move G)} (h : Witness.Path Task.plan g z xs z')
    (hz : ∀ b ∈ z'.1.runs, ∀ S key K, b.transcript.task ≠ .batch S key K) :
    Witness.Path Task.plan g z (xs.filter fun x => !StartsBatch x) z' := by
  induction h with
  | nil z => exact .nil z
  | cons x z r y xs z' hx hp ih =>
    have ih := ih hz
    rcases x with ⟨j, _ | ⟨S, key, K⟩ | _⟩ | _ | _ | _ | _
    · exact .cons _ _ r y _ _ hx ih
    · rcases step_start hx with rfl | ⟨b, hb, hbt⟩
      · exact ih
      · obtain ⟨b', hb', -, hbt', -⟩ := path_grows hp b hb
        exact absurd (hbt'.trans hbt) (hz b' hb' S key K)
    all_goals exact .cons _ _ r y _ _ hx ih

theorem calls_listed_moves {o : Move G → Bool} :
    ∀ xs : List (Move G), (∀ x ∈ xs, o x = false) → Law.Calls o (moves xs) 0
  | [], _ => trivial
  | x :: xs, h => by
    show (o x).toNat ≤ 0 ∧ ∀ r, Law.Calls o (moves xs) (0 - (o x).toNat)
    rw [h x (List.mem_cons_self ..)]
    exact ⟨le_rfl, fun _ => calls_listed_moves xs fun y hy => h y (List.mem_cons_of_mem _ hy)⟩

theorem noStarts_listed {xs : List (Move G)} {A : ℕ → CorruptReply G} (h : ∀ x ∈ xs, StartsBatch x = false) :
    NoStarts (More.listed xs A) := by
  intro x s
  simp only [More.listed]
  split
  · exact Law.calls_bind.2 (Law.calls_iff.1 (calls_listed_moves xs h) |>.imp fun _ _ _ => trivial)
  · trivial

theorem filter_starts (xs : List (Move G)) : ∀ x ∈ xs.filter (fun x => !StartsBatch x), StartsBatch x = false :=
  fun x hx => by simpa using (List.mem_filter.1 hx).2
end MoulinMajority.Packed.CoordinatorWitness
