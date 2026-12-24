import MoulinMajority.Counted.Proof.Programs.LawMaskBase
import MoulinMajority.Counted.Proof.Programs.Plan
noncomputable section
namespace MoulinMajority.Counted.Programs.Mask
open Classical Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Common
variable {G : Setup} {Q σ α β : Type} {R : Q → Type}

abbrev Tasks (G : Setup) := List (Task G)
def tasks (w : World G) : Tasks G := w.runs.map (·.transcript.task)
def stepM : (x : Move G) → Tasks G → x.Reply → Tasks G → Prop
  | .look, T, y, T' => y.2 = T.length ∧ T' = T
  | .start _ t, T, y, T' => T' = T ++ [t] ∨ T' = T ∧ y = .quiet
  | _, T, _, T' => T' = T
def maskM (T : Tasks G) : (x : Move G) → x.Reply → x.Reply
  | .abort c, .disclosed keys d => .disclosed (fun j => if ∃ t ∈ T[c]?, j ∈ seats t then keys j else 0) d
  | _, y => y
def moves (G : Setup) : Ghost (Move.Reply (G := G)) (Tasks G) := ⟨fun _ _ => True, maskM, stepM⟩
theorem masked_eq (x : Move G) (z : GameState G) (y : x.Reply) : masked x z y = maskM (tasks z.1) x y := by
  cases x <;> try rfl
  rename_i c
  cases y <;> try rfl
  simp only [masked, maskM, tasks, List.getElem?_map]
  congr 1
  funext j
  congr 1
  cases z.1.runs[c]? <;> simp

theorem leaves_mono {p : Prog Q R α} {P P' : α → Prop} (h : Leaves P p) (u : ∀ a, P a → P' a) : Leaves P' p := by
  induction p with
  | ret a => exact u a h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun b => ih b (h b)
theorem run_bind {x : StateT σ (Prog Q R) α} {f : α → StateT σ (Prog Q R) β} {s : σ} {P : β × σ → Prop} {P' : α × σ → Prop}
    (h : Leaves P' (x.run s)) (u : ∀ y, P' y → Leaves P ((f y.1).run y.2)) : Leaves P ((x >>= f).run s) := leaves_bind h u
theorem run_any {x : StateT σ (Prog Q R) α} {f : α → StateT σ (Prog Q R) β} {s : σ} {P : β × σ → Prop}
    (u : ∀ y : α × σ, Leaves P ((f y.1).run y.2)) : Leaves P ((x >>= f).run s) := leaves_bind (leaves_any _) fun y _ => u y
theorem run_pure {a : α} {f : α → StateT σ (Prog Q R) β} {s : σ} {P : β × σ → Prop}
    (h : Leaves P ((f a).run s)) : Leaves P ((pure a >>= f).run s) := h
theorem run_map {x : StateT σ (Prog Q R) α} {f : α → β} {s : σ} {P : β × σ → Prop}
    (h : ∀ y : α × σ, P (f y.1, y.2)) : Leaves P ((f <$> x).run s) := leaves_bind (leaves_any _) fun y _ => h y
variable {μ : Mode G (StateT σ (Prog Q R))}
theorem pass_runs (w : World G) (a : PrepRun G) (κ : PrepResult G) (s : σ) :
    Leaves (fun y => y.1.2.runs = w.runs) ((World.commit w μ a κ).run s) := by
  unfold World.commit
  cases hr : a.transcript.sid with
  | none => rfl
  | some J =>
    dsimp only [Option.elim]
    split
    · exact run_pure (run_map fun _ => rfl)
    · exact run_bind (P' := fun y => y.1.runs = w.runs) (run_map fun _ => rfl) fun y h => run_map fun _ => h
theorem tasks_set {l : List (PrepRun G)} {i : ℕ} {a b : PrepRun G} (h : l[i]? = some a) (e : b.transcript.task = a.transcript.task) :
    (l.set i b).map (·.transcript.task) = l.map (·.transcript.task) := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 h
  rw [List.map_set, e]
  exact (List.set_getElem_self (as := l.map (·.transcript.task)) (by simpa using hi)).symm ▸ by simp
theorem settle_tasks (w : World G) (i : ℕ) {a b : PrepRun G} (h : w.runs[i]? = some a) (e : b.transcript.task = a.transcript.task)
    (p : PreCommit G (PrepResult G)) (s : σ) : Leaves (fun y => tasks y.1.2 = tasks w) ((World.settle w μ i b p).run s) := by
  cases p with
  | send m k => exact tasks_set h e
  | done κ =>
    exact leaves_mono (pass_runs { w with runs := w.runs.set i { b with result := κ } } { b with result := κ } κ s)
      fun y u => (congrArg (List.map _) u).trans (tasks_set h e)
  | fail => exact tasks_set h e
  | ask x k => exact x.elim
theorem answer_steps (ρ : Task G → Plan) (x : Move G) (w : World G) (s : σ) :
    Leaves (fun y => stepM x (tasks w) y.1.1 (tasks y.1.2)) ((MoulinMajority.answer ρ μ x w).run s) := by
  cases x with
  | online x => exact run_map fun _ => rfl
  | look => exact ⟨(List.length_map _).symm, rfl⟩
  | abort i =>
    simp only [MoulinMajority.answer]
    cases hr : w.runs[i]? with
    | none => rfl
    | some a => exact tasks_set hr rfl
  | start j t =>
    simp only [MoulinMajority.answer]
    refine run_any fun y => ?_
    split
    · refine leaves_mono (settle_tasks _ _ (by simp) rfl _ _) fun y u => .inl ?_
      rw [u]; simp [tasks]
    · exact .inr ⟨rfl, rfl⟩
  | reply i r p =>
    simp only [MoulinMajority.answer]
    cases hr : w.runs[i]? with
    | none => rfl
    | some a =>
      dsimp only
      split
      all_goals first | exact rfl | skip
      split
      all_goals first | exact tasks_set hr rfl | skip
      rename_i k _
      have fin (W : World G) (hW : W.runs = w.runs) (b' : PrepRun G) (hb : b'.transcript.task = a.transcript.task) (s' : σ) :
          Leaves (fun y => stepM (.reply i r p) (tasks w) y.1.1 (tasks y.1.2)) ((W.settle μ i b' k).run s') := by
        have := settle_tasks (μ := μ) W i (hW ▸ hr) hb k s'
        rwa [show tasks W = tasks w from congrArg (List.map _) hW] at this
      split
      · split
        · refine run_pure ?_
          split
          · exact run_any fun z => fin _ (by rfl) _ (by rfl) _
          · exact run_pure (fin _ (by rfl) _ (by rfl) _)
        · refine run_bind (P' := fun y => y.1.runs = w.runs) (run_map fun _ => rfl) fun y hy => ?_
          split
          · exact run_any fun z => fin _ hy _ (by rfl) _
          · exact run_pure (fin _ hy _ (by rfl) _)
      · refine run_pure ?_
        split
        · exact run_any fun z => fin _ (by rfl) _ (by rfl) _
        · exact run_pure (fin _ (by rfl) _ (by rfl) _)
theorem sim_steps (x : Move G) (z : GameState G) : Leaves (fun r => stepM x (tasks z.1) r.1 (tasks r.2.1)) ((simulator G).host x z) :=
  leaves_via (P := fun r : x.Reply × GameState G => stepM x (tasks z.1) r.1 (tasks r.2.1))
    (leaves_bind (answer_steps _ x z.1 z.2) fun _ h => by exact h) _
theorem sim_same {B : Adversary G Win} {P} (h : Blind (moves G) (B ()) [] P) : (simM G).run B = (simulator G).run B := by
  funext i
  have e : (simM G).host = fun x z => (fun r => ((moves G).mask (tasks z.1) x r.1, r.2)) <$> (simulator G).host x z := by
    funext x z
    exact congrArg (· <$> (simulator G).host x z) (funext fun r => congrArg (·, r.2) (masked_eq x z r.1))
  have := Blind.same (S := moves G) (h := (simulator G).host) (fun z : GameState G => tasks z.1) sim_steps (s := GameState.init) h
  rw [← e] at this
  exact congrArg (fun p => aside (simulator G).ν (Prog.bind p fun r => (simulator G).last r.1 r.2)) this
end MoulinMajority.Counted.Programs.Mask
