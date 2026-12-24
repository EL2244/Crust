import Refine.Yedoma.Proof.Script.ModelSteps
/-! # A round spends at most one part K for each attempt -/
noncomputable section
namespace Refine.Yedoma.Sign
open Aeneas Aeneas.Std Rust yedoma Classical Script Model
variable [X : Engine] {α β : Type}

/-- The step keeps the list of spent parts and the number of attempts. -/
def Alike (x : Grows α) : Prop := ∀ s a s', x s = some (a, s') → s'.spend = s.spend ∧ s'.tries.length = s.tries.length
theorem same_of {s s' : Script} (h1 : s'.core.spend = s.core.spend) (h2 : s'.core.minds.length = s.core.minds.length) :
    s'.spend = s.spend ∧ s'.tries.length = s.tries.length := ⟨h1, by simpa [Script.core] using h2⟩
theorem Model.Keeps.same {x : Grows α} (h : Keeps x) : Alike x := fun s a s' e => same_of (by rw [h s a s' e]) (by rw [h s a s' e])
theorem Alike.bind {x : Grows α} {f : α → Grows β} (hx : Alike x) (hf : ∀ a, Alike (f a)) : Alike (x >>= f) := fun s b s' h => by
  obtain ⟨a, t, h1, h2⟩ := run_bind.1 h
  exact ⟨(hf a t b s' h2).1.trans (hx s a t h1).1, (hf a t b s' h2).2.trans (hx s a t h1).2⟩
theorem Alike.ite {p : Prop} [Decidable p] {x y : Grows α} (hx : Alike x) (hy : Alike y) : Alike (if p then x else y) := by split <;> assumption
theorem Alike.pure (a : α) : Alike (pure a : Grows α) := (Keeps.pure a).same
theorem Alike.foldlM {l : List α} {f : β → α → Grows β} (h : ∀ b a, Alike (f b a)) (b : β) : Alike (l.foldlM f b) := by
  induction l generalizing b with
  | nil => exact .pure _
  | cons a l ih => exact (h b a).bind ih
theorem same_stage (k : Stage) : Alike (modify ({ · with stage := k }) : Grows Unit) := fun _ _ _ h => by cases h; exact ⟨rfl, rfl⟩
theorem same_setTry (a t) : Alike (setTry a t) := fun _ _ _ h => by cases h; exact ⟨rfl, by simp⟩
theorem same_begin : Alike begin := fun s b s' h => by
  rcases begin_core h with ⟨-, rfl, -⟩ | ⟨-, _, _, _, -, -, e⟩
  exacts [⟨rfl, rfl⟩, same_of (by rw [e]) (by rw [e])]
theorem same_after (n) : Alike (after n) := fun s b s' h => by
  rcases after_core h with ⟨-, e⟩ | ⟨-, e⟩ <;> exact same_of (by rw [e]) (by rw [e])
theorem same_checks (n) : Alike (checks n) := fun s b s' h => by
  obtain ⟨_, e⟩ := checks_core h; exact same_of (by rw [e]) (by rw [e])
theorem same_filter (y side) : Alike (filter y side) := fun s b s' h => by
  obtain ⟨-, -, -, m, e, hm, -⟩ := filter_core h; exact same_of (by rw [e]) (by rw [e]; simp [hm, Script.core])
theorem same_tallies (y t) : Alike (tallies y t) := fun s b s' h => by
  obtain ⟨_, -, -, -, rfl⟩ := tallies_core h; exact ⟨rfl, rfl⟩
theorem same_hash (y) : Alike (Script.hash y) := Keeps.get.same.bind fun _ => .foldlM (fun _ _ => (keeps_attempt _).same.bind fun _ =>
  (Keeps.need _).same.bind fun _ => (Keeps.reply _).same.bind fun _ => (Keeps.need _).same.bind fun _ => (same_setTry _ _).bind fun _ => .pure _) _
theorem same_banded (y) : Alike (banded y) := Keeps.get.same.bind fun s => by
  split
  · exact (keeps_attempt _).same.bind fun _ => (Keeps.reply _).same.bind fun _ => (Keeps.need _).same.bind fun _ => .pure _
  · exact .pure _
theorem same_counted (g n) : Alike (counted g n) := .ite ((same_checks n).bind fun _ => (same_after n).bind fun _ => .pure _)
  (Keeps.get.same.bind fun _ => (keeps_attempt _).same.bind fun _ => (same_setTry _ _).bind fun _ => same_begin.bind fun _ =>
    .ite ((same_after 1).bind fun _ => .pure _) (.pure _))
theorem same_marks (y side) : Alike (marks y side) := by
  have last (s : Script) : Alike (do
      if side = 1 ∧ s.p.flat ∧ ¬ s.single then afterwards 1
      modify ({ · with stage := .mark side })
      pure true : Grows Bool) :=
    .ite ((keeps_afterwards 1).same.bind fun _ => (same_stage _).bind fun _ => .pure _) ((same_stage _).bind fun _ => .pure _)
  have mid (s : Script) (b : Bool) : Alike (if ¬ b then pure false else do
      (s.living side).forM fun (a, part) => mark y a part
      if ¬ (← if (side = 1 ∧ s.single) ∧ ¬ s.p.flat then begin else pure true) then pure false else do
      if side = 1 ∧ s.p.flat ∧ ¬ s.single then afterwards 1
      modify ({ · with stage := .mark side })
      pure true : Grows Bool) := .ite (.pure _) ((Keeps.forM fun _ => keeps_mark _ _ _).same.bind fun _ =>
        .ite (same_begin.bind fun _ => .ite (.pure _) (last s)) ((Alike.pure _).bind fun _ => .ite (.pure _) (last s)))
  exact Keeps.get.same.bind fun s => .ite (same_begin.bind (mid s)) ((Alike.pure _).bind (mid s))

/-- From an empty list, the step spends at most one part for each attempt. -/
def Few (x : Grows α) : Prop := ∀ s a s', x s = some (a, s') → s.spend = [] → s'.spend.length ≤ s.tries.length
theorem Alike.few {x : Grows α} (h : Alike x) : Few x := fun s a s' e k => by simp [(h s a s' e).1, k]
theorem Alike.first {x : Grows α} {f : α → Grows β} (hx : Alike x) (hf : ∀ a, Few (f a)) : Few (x >>= f) := fun s b s' h k => by
  obtain ⟨a, t, h1, h2⟩ := run_bind.1 h
  exact (hx s a t h1).2 ▸ hf a t b s' h2 ((hx s a t h1).1.trans k)
theorem Few.ite {p : Prop} [Decidable p] {x y : Grows α} (hx : Few x) (hy : Few y) : Few (if p then x else y) := by split <;> assumption
theorem few_enter (side) (b : β) : Few (do enter side; pure b) := fun s a s' h k => by
  obtain ⟨_, t, h1, ⟨⟩⟩ := run_bind.1 h
  have e : s'.spend = _ := congrArg Core.spend (enter_core h1)
  have : s.core.alive.length ≤ s.tries.length := (List.length_filter_le ..).trans (by simp [Script.core])
  rw [e, k]; dsimp only; by_cases h : side = 1 <;> simp [h, this]
theorem few_step (y t) : Few (step y t) := Keeps.get.same.first fun s => by
  split
  · exact (same_hash y).first fun _ => .ite (few_enter 0 _) (Alike.pure _).few
  · exact (Keeps.get.same.bind fun _ => (Keeps.forM fun _ => keeps_shift _ _).same.bind fun _ => (same_stage _).bind fun _ => .pure _).few
  · exact (same_marks _ _).few
  · exact (same_filter _ _).first fun _ => .ite (Alike.pure _).few (.ite (few_enter 1 _) (Keeps.get.same.bind fun _ =>
      .ite ((Alike.pure _).bind fun _ => .ite (.pure _) ((same_after 1).bind fun _ => .pure _))
        (same_begin.bind fun _ => .ite (.pure _) ((same_after 1).bind fun _ => .pure _))).few)
  · exact ((same_after _).bind fun _ => .pure _).few
  · exact ((same_tallies y t).bind fun _ => Keeps.get.same.bind fun _ => same_counted _ _).few
  · exact ((same_banded y).bind fun _ => same_counted _ _).few
  · exact (Alike.pure _).few
theorem next_few {y t s o s'} (h : next y t s = some (o, s')) : s'.spend.length ≤ s.tries.length := by
  simp only [next, run_bind, run_get, run_modify, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨_, _, ⟨-, rfl⟩, _, _, ⟨rfl, rfl⟩, h⟩ := h
  split at h
  · cases h; simp
  obtain ⟨b, u, h1, h⟩ := run_bind.1 h
  have k := few_step y t _ _ _ h1 rfl
  have : Alike (if ¬ b then pure (.ok .close) else do
      let more ← spends
      modify fun s => { s with spendGate := s.spendGate || more }
      let s' ← get
      if s'.wants = [] ∧ s'.check = s.check then pure (.ok (.send none)) else (·.map (.send ∘ some)) <$> on Build.grow :
        Grows (Except seed_engine.Abort Flow)) :=
    .ite (.pure _) ((Keeps.get.same.bind fun _ => .ite (keeps_due.same.bind fun _ => .pure _) (.pure _)).bind fun _ =>
      Alike.bind (fun _ _ _ h => by cases h; exact ⟨rfl, rfl⟩) fun _ => Keeps.get.same.bind fun _ => .ite (.pure _) (Keeps.map _ (Keeps.on _)).same)
  rw [(this _ _ _ h).1]; exact k

end Refine.Yedoma.Sign
