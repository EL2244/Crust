import Refine.SeedEngine.Statement.Run
/-! # The turns of the engine keep the plan and the party -/
namespace Refine.NunatakCores.Prep
open Aeneas Aeneas.Std Refine.SeedEngine Refine.SeedEngine.Batch Classical
open Common (Bytes)

/-- Each result of m has the plan, the number and the name of x. -/
def Fixes {α : Type} (x : Party) (f : α → Party) (m : Halts α) : Prop :=
  ∀ a, m = .ok a → (f a).plan = x.plan ∧ (f a).me = x.me ∧ (f a).rid = x.rid
variable {α β : Type} {x : Party}
theorem Fixes.pure {f : α → Party} {a : α} (h : (f a).plan = x.plan ∧ (f a).me = x.me ∧ (f a).rid = x.rid) : Fixes x f (pure a) :=
  fun _ e => by cases e; exact h
theorem Fixes.bind {f : β → Party} {m : Halts α} {g : α → Halts β} (h : ∀ a, m = .ok a → Fixes x f (g a)) : Fixes x f (m >>= g) := by
  intro b e
  cases m with
  | error c => cases e
  | ok a => exact h a rfl b e
theorem Fixes.ite {f : α → Party} {c : Prop} {_ : Decidable c} {m n : Halts α} (h : Fixes x f m) (h' : Fixes x f n) : Fixes x f (if c then m else n) := by
  split <;> assumption
theorem Fixes.map {f : β → Party} {m : Halts α} {g : α → β} (h : Fixes x (fun a => f (g a)) m) : Fixes x f (g <$> m) := by
  intro b e
  cases m with
  | error c => cases e
  | ok a => cases e; exact h a rfl
theorem Fixes.dry {f : α → Party} : Fixes x f (.error .dry) := fun _ e => nomatch e
theorem Fixes.from {f : α → Party} {y : Party} {m : Halts α} (e : y.plan = x.plan ∧ y.me = x.me ∧ y.rid = x.rid) (h : Fixes y f m) : Fixes x f m :=
  fun a g => ⟨(h a g).1.trans e.1, (h a g).2.1.trans e.2.1, (h a g).2.2.trans e.2.2⟩
theorem ends_fixed (a : Move α) : (Party.ends a).2.plan = a.2.plan ∧ (Party.ends a).2.me = a.2.me ∧ (Party.ends a).2.rid = a.2.rid := by
  unfold Party.ends; split <;> exact ⟨rfl, rfl, rfl⟩
theorem ends_of (a : Move α) (h : a.2.plan = x.plan ∧ a.2.me = x.me ∧ a.2.rid = x.rid) :
    (Party.ends a).2.plan = x.plan ∧ (Party.ends a).2.me = x.me ∧ (Party.ends a).2.rid = x.rid := by
  unfold Party.ends; split <;> exact h
theorem take_fixed (aes k reply) : Fixes x (·.2) (x.take aes k reply) := by
  have : Fixes x (·.2) (if x.On k ∧ x.stage = .Joined then x.joined aes k reply else if x.On k ∧ x.stage = .Sent then x.takenTagged reply
      else pure (.error .Order, x)) := by
    refine .ite ?_ (.ite ?_ (.pure ⟨rfl, rfl, rfl⟩))
    · unfold Party.joined
      exact .ite (.pure ⟨rfl, rfl, rfl⟩) (.ite (.pure ⟨rfl, rfl, rfl⟩) (.ite (.bind fun _ _ => .pure ⟨rfl, rfl, rfl⟩) (.pure ⟨rfl, rfl, rfl⟩)))
    · unfold Party.takenTagged
      split
      · exact .pure ⟨rfl, rfl, rfl⟩
      unfold Party.taken
      exact .ite (.pure ⟨rfl, rfl, rfl⟩) (.ite (.pure ⟨rfl, rfl, rfl⟩) (.bind fun _ _ => .bind fun _ _ => .pure ⟨rfl, rfl, rfl⟩))
  exact .map fun a e => ends_of (a.1, { a.2 with stage := .Ready }) (this a e)
theorem linkStep_fixed : Fixes x (·.2) x.linkStep := by
  unfold Party.linkStep
  split
  · exact .pure ⟨rfl, rfl, rfl⟩
  · refine .ite (.bind fun _ _ => .pure ?_) (.ite (.bind fun _ _ => .bind fun _ _ => .pure ⟨rfl, rfl, rfl⟩)
      (.ite (.bind fun _ _ => .pure ⟨rfl, rfl, rfl⟩) (.pure ⟨rfl, rfl, rfl⟩)))
    split <;> exact ⟨rfl, rfl, rfl⟩
theorem weighRows_fixed : Fixes x id x.weighRows := by
  unfold Party.weighRows
  split
  · exact .pure ⟨rfl, rfl, rfl⟩
  · exact .bind fun _ _ => .bind fun _ _ => .pure ⟨rfl, rfl, rfl⟩
theorem prepare_fixed : Fixes x (·.2) x.prepare := by
  unfold Party.prepare
  refine .ite (.pure ⟨rfl, rfl, rfl⟩) (.ite (.pure ⟨rfl, rfl, rfl⟩) ?_)
  have rest (a : Move Unit) (h : a.2.plan = x.plan ∧ a.2.me = x.me ∧ a.2.rid = x.rid) {c d e : Prop} [Decidable c] [Decidable d] [Decidable e]
      {g : Party → Halts (Move Unit)} (hg : ∀ y, Fixes y (·.2) (g y)) : Fixes x (·.2)
        (if c then pure a else if d then pure (.error .Order, a.2) else if e then a.2.weighRows >>= g else pure a.2 >>= g) :=
    .ite (.pure h) (.ite (.pure h) (.ite (.bind fun y e => .from h (.from (y := y) (weighRows_fixed y e) (hg y)))
      (.bind fun y e => by cases e; exact .from h (hg _))))
  exact .ite (.bind fun a e => rest a (linkStep_fixed (x := x.form) a e) fun y => .bind fun _ _ => .pure ⟨rfl, rfl, rfl⟩)
    (.bind fun a e => rest a (by cases e; exact ⟨rfl, rfl, rfl⟩) fun y => .bind fun _ _ => .pure ⟨rfl, rfl, rfl⟩)
theorem round_fixed (k) : Fixes x (·.2) (x.round k) := by
  unfold Party.round
  dsimp only
  repeat' first | exact .pure ⟨rfl, rfl, rfl⟩ | exact .dry | refine .bind fun _ _ => ?_ | refine .ite ?_ ?_
theorem sealedRound_fixed (k) : Fixes x (·.2) (x.sealedRound k) := by
  refine .map fun a e => ?_
  have := round_fixed k a e
  dsimp only [Party.seal]
  split
  · dsimp only; split <;> exact this
  · exact this
theorem verdict_fixed (aes k) : Fixes x (·.2) (x.verdict aes k) := by
  unfold Party.verdict
  refine .bind fun _ _ => .bind fun _ _ => .bind fun _ _ => .pure ?_
  dsimp only
  split <;> exact ⟨rfl, rfl, rfl⟩
theorem send_fixed (aes k) : Fixes x (·.2) (x.send aes k) := by
  have : Fixes x (·.2) (x.message aes k) := by
    unfold Party.message
    have rest (a : Move Unit) (h : a.2.plan = x.plan ∧ a.2.me = x.me ∧ a.2.rid = x.rid) {c : Prop} [Decidable c] {g : Move Bytes → Move Bytes}
        (hg : ∀ b, (g b).2.plan = b.2.plan ∧ (g b).2.me = b.2.me ∧ (g b).2.rid = b.2.rid) : Fixes x (·.2) (match a.1 with
          | .error e => pure (.error e, a.2)
          | .ok _ => if c then a.2.verdict aes k >>= fun b => pure (g b) else a.2.sealedRound k >>= fun b => pure (g b)) := by
      split
      · exact .pure h
      · exact .from h (.ite (.bind fun b e => .from (verdict_fixed aes k b e) (.pure (hg b))) (.bind fun b e => .from (sealedRound_fixed k b e) (.pure (hg b))))
    exact .ite (.pure ⟨rfl, rfl, rfl⟩) (.ite (.bind fun a e => rest a (by cases e; exact ⟨rfl, rfl, rfl⟩) fun _ => ⟨rfl, rfl, rfl⟩)
      (.bind fun a e => rest a (prepare_fixed a e) fun _ => ⟨rfl, rfl, rfl⟩))
  exact .map fun a e => ends_of a (this a e)
theorem finish_fixed (reply) : (x.finish reply).2.plan = x.plan ∧ (x.finish reply).2.me = x.me ∧ (x.finish reply).2.rid = x.rid := ends_fixed _

end Refine.NunatakCores.Prep
