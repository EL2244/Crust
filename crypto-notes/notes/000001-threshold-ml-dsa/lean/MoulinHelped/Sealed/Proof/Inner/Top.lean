import MoulinHelped.Sealed.Proof.Inner.Base
import MoulinHelped.Sealed.Proof.Inner.Eval
noncomputable section
namespace MoulinHelped.Sessions
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Linking.Mch
variable {G : Setup} {α : Type}

theorem spoke_init (a) : ¬ Spoke (.init : GameState G) a := by rintro (⟨_, m, -⟩ | ⟨_, m, -⟩) <;> cases m
theorem driven (hG : G.Ok) (o : Oracles) (p : Moves G α) : ∀ (m : ℕ) (z : GameState G), Law.Calls startsBatch p 0 → Law.Calls isStart p m →
    Good z → NoBatch z → (∀ a, Spoke z a → Shut a.2) → At o (fun r => Good r.2 ∧ (∀ a, Spoke r.2 a → Shut a.2) ∧
      r.2.1.runs.length ≤ z.1.runs.length + m ∧ r.2.2.attemptsSpent = z.2.attemptsSpent ∧ leads r.2.1 ≤ leads z.1) (p.serve core z) := by
  induction p with
  | ret a => exact fun m z _ _ u _ v => at_pure ⟨u, v, Nat.le_add_right .., rfl, le_rfl⟩
  | draw q k ih =>
    intro m z c₁ c₂ u nb v r mr
    obtain ⟨b, hb, mr⟩ := (PMF.mem_support_bind_iff ..).1 mr
    exact ih b m z (c₁ b hb) (c₂ b hb) u nb v r mr
  | ask x k ih =>
    intro m z c₁ c₂ u nb v
    have no : startsBatch x = false := by simpa using c₁.1
    have st : ∀ j S key K, x ≠ .start j (.batch S key K) := fun _ _ _ _ e => by subst e; cases no
    refine at_bind (P := (· ∈ (fixed o (core x z)).support)) (fun _ m => m) fun y d => ?_
    obtain ⟨u', ln, mt, tg⟩ := good_step hG x (.inr nb) u (y := y.1) (z' := y.2) d
    obtain ⟨nb', wv⟩ := nobatch_step hG x u nb (y := y.1) (z' := y.2) d st
    have wv' : y.2 = z ∨ ¬ isWave x := (Classical.em _).imp_left wv
    refine (ih y.1 _ y.2 (by simpa [no] using c₁.2 y.1) (c₂.2 y.1) u' nb' fun τ m => wv'.elim (fun e => v τ (e ▸ m)) fun w =>
      (tg τ m).elim (v τ) fun t => t.resolve_right ?_).mono fun r w => ⟨w.1, w.2.1, by have := c₂.1; have := w.2.2.1; omega,
        w.2.2.2.1.trans (wv'.elim (fun e => by rw [e]) mt), w.2.2.2.2.trans (leads_step hG x u d st)⟩
    rintro ⟨_, _, _, _, _, ⟨rfl, -⟩ | ⟨_, rfl, -⟩, -⟩ <;> exact w rfl
end MoulinHelped.Sessions
