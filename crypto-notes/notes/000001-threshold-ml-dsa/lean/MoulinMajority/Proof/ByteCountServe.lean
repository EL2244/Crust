import Common.Hops.Proof.Eval
import Common.Hops.Proof.PassOwn
import Common.Tools.Prog
import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Shared.Gauss.Hints.HintRing
import Moulin.Model.Window.Defs
import MoulinMajority.Model.Task
noncomputable section
namespace MoulinMajority.Byte
open Classical Shared.Games Common
open Common (Layer onBelow)
variable {Q Q' Q'' Z₀ α β : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} {V₀ : Z₀ → Type}

def WSpends (w : Q → ℕ) : Prog Q R α → ℕ → (α → ℕ → Prop) → Prop
  | .ret a, n, P => P a n
  | .draw p k, n, P => ∀ b ∈ p.support, WSpends w (k b) n P
  | .ask x k, n, P => w x ≤ n ∧ ∀ r, WSpends w (k r) (n - w x) P

theorem WSpends.imp {w : Q → ℕ} {p : Prog Q R α} {n : ℕ} {P P' : α → ℕ → Prop} (h : WSpends w p n P)
    (i : ∀ a m, P a m → P' a m) : WSpends w p n P' := by
  induction p generalizing n with
  | ret a => exact i _ _ h
  | draw p k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩

theorem wspends_bind {w : Q → ℕ} {p : Prog Q R α} {f : α → Prog Q R β} {n : ℕ} {P : β → ℕ → Prop} :
    WSpends w (p.bind f) n P ↔ WSpends w p n fun a m => WSpends w (f a) m P := by
  induction p generalizing n with
  | ret a => rfl
  | draw p k ih => exact forall₂_congr fun b _ => ih b
  | ask x k ih => exact and_congr_right fun _ => forall_congr' fun r => ih r

theorem calls_right {c : Q'' → Bool} {p : Prog (Q'' ⊕ Z₀) (Two R'' V₀) α} {n : ℕ} {Z₁ : Type} {V₁ : Z₁ → Type}
    (h : Law.Calls (onBelow c) p n) : Law.Calls (onBelow c) (right (Z₀ := Z₁) (V₀ := V₁) p) n := by
  induction p generalizing n with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (h b hb)
  | ask y k ih =>
    rcases y with g | z
    · exact ⟨h.1, fun r => ih r (h.2 r)⟩
    · exact ⟨Nat.zero_le _, fun r => ih r (h.2 r)⟩

theorem spends_serve_inner {I' α' I'' α'' : Type} (L' : Layer I' R' α' I'' R'' α'') (c : Q'' → Bool) (w : Q' → ℕ)
    (hw : ∀ y t, Law.Calls (onBelow c) (L'.host y t) (w y)) :
    ∀ {f : Prog (Q' ⊕ Z₀) (Two R' V₀) β} {n : ℕ} {P : β → Prop} (t : L'.σ),
      WSpends (Sum.elim w fun _ => 0) f n (fun a _ => P a) →
      Law.Spends (onBelow c) (f.serve (L'.inner V₀) t) n fun r _ => P r.1 := by
  intro f
  induction f with
  | ret a => intro n P t h; exact h
  | draw p k ih => intro n P t h; exact fun b hb => ih b t (h b hb)
  | ask y k ih =>
    intro n P t h
    obtain ⟨h1, h2⟩ := h
    rcases y with y | z
    · show Law.Spends _ ((right (L'.host y t)).bind fun r => (k r.1).serve (L'.inner V₀) r.2) n _
      rw [Law.spends_bind]
      exact Law.spends_of_calls (calls_right (hw y t)) h1 fun r m hm =>
        Hop.Pass.spends_up (ih r.1 r.2 (h2 r.1)) hm fun _ _ _ e _ => e
    · refine ⟨Nat.zero_le _, fun v => ?_⟩
      have := ih v t (by simpa using h2 v)
      simpa [Prog.bind] using this
end MoulinMajority.Byte
