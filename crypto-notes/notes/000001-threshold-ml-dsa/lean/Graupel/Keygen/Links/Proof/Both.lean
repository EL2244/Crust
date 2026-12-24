import Graupel.Keygen.Links.Proof.Parts
/-! # Two hosts side by side

One of two hosts may run inside the program. So a bound on the gap between two hosts holds beside any other host. -/
noncomputable section
namespace Graupel.Keygen.Links
open Classical Function Common
open Common.Channels (win win_ret win_draw win_ask)
open scoped ENNReal
variable {Q Q' σ σ' τ α V : Type} {R : Q → Type} {R' : Q' → Type}

/-- Draws outside the supports can be cut off. -/
theorem prune {o : Q → Bool} {p : Prog Q R α} {n : ℕ} (hp : Law.Calls o p n) : ∃ p' : Prog Q R α, p'.Calls o n ∧ p.Same p' := by
  induction p generalizing n with
  | ret a => exact ⟨.ret a, trivial, .refl _⟩
  | draw l k ih =>
    choose f hf using fun b (hb : b ∈ l.support) => ih b (hp b hb)
    obtain ⟨b₀, h₀⟩ := l.support_nonempty
    refine ⟨.draw l fun b => if hb : b ∈ l.support then f b hb else f b₀ h₀, fun b => ?_,
      .sample_right l (f' := fun b => if hb : b ∈ l.support then f b hb else f b₀ h₀) fun b hb => ?_⟩
    · dsimp only; split; exacts [(hf ..).1, (hf ..).1]
    · rw [dif_pos hb]; exact (hf b hb).2
  | ask x k ih =>
    choose f hf using fun r => ih r (hp.2 r)
    exact ⟨.ask x f, ⟨hp.1, fun r => (hf r).1⟩, .call_right x fun r => (hf r).2⟩

/-- The program with the left host inside. -/
def inLeft (h : Hosting R σ) : Prog (Q ⊕ Q') (Two R R') α → σ → Prog Q' R' α
  | .ret a, _ => .ret a
  | .draw p k, s => .draw p fun b => inLeft h (k b) s
  | .ask (.inl x) k, s => .draw (h x s) fun r => inLeft h (k r.1) r.2
  | .ask (.inr x) k, s => .ask x fun r => inLeft h (k r) s
/-- The program with the right host inside. -/
def inRight (h : Hosting R' σ') : Prog (Q ⊕ Q') (Two R R') α → σ' → Prog Q R α
  | .ret a, _ => .ret a
  | .draw p k, s => .draw p fun b => inRight h (k b) s
  | .ask (.inl x) k, s => .ask x fun r => inRight h (k r) s
  | .ask (.inr x) k, s => .draw (h x s) fun r => inRight h (k r.1) r.2
section
variable (h : Hosting R σ) (h' : Hosting R' σ')
theorem win_inLeft (A : Prog (Q ⊕ Q') (Two R R') Prop) (s : σ) (s' : σ') :
    win (both h h') A (s, s') = win h' (inLeft h A s) s' := by
  induction A generalizing s s' with
  | ret a => rw [inLeft, win_ret, win_ret]
  | draw p k ih => simp only [inLeft, win_draw, ih]
  | ask x k ih => cases x <;> simp only [inLeft, win_draw, win_ask, both, mean_map, ih]
theorem win_inRight (A : Prog (Q ⊕ Q') (Two R R') Prop) (s : σ) (s' : σ') :
    win (both h h') A (s, s') = win h (inRight h' A s') s := by
  induction A generalizing s s' with
  | ret a => rw [inRight, win_ret, win_ret]
  | draw p k ih => simp only [inRight, win_draw, ih]
  | ask x k ih => cases x <;> simp only [inRight, win_draw, win_ask, both, mean_map, ih]
theorem calls_inLeft {o : Q ⊕ Q' → Bool} {A : Prog (Q ⊕ Q') (Two R R') α} {n : ℕ} (hA : A.Calls o n) (s : σ) :
    (inLeft h A s).Calls (fun x => o (.inr x)) n := by
  induction A generalizing s n with
  | ret a => trivial
  | draw p k ih => exact fun b => ih b (hA b) s
  | ask x k ih =>
    cases x
    exacts [fun r => (ih r.1 (hA.2 _) _).mono (Nat.sub_le ..), ⟨hA.1, fun r => ih r (hA.2 r) s⟩]
theorem calls_inRight {o : Q ⊕ Q' → Bool} {A : Prog (Q ⊕ Q') (Two R R') α} {n : ℕ} (hA : A.Calls o n) (s : σ') :
    (inRight h' A s).Calls (fun x => o (.inl x)) n := by
  induction A generalizing s n with
  | ret a => trivial
  | draw p k ih => exact fun b => ih b (hA b) s
  | ask x k ih =>
    cases x
    exacts [⟨hA.1, fun r => ih r (hA.2 r) s⟩, fun r => (ih r.1 (hA.2 _) _).mono (Nat.sub_le ..)]
end

/-- A program with n marked calls gains ε at most from the first host. -/
def Gap (o : Q → Bool) (n : ℕ) (ε : ℝ≥0∞) (h₁ : Hosting R σ) (s₁ : σ) (h₂ : Hosting R τ) (s₂ : τ) : Prop :=
  ∀ A : Prog Q R Prop, A.Calls o n → win h₁ A s₁ ≤ win h₂ A s₂ + ε
section
variable {n : ℕ} {ε : ℝ≥0∞} {h₁ : Hosting R σ} {s₁ : σ} {h₂ : Hosting R τ} {s₂ : τ} (g : Hosting R' σ') (u : σ')
theorem Gap.left {o : Q ⊕ Q' → Bool} (e : Gap (fun x => o (.inl x)) n ε h₁ s₁ h₂ s₂) :
    Gap o n ε (both h₁ g) (s₁, u) (both h₂ g) (s₂, u) := fun A hA => by
  rw [win_inRight, win_inRight]; exact e _ (calls_inRight g hA u)
theorem Gap.right {o : Q' ⊕ Q → Bool} (e : Gap (fun x => o (.inr x)) n ε h₁ s₁ h₂ s₂) :
    Gap o n ε (both g h₁) (u, s₁) (both g h₂) (u, s₂) := fun A hA => by
  rw [win_inLeft, win_inLeft]; exact e _ (calls_inLeft g hA u)
end
/-- The first host is a mixture of the hosts h₂ v. -/
def Mix (h₁ : Hosting R σ) (s₁ : σ) (μ : PMF V) (h₂ : V → Hosting R τ) (s₂ : τ) : Prop :=
  ∀ A : Prog Q R Prop, win h₁ A s₁ = mean μ fun v => win (h₂ v) A s₂
theorem Mix.right {h₁ : Hosting R σ} {s₁ : σ} {μ : PMF V} {h₂ : V → Hosting R τ} {s₂ : τ} (g : Hosting R' σ') (u : σ')
    (e : Mix h₁ s₁ μ h₂ s₂) : Mix (both g h₁) (u, s₁) μ (fun v => both g (h₂ v)) (u, s₂) := fun A => by
  simp only [win_inLeft]; exact e _
end Graupel.Keygen.Links
