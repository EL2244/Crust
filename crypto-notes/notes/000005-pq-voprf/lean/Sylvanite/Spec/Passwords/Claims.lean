import Sylvanite.Spec.Passwords.Budget
import Sylvanite.Spec.Passwords.HardenGame
/-!
The claims about hardening: `Oblivious`, `Binding` and `Undeniable`, with `Oprf`, what the OPRF costs in a game. `δ`
is statistical, for `work` hash calls in all.
-/
open ENNReal
namespace Sylvanite.Pw
open Final

variable {Leak : Type} {M : Model Bytes H}

/-- What the OPRF costs in a game: the condition on `T`, and the distance from its ideal functionality. -/
structure Oprf (M : Model Bytes H) (Leak : Type) where
  fits : Count → ℕ × ℕ → (T : ℕ) → Prop
  err : ∀ {G RG α}, Game G RG α → Adv M Leak G RG α → Count → ℕ × ℕ → (T : ℕ) → ℝ≥0∞

namespace Oprf
variable (o : Oprf M Leak) {G α : Type} {RG : G → Type} (w : Weights G) (b : Budget) (T : ℕ)
/-- The adversary keeps to `b`, and `T` covers the hash calls that the OPRF's bound charges. -/
def Covers (A : Adv M Leak G RG α) : Prop := w.Bounds A b ∧ o.fits (w.count b) (w.extra b) T
noncomputable def at' (g : Game G RG α) (A : Adv M Leak G RG α) := o.err g A (w.count b) (w.extra b) T
end Oprf

/-- How games are played; for a scheme `S` this is `Game.play S hard`. -/
abbrev Played (M : Model Bytes H) (Leak : Type) := ∀ {G RG α}, Game G RG α → Adv M Leak G RG α → PMF Bool

variable (Γ : Played M Leak) (shape : Bytes → Option Shape)
  (o : Oprf M Leak) (work : Budget → ℕ) (μ : (g T : ℕ) → ℝ≥0∞) (δ : (calls T : ℕ) → ℝ≥0∞)

namespace Harden
def Rogue.weights : Weights Rogue := ⟨fun _ => 0, fun _ => 0, fun _ => 1, fun _ => 1, 0, 1, 2, 4, false⟩
def Blind.weights : Weights Blind := ⟨fun _ => 0, fun _ => 0, fun _ => 1, fun _ => 1, 0, 1, 2, 4, false⟩

def Oblivious : Prop := ∀ A b T, o.Covers Blind.weights b T A →
  adv (Γ (oblivious shape false) A) (Γ (oblivious shape true) A) ≤
    o.at' Blind.weights b T (oblivious shape false) A + o.at' Blind.weights b T (oblivious shape true) A + δ b.calls (work b)

/-- This needs nothing of the OPRF. -/
def Binding : Prop := ∀ A b, Rogue.weights.Bounds A b → Γ (binding shape) A true ≤ δ b.calls (work b)

/-- For verifiable suites. -/
def Undeniable : Prop := ∀ A b T, o.Covers Rogue.weights b T A →
  Γ (denying shape) A true ≤ o.at' Rogue.weights b T (denying shape) A
end Harden

end Sylvanite.Pw
