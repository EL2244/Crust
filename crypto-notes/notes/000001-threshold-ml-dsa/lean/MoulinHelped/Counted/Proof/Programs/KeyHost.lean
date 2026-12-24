import MoulinHelped.Counted.Proof.Programs.KeyUse
open Cost Moulin.Proof.Chain MoulinMajority.Reduction
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option exponentiation.threshold 1200
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8000
namespace MoulinHelped.Counted.Programs.Key
open Classical Finset Shared.Games Moulin.Proof Moulin.Proof.Chain Cost.Val Common MoulinHelped.Counted.Programs.Box
open Cost.Data (code)
open Moulin.Proof.Box (Stage Caps)
open MoulinMajority.IdealSigner (Use)
variable {E : Library} {v : Val} {c c' : Code} {a b j m m' n : ℕ}

def stateParts (s : Chain.State) := (s.set, s.A, s.T, s.named, s.tries)
section
variable {s : Chain.State} {ρ}
instance evState [h : Ev E v s (via' stateParts ρ) c m] : Ev E v (stateParts s) ρ c m := h.as fun _ => id
instance evStateMk {x₁ x₂ x₃ x₄ x₅ ρ} [h : Ev E v (x₅, x₁, x₂, x₃, x₄) ρ c m] :
    Ev E v (⟨x₁, x₂, x₃, x₄, x₅⟩ : Chain.State) (via' stateParts ρ) c m := h.as fun _ => id
instance evSet {r} [h : Ev E v (stateParts s).1 r c m] : Ev E v s.set r c m := h
instance evA {r} [h : Ev E v (stateParts s).2.1 r c m] : Ev E v s.A r c m := h
instance evT {r} [h : Ev E v (stateParts s).2.2.1 r c m] : Ev E v s.T r c m := h
instance evNamed {r} [h : Ev E v (stateParts s).2.2.2.1 r c m] : Ev E v s.named r c m := h
instance evTriesOf {r} [h : Ev E v (stateParts s).2.2.2.2 r c m] : Ev E v s.tries r c m := h
instance evPk {rho r} [h : Ev E v (⟨rho, s.A, high s.T⟩ : PK) r c m] : Ev E v (s.pk rho) r c m := h
end

theorem size_four (i : Fin 4) : (code i).size ≤ 4 := by revert i; decide +kernel

variable (C : Caps)
abbrev most (b π f : ℕ) : ℕ := 2 ^ 43 + 2 ^ 7 * b + 2816 * π + 18 * f
def nth : ℕ → Code | 0 => .fst | i + 1 => .comp (nth i) .snd
abbrev arg (i : ℕ) : Code := .comp (nth i) .snd

def back {α : Type} (s : Chain.State) (o : Option (α × Box.Attempts × Cover)) : Option α × Chain.State :=
  o.elim (none, s) fun x => (some x.1, ⟨s.A, s.T, s.named, x.2.1, x.2.2⟩)
theorem reply_use (u s) : MoulinMajority.Reduction.reply (MoulinMajority.Reduction.simulate C) (.use u) s = s.named.elim (pure (none, s)) fun n =>
    back s <$> MoulinMajority.Reduction.simulate C n.1.row (s.pk n.2) s.T u (s.tries, s.set) := by
  simp only [MoulinMajority.Reduction.reply]
  rcases e : s.named with _ | ⟨k, rho⟩
  · rfl
  · refine congrArg (· <$> _) (funext fun o => ?_); cases o <;> simp [back, e]
end MoulinHelped.Counted.Programs.Key
