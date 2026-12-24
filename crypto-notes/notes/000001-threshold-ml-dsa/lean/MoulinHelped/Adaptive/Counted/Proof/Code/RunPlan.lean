-- Counterpart under static corruption: `MoulinHelped.Proof.Game.Run.Plan`.
import MoulinHelped.Adaptive.Counted.Proof.Code.Base
import MoulinHelped.Proof.Game.Run.Plan
open Moulin
noncomputable section
namespace MoulinHelped.Adaptive
attribute [local instance] Bad.none
open Finset Shared.Games Moulin.Proof
variable {S β : Type}

def Relation.map {T : Type} (g : S → T) (c : Relation S) : Relation T := ⟨c.pairs.map fun z => (g z.1, g z.2), g c.v, c.mask⟩
def Program.Maps {T γ : Type} (g : S → T) (last : β → γ → Prop) : Program S β → Program T γ → Prop
  | .done b, .done b' => last b b'
  | .fail, .fail => True
  | .step c k, .step c' k' => c' = c.map (Relation.map g) ∧ ∀ r : List (Fp × S), (k r).Maps g last (k' (r.map fun z => (z.1, g z.2)))
  | _, _ => False
def Outputs.map {T : Type} (g : S → T) (o : Outputs S) : Outputs T := ⟨o.revealed, fun x k => g (o.shared x k)⟩
def Natural : Prop := ∀ (S T : Type) [AddCommGroup S] [Module Fp S] [One S] [AddCommGroup T] [Module Fp T] [One T]
  (g : S →ₗ[Fp] T), g 1 = 1 → ∀ (r : Row) (kept e : ℕ → S) (K : ℕ) (live : ℕ → ℕ),
  Program.Maps g (fun o o' => Outputs.map g o = o') (batchProgram r kept e K live) (batchProgram r (g ∘ kept) (g ∘ e) K live) ∧
  Program.Maps g (fun o o' => Outputs.map g o = o') (keygenProgram r kept e) (keygenProgram r (g ∘ kept) (g ∘ e))
end MoulinHelped.Adaptive
