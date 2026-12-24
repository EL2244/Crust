import Graupel.Proof.NoiseShapeCheck
import Graupel.Statement.Circuit.Program
noncomputable section
namespace Graupel.Proof.Noise.Shapes
open Graupel.Proof.Noise.Slots
set_option maxRecDepth 100000

instance : Nonempty Env := ⟨⟨⟨0, 0, 0, 0⟩, Classical.arbitrary _⟩⟩
theorem all_of_worst {β : Type} [Nonempty β] {p : β → Bool} (h : p (Classical.epsilon (p · = false)) = true) (E : β) :
    p E = true := by
  by_contra k
  exact absurd (h.symm.trans (Classical.epsilon_spec (p := (p · = false)) ⟨E, by simpa using k⟩)) (by simp)
def absorbs : Step → Bool | .absorb .. => true | _ => false
def early (P : Program) : Bool := (P.drop (inputs 0).2.length).all (!absorbs ·)
def full (T : ℕ → Form) (P : Program) : ℕ → Bool := P.rec (fun _ => true) fun t _ rest i =>
  (match t with | .image _ n | .product _ n => (T i).special.beq n.shape.2.2.1 | _ => true) && strict (i + 1) rest
def passes (E : Env) : Bool := let P := program E.C E.α
  check P outputs && early P && strict (table P) fun S => full (read S) P 0
theorem passed : ∀ E, passes E = true := all_of_worst (by decide +kernel)
end Graupel.Proof.Noise.Shapes
