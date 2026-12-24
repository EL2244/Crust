import Glaze.Game.Quantum.At228.Statement.Whole
import Glaze.Game.Statement.Draws

/-! # Glaze with other draws, at 228 bits

Each declaration is the one of the same name in `Glaze/Game/Statement/Draws`, at the parameters for 228 bits that `At228/Main` lists. All other names are those of that file, and its remarks on the model, on what stays ideal and on cost hold here. -/
noncomputable section
namespace Glaze.Game.At228
open Common hiding Vec
open Common.Threshold Common.KeyOnly MeasureTheory ProbabilityTheory Function Classical JointTest
open Finset hiding image
open scoped Matrix
variable {Γ : Setting} {ρ : Row} {R : Rotation}

/-! ## The protocol with other draws -/

namespace Draws
variable (D : Draws Γ.ρ Γ.R)
/-- `scheme₃` with these draws. -/
abbrev scheme : Scheme (types Γ) (Bytes ⊕ (Ora Γ ⊕ Ora₂ Γ) ⊕ Ora₃ Γ) (Hashes₃ Γ) := { scheme₃ Γ with
  State := (scheme₃ Γ).State × D.Store
  setup := (fun r => (r.1, fun i => (r.2.1 i, {}), r.2.2)) <$> (scheme₃ Γ).setup
  step i run x _ s := if Empty₃ x then pure (((.inner .refused, none), []), s) else
    (fun r => (((r.1.1.1, r.2.2), []), (r.1.1.2, r.2.1), r.1.2)) <$>
      (D.step₂ i run (x.map id (·.1)) s.1.1 s.2).serve (argue i (x.elim (fun _ _ => none) (·.2))) (s.1.2, none) }
/-- The same log. -/
def log (w : Log (Draws.scheme D)) : Log (scheme₃ Γ) :=
  ⟨w.pub, w.events.map fun | .step i run x y n => .step i run x y n | .corrupt i => .corrupt i⟩
/-- The caps of `model₃`. -/
def model (Qa Qs Qr : ℕ) : Model (Draws.scheme D) := { Model.static fun c => c.T - 1 with allows w := (model₃ Γ Qa Qs Qr).allows ((Draws.log D) w) }
/-- The same adversary against `scheme₃`, move by move. -/
def recast {α : Type} (A : Adversary (Draws.scheme D) α) : Adversary (scheme₃ Γ) α := fun (pub, st) =>
  let move (x : Move (scheme₃ Γ)) : Prog (Move (scheme₃ Γ)) Move.Reply x.Reply := call x
  (A (pub, fun i => (st i).map (·, {}))).via fun
    | .oracle x => move (.oracle x) | .step i run x => move (.step i run x) | .ideal c x => move (.ideal c x) | .corrupt _ => pure none
variable (C : Finset (Party Γ.ρ)) (n : Numbers) (Qr : ℕ) (A : Adversary (Draws.scheme D) (Forgery (types Γ)))
/-- The chance of a forgery. -/
def advantage : ℝ := let M := (Draws.model D) n.Qa n.Qs Qr; M.adv (world₃ Γ).env C (M.unapproved 0) A
def Counted : Prop := ∀ x, Law.Calls Move.isOracle (A x) n.q ∧ Law.Calls (!·.isOracle) (A x) n.qM
end Draws

/-! ## Draws near the exact ones -/
/-- **Other draws.** -/
def Redrawn : Prop := ∀ (Γ : Setting) (D : Draws Γ.ρ Γ.R) C (n : Numbers) Qr A (ε a d : ℝ), Γ.Δ.Sound n.R → 0 ≤ ε → 1 < a → 0 ≤ d →
  D.Near ε a d → (Draws.advantage D) C n Qr A ≤ redrawn (n.Qa * honest C) ε a d (advantage₃ C n Qr ((Draws.recast D) A))
/-- **With exact draws the copy is `scheme₃`.** -/
def Copies : Prop := ∀ (Γ : Setting) C n Qr A,
  (Draws.advantage (Draws.exact Γ.ρ Γ.R)) C n Qr A = advantage₃ C n Qr ((Draws.recast (Draws.exact Γ.ρ Γ.R)) A)
/-- **The recast keeps the counts.** -/
def RecastCounts : Prop := ∀ (Γ : Setting) (D : Draws Γ.ρ Γ.R) n A, (Draws.Counted D) n A → Counted₃ n ((Draws.recast D) A)

end Glaze.Game.At228
