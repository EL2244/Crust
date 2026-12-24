import Graupel.Keygen.Quantum.Proof.Late.Plan
import Graupel.Keygen.Quantum.Proof.Acts
import Graupel.Keygen.Links.Proof.Both
/-! # The hops from the real game to the last store

Three hops read the calls in superposition: a clash of two logged points, the commitments of honest parties, and G at corrupt parties. -/
noncomputable section
namespace Graupel.Keygen.Quantum.Late
open Classical Finset Function Common Common.Threshold Whole Links
open Common.Channels (win)
open scoped ENNReal

/-- G at corrupt parties as in Prints.ideal, where the question for the flag gets the answer no. -/
def unread {X Id Rnd Fp W : Type} [Fintype Fp] [Inhabited Fp] [Fintype W] [Inhabited W] :
    Hosting (Prints.Call.Ans (X := X) (Id := Id) (Rnd := Rnd) (Fp := Fp) W) (Prints.Ideal X Id Rnd Fp W)
  | .lost, s => .pure (False, s)
  | x, s => Prints.ideal x s
/-- Commitments of honest parties hide. -/
def Hides : Prop := ∀ (Cx Id Rnd Fp W : Type) [Fintype Rnd] [Inhabited Rnd] [Fintype Fp] [Inhabited Fp] [AddCommGroup W] [Fintype W]
  (A : Prog (Vows.Call Cx Id Rnd W) (Vows.Call.Ans Fp) Prop) (q d h : ℕ), Acts (· matches .G _) q d h (fun _ : Unit => A) →
  let v := Gains.quantum q d h; let μ : ℝ := 1 / Fintype.card Rnd
  Near (win (Vows.host true) A (fun _ => none, fun _ => none)).toReal (win (Vows.host false) A (fun _ => none, fun _ => none)).toReal
    (v.hideX 1 0 μ) (v.hideE 1 0 μ)
/-- The pad becomes a function of the first part. -/
def Splits : Prop := ∀ (X Id Rnd Fp W : Type) [Fintype Fp] [Inhabited Fp] [Fintype W] [Inhabited W]
  (A : Prog (Prints.Call X Id Rnd Fp) (Prints.Call.Ans W) Prop) (q d h : ℕ), Acts (· matches .G _) q d h (fun _ : Unit => A) →
  Near (win Prints.real A fun _ => none).toReal (win unread A ⟨fun _ => none, fun _ => none, False⟩).toReal (smallRange q d h (Fintype.card Fp)) 0
/-- The log changes nothing, and it clashes rarely. -/
def Clashes : Prop := ∀ Λ T N C loads (E : Evaluator) (F : Primitives E) (A : Links.Adversary Λ T N C loads F) (q d h M : ℕ),
  Acts mark q d h A → Sends mark A M → (wire Λ T N C loads F).chance N C A ≤
    (win (store Λ N C) (watched A) (.init Λ, fun _ => none)).toReal + (gains q d h M).collide 1 (256 * M) (1 / 2 ^ 512)
end Graupel.Keygen.Quantum.Late
