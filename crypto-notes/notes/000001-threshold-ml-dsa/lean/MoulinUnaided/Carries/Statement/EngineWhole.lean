import MoulinUnaided.Carries.Statement.EngineParts
import MoulinUnaided.Statement.EngineWhole
/-! # `MoulinUnaided.Statement.EngineWhole`, read on the engine with carries

Each definition is the one of that file without the last letter `C`. Its model, ideal parts and limits are stated there, and those
of carries in `MoulinUnaided.Carries.Statement`. A name in a comment means the copy where there is one. Only the claims below are
repeated. -/
noncomputable section
namespace MoulinUnaided.EngineWire
open Common Common.Channels Moulin.Engine Classical Function
open MoulinUnaided.Engine (Rest)
variable {G : Setup} {α : Type} {F : Face G} {Γ : Suite G} (Φ : Wider Γ)

variable (ρ : Rules G) (L : Limits) (s : Crs G) (K : After F α)
def groundC : (x : (Op F ⊕ Prim Γ) ⊕ Small Γ) → Held Γ → Lines F Γ (Asked F Γ x × Held Γ)
  | .inl (.inl x), z => (fun r => (r.1, r.2, z.2)) <$> (ofCoins (partiesC ρ s x z.1)).via fun y => .ask (.inl y) .ret
  | .inl (.inr (.toss x)), z => (fun r => (r.1.1, z.1, (z.2.1.1, r.1.2), r.2)) <$>
      (Tosses.steps _ _ true x z.2.1.2).serve (fun c t => sample (Parts.byParts c t)) z.2.2
  | .inl (.inr x), z => (fun r => (r.1, z.1, r.2, z.2.2)) <$>
      (primitives x z.2.1).via fun y => .ask (.inr (y.1, .inl (Γ.hashed y.2))) fun r => .ret r.1
  | .inr y, z => (fun r => (r.1, z.1, z.2.1, r.2)) <$> sample (Parts.byParts (.part y.1 y.2) z.2.2)
def carriedC : (x : (Move F Γ ⊕ Small Γ) ⊕ Handle G × PadInput G) → Desk G × Held Γ →
    Lines F Γ (Two (Asking F Γ) (fun _ => Pad) x × Desk G × Held Γ)
  | .inl x, z => (fun r => (r.1.1, r.1.2, r.2)) <$> (wiring L s.W x z.1).serve (groundC ρ s) z.2
  | .inr y, z => .ask (.inr (y.1, .inr y.2)) fun r => .ret (r.2, z)
/-- **The network answers one move.** -/
def linesC (x : Move F Γ ⊕ Small Γ) (w : Whole Γ) : Lines F Γ (Asking F Γ x × Whole Γ) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (paddingParts Φ x w.1).serve (carriedC ρ L s) w.2

/-- The real game with all streams left open. This is the solver against the PRF. -/
def wholeGameC (A : Asker F Γ α) : Wide K Γ Prop := do
  let s ← constants
  let (i, k) ← K.init.via fun y => .ask (.inl y) .ret
  let (a, t) ← (A (i, s)).serve (fun x (t : Whole Γ × K.σ) => (fun r => (r.1.1, r.1.2, r.2)) <$> (linesC Φ ρ L s x t.1).serve (atop K) t.2)
    (.init, k)
  (· = true) <$> (K.last a t.2).via fun y => .ask (.inl y) .ret
def wholeChanceC (A : Asker F Γ α) : ℝ :=
  (Env.random K.ν).Pr (Prod.fst <$> (wholeGameC Φ ρ L K A).serve (underKeys Φ.F) fun _ => none)
/-- What real messages cost, for `n` messages and `q` calls of `G`, where a call for one part counts as one. -/
def wholeCostC (A : Asker F Γ α) (n q : ℕ) : ℝ := prfMany (.random K.ν) Φ.F (wholeGameC Φ ρ L K A) +
  collision (.random K.ν) (fun y => pure (Γ.hash y)) (toHash K (openPartsC ρ L K (drawingParts Φ A))) + guesses Γ n q
/-- **The engine with real pads realizes ideal preprocessing, with solvers that draw one part for such a call** and that run
the written draw `D`. -/
def WholeRealizesC : Prop := ∀ (G : Setup) (α : Type) (K : Rest G α) (D : Engine.Draw K) (ρ : Rules G) (Γ : Suite G) (Φ : Wider Γ)
  (L : Limits) (A : Asker K.face Γ α) n q, G.Ok → ρ.Ok → Blind K → Asks A n q → D.Right ρ.lay →
  let P := K.after ρ.lay; let P' := D.after ρ.lay; let ν := naming L G; let B := compileParts L (drawingParts Φ A)
  wholeChanceC Φ ρ L P A ≤ (Engine.Shared.gameC ν ρ P).chance B + wholeCostC Φ ρ L P A n q ∧
  wholeChanceC Φ ρ L P A ≤ Engine.Shared.trapdoorTermsC ν ρ P' B + soundnessError ρ.nb + factor ρ.nb *
    (Engine.Shared.hidingTermsC ν ρ P' B + P'.ideal.chance ((Engine.Shared.simulatorC ν ρ).run B)) + wholeCostC Φ ρ L P A n q
end MoulinUnaided.EngineWire
