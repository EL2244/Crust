import MoulinUnaided.Carries.Statement.EngineShared
import MoulinUnaided.Carries.Statement.EngineWire
import MoulinUnaided.Statement.EngineOuter
/-! # `MoulinUnaided.Statement.EngineOuter`, read on the engine with carries

Each definition is the one of that file without the last letter `C`. Its model, ideal parts and limits are stated there, and those
of carries in `MoulinUnaided.Carries.Statement`. A name in a comment means the copy where there is one. Only the claims below are
repeated. `PadsC` is a step of the proof and has no top. -/
noncomputable section
namespace MoulinUnaided.EngineWire
open Common Common.Channels Moulin.Engine Classical Finset Function
open Moulin (Fp)
open MoulinUnaided.Engine (Rest)
variable {G : Setup} {α : Type} {F : Face G} {Γ : Suite G}

variable (Φ : Wider Γ)

variable (ρ : Rules G) (L : Limits) (K : After F α)
/-- A move runs the channel code over the parties and the primitives, and a pad reads its stream. -/
def aroundC (s : Crs G) : (x : Move F Γ ⊕ Handle G × PadInput G) → Desk G × (Parties G × K.σ) × Named Γ × Tosses.State Γ.plan →
    Wide K Γ (Two Move.Reply (fun _ => Pad) x × Desk G × (Parties G × K.σ) × Named Γ × Tosses.State Γ.plan)
  | .inl x, z => (fun r => (r.1.1, r.1.2, r.2)) <$> widen K ((wire L s.W x z.1).serve (belowC ρ s K) z.2)
  | .inr y, z => .ask (.inr (y.1, .inr y.2)) fun r => .ret (r.2, z)
/-- The real game with all streams left open. This is the solver against the PRF. -/
def wideGameC (A : Attacker F Γ α) : Wide K Γ Prop := do
  let s ← constants
  let (i, k) ← K.init.via fun y => .ask (.inl y) .ret
  let (a, z) ← (padded Φ A (i, s)).serve (aroundC ρ L K s)
    (⟨fun _ => none, fun _ => {}, fun _ => [], fun _ => none⟩, (⟨[], [], 0⟩, k), fun _ _ _ => default, .init _)
  (· = true) <$> (K.last a z.2.1.2).via fun y => .ask (.inl y) .ret
/-- **The chance of a win with real pads.** -/
def paddedChanceC (A : Attacker F Γ α) : ℝ :=
  (Env.random K.ν).Pr (Prod.fst <$> (wideGameC Φ ρ L K A).serve (underKeys Φ.F) fun _ => none)
def paddedCostC (A : Attacker F Γ α) (n q : ℕ) : ℝ := prfMany (.random K.ν) Φ.F (wideGameC Φ ρ L K A) +
  collision (.random K.ν) (fun y => pure (Γ.hash y)) (toHash K (openGameC ρ L K (drawing Φ A))) + guesses Γ n q

/-- **Real pads cost one exchange of the term for the PRF**, so each bound on `chance` with `cost` carries over. -/
def PadsC : Prop := ∀ (G : Setup) (α : Type) (F : Face G) (K : After F α) (ρ : Rules G) (Γ : Suite G) (Φ : Wider Γ) (L : Limits)
  (A : Attacker F Γ α), (∀ n q, Bounded A n q → Bounded (drawing Φ A) n q) ∧
  paddedChanceC Φ ρ L K A - prfMany (.random K.ν) Φ.F (wideGameC Φ ρ L K A) ≤
    chanceC ρ L K (drawing Φ A) - prfMany (.random K.ν) Γ.F (toPrf K (openGameC ρ L K (drawing Φ A)))
/-- **And so the engine with real pads realizes ideal preprocessing**, with solvers that run the written draw `D`. -/
def PaddedRealizesC : Prop := ∀ (G : Setup) (α : Type) (K : Rest G α) (D : Engine.Draw K) (ρ : Rules G) (Γ : Suite G) (Φ : Wider Γ)
  (L : Limits) (A : Attacker K.face Γ α) n q, G.Ok → ρ.Ok → Blind K → Bounded A n q → D.Right ρ.lay →
  let P := D.after ρ.lay; let ν := naming L G; let B := compile L (drawing Φ A)
  paddedChanceC Φ ρ L (K.after ρ.lay) A ≤ Engine.Shared.trapdoorTermsC ν ρ P B + soundnessError ρ.nb + factor ρ.nb *
    (Engine.Shared.hidingTermsC ν ρ P B + P.ideal.chance ((Engine.Shared.simulatorC ν ρ).run B)) +
    paddedCostC Φ ρ L (K.after ρ.lay) A n q
end MoulinUnaided.EngineWire
