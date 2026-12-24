import MoulinUnaided.Carries.Statement.EngineShared
import MoulinUnaided.Carries.Statement.EngineWire
import MoulinUnaided.Statement.EngineParts
/-! # `MoulinUnaided.Statement.EngineParts`, read on the engine with carries

Each definition is the one of that file without the last letter `C`. Its model, ideal parts and limits are stated there, and those
of carries in `MoulinUnaided.Carries.Statement`. A name in a comment means the copy where there is one. Only the claims below are
repeated. Both claims are steps of proofs and have no top. -/
noncomputable section
namespace MoulinUnaided.EngineWire
open Common Common.Channels Moulin.Engine Classical Finset Function
open Moulin (Fp)
open MoulinUnaided.Engine (Rest)

variable {G : Setup} {α β : Type} {F : Face G} {Γ : Suite G}
variable (ρ : Rules G) (s : Crs G) (L : Limits) (K : After F α)

def belowPartsC : (x : (Op F ⊕ Prim Γ) ⊕ Small Γ) → (Parties G × K.σ) × Named Γ × Tosses.State Γ.plan →
    WithTables Γ (Two K.V fun _ : Handle G × Input G (Digest G) (Name G) => Γ.Tag × Dealt)
      (Asked F Γ x × (Parties G × K.σ) × Named Γ × Tosses.State Γ.plan)
  | .inl (.inr (.toss x)), z => (fun r => (r.1, z.1, z.2.1, r.2)) <$> toTables (Tosses.steps _ _ true x z.2.2)
  | .inl x, z => toBase (belowC ρ s K x z)
  | .inr y, z => .ask (.inr (.part y.1 y.2)) fun b => .ret (b, z)
def openPartsC (A : Asker F Γ α) : Open K Γ Prop := parted do
  let s ← constants
  let (i, k) ← toBase (K.init.via fun y => .ask (.inl y) .ret)
  let (a, z) ← (wiredParts L A (i, s)).serve (belowPartsC ρ s K) ((⟨[], [], 0⟩, k), fun _ _ _ => default, .init _)
  (· = true) <$> toBase ((K.last a z.1.2).via fun y => .ask (.inl y) .ret)
def chancePartsC (A : Asker F Γ α) : ℝ :=
  (Env.random K.ν).Pr (Prod.fst <$> (toPrf K (openPartsC ρ L K A)).serve (underKeys Γ.F) fun _ => none)
def costPartsC (A : Asker F Γ α) (n q : ℕ) : ℝ := let D := openPartsC ρ L K A
  prfMany (.random K.ν) Γ.F (toPrf K D) + collision (.random K.ν) (fun y => pure (Γ.hash y)) (toHash K D) + guesses Γ n q

/-- **The game and the compiler by parts act as those of `EngineWire`.** -/
def ActAlikeC : Prop := ∀ (G : Setup) (α : Type) (F : Face G) (K : After F α) (ρ : Rules G) (Γ : Suite G) (L : Limits) (A : Asker F Γ α),
  Indistinct (openPartsC ρ L K A) (openGameC ρ L K (unparted A)) ∧ ∀ x, Indistinct (compileParts L A x) (compile L (unparted A) x)
/-- **The engine on real messages realizes ideal preprocessing, with solvers that draw one part for such a call.** -/
def RealizesByPartsC : Prop := ∀ (G : Setup) (α : Type) (K : Rest G α) (D : Engine.Draw K) (ρ : Rules G) (Γ : Suite G) (L : Limits)
  (A : Asker K.face Γ α) n q, G.Ok → ρ.Ok → Blind K → Asks A n q → D.Right ρ.lay →
  let P := K.after ρ.lay; let P' := D.after ρ.lay; let ν := naming L G; let B := compileParts L A
  chancePartsC ρ L P A ≤ (Engine.Shared.gameC ν ρ P).chance B + costPartsC ρ L P A n q ∧
  chancePartsC ρ L P A ≤ Engine.Shared.trapdoorTermsC ν ρ P' B + soundnessError ρ.nb + factor ρ.nb *
    (Engine.Shared.hidingTermsC ν ρ P' B + P'.ideal.chance ((Engine.Shared.simulatorC ν ρ).run B)) + costPartsC ρ L P A n q
end MoulinUnaided.EngineWire
