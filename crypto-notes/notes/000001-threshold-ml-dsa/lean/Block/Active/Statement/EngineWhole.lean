import Block.Active.Statement.EngineOuter
import Block.Active.Statement.EngineParts
/-! # Real pads and calls of `G` for one part, together, with blocks

This is `MoulinUnaided/Statement/EngineWhole` over the model of `Block/Engine`, with no change but the types. Openings go bare, and the term for
the PRF is one advantage under all keys in use. -/
noncomputable section
namespace MoulinBlock.EngineWire
open MoulinUnaided.EngineWire
open Moulin.Engine (distM pieces)
open Common Common.Channels MoulinBlock.Engine Classical Function
open MoulinBlock.Engine (Rest)
variable {G : Setup} {α : Type} {F : Face G} {Γ : Suite G} (Φ : Wider Γ)

abbrev Asking (F : Face G) (Γ : Suite G) := Two (Move.Reply (F := F) (Γ := Γ)) (Small.Ans (Γ := Γ))
/-- The layer of `EngineOuter`, which passes calls for one part on. -/
def paddingParts : (x : Move F Γ ⊕ Small Γ) → Book Γ →
    Prog ((Move F Γ ⊕ Small Γ) ⊕ Handle G × PadInput G) (Two (Asking F Γ) fun _ => Pad) (Asking F Γ x × Book Γ)
  | .inl x, b => (padding Φ x b).via fun | .inl y => .ask (.inl (.inl y)) .ret | .inr y => .ask (.inr y) .ret
  | .inr y, b => .ask (.inl (.inr y)) fun r => .ret (r, b)
def Book.init : Book Γ := ⟨[], [], fun _ _ _ => default⟩
/-- The adversary of `EngineParts` that draws the streams of pads itself. -/
def drawingParts (A : Asker F Γ α) : Asker F Γ α := fun x =>
  aside (fun _ => unif Pad) (Prod.fst <$> (A x).serve (paddingParts Φ) .init)

/-! ## The network -/
/-- Programs over the later game that leave all streams of honest pairs open, on hashed inputs. -/
abbrev Lines (F : Face G) (Γ : Suite G) :=
  Prog (Top F ⊕ Handle G × (Input G Piece Piece ⊕ PadInput G)) (Two (Top.Reply F) fun _ => (Γ.Tag × Dealt) × Pad)
/-- The parties, the named keys with the commitments, and the parts of tosses and seeds that are known. -/
abbrev Held (Γ : Suite G) := Parties G × (Named Γ × Tosses.State Γ.plan) × Parts.Known Γ.tables
variable (ρ : Rules G) (L : Limits) (s : Crs G) (K : After F α)
def ground : (x : (Op F ⊕ Prim Γ) ⊕ Small Γ) → Held Γ → Lines F Γ (Asked F Γ x × Held Γ)
  | .inl (.inl x), z => (fun r => (r.1, r.2, z.2)) <$> (ofCoins (parties ρ s x z.1)).via fun y => .ask (.inl y) .ret
  | .inl (.inr (.toss x)), z => (fun r => (r.1.1, z.1, (z.2.1.1, r.1.2), r.2)) <$>
      (Tosses.steps _ _ true x z.2.1.2).serve (fun c t => sample (Parts.byParts c t)) z.2.2
  | .inl (.inr x), z => (fun r => (r.1, z.1, r.2, z.2.2)) <$>
      (primitives x z.2.1).via fun y => .ask (.inr (y.1, .inl (Γ.hashed y.2))) fun r => .ret r.1
  | .inr y, z => (fun r => (r.1, z.1, z.2.1, r.2)) <$> sample (Parts.byParts (.part y.1 y.2) z.2.2)
def carried : (x : (Move F Γ ⊕ Small Γ) ⊕ Handle G × PadInput G) → Desk G × Held Γ →
    Lines F Γ (Two (Asking F Γ) (fun _ => Pad) x × Desk G × Held Γ)
  | .inl x, z => (fun r => (r.1.1, r.1.2, r.2)) <$> (wiring L s.W x z.1).serve (ground ρ s) z.2
  | .inr y, z => .ask (.inr (y.1, .inr y.2)) fun r => .ret (r.2, z)
abbrev Whole (Γ : Suite G) := Book Γ × Desk G × Held Γ
def Whole.init : Whole Γ := (.init, ⟨fun _ => none, fun _ => {}, fun _ => [], fun _ => none⟩, ⟨[], [], 0⟩,
  (fun _ _ _ => default, .init _), fun _ _ => none)
/-- **The network answers one move.** -/
def lines (x : Move F Γ ⊕ Small Γ) (w : Whole Γ) : Lines F Γ (Asking F Γ x × Whole Γ) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (paddingParts Φ x w.1).serve (carried ρ L s) w.2

/-! ## The game -/
def atop : (x : Top F ⊕ Handle G × (Input G Piece Piece ⊕ PadInput G)) → K.σ →
    Wide K Γ (Two (Top.Reply F) (fun _ => (Γ.Tag × Dealt) × Pad) x × K.σ)
  | .inl x, k => (K.around x k).via fun y => .ask (.inl y) .ret
  | .inr y, k => .ask (.inr y) fun r => .ret (r, k)
/-- The real game with all streams left open. This is the solver against the PRF. -/
def wholeGame (A : Asker F Γ α) : Wide K Γ Prop := do
  let s ← constants
  let (i, k) ← K.init.via fun y => .ask (.inl y) .ret
  let (a, t) ← (A (i, s)).serve (fun x (t : Whole Γ × K.σ) => (fun r => (r.1.1, r.1.2, r.2)) <$> (lines Φ ρ L s x t.1).serve (atop K) t.2)
    (.init, k)
  (· = true) <$> (K.last a t.2).via fun y => .ask (.inl y) .ret
def wholeChance (A : Asker F Γ α) : ℝ :=
  (Env.random K.ν).Pr (Prod.fst <$> (wholeGame Φ ρ L K A).serve (underKeys Φ.F) fun _ => none)
/-- What real messages cost, for `n` messages and `q` calls of `G`, where a call for one part counts as one. -/
def wholeCost (A : Asker F Γ α) (n q : ℕ) : ℝ := prfMany (.random K.ν) Φ.F (wholeGame Φ ρ L K A) +
  collision (.random K.ν) (fun y => pure (Γ.hash y)) (toHash K (openParts ρ L K (drawingParts Φ A))) + guesses Γ n q
/-- **The engine with real pads realizes ideal preprocessing, with solvers that draw one part for such a call** and that run
the written draw `D`. -/
def WholeRealizes : Prop := ∀ (G : Setup) (α : Type) (K : Rest G α) (D : Engine.Draw K) (ρ : Rules G) (Γ : Suite G) (Φ : Wider Γ)
  (L : Limits) (A : Asker K.face Γ α) n q, G.Ok → ρ.Ok → Blind K → Asks A n q → D.Right ρ.lay →
  let P := K.after ρ.lay; let P' := D.after ρ.lay; let ν := naming L G; let B := compileParts L (drawingParts Φ A)
  wholeChance Φ ρ L P A ≤ (Engine.Shared.game ν ρ P).chance B + wholeCost Φ ρ L P A n q ∧
  wholeChance Φ ρ L P A ≤ Engine.Shared.trapdoorTerms ν ρ P' B + soundnessError ρ.nb + factor ρ.nb *
    (Engine.Shared.hidingTerms ν ρ P' B + P'.ideal.chance ((Engine.Shared.simulator ν ρ).run B)) + wholeCost Φ ρ L P A n q
end MoulinBlock.EngineWire
