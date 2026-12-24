import Block.Active.Statement.EngineApart
import Block.Active.Proof.Wire.Whole
/-! # The plan of the proof for cut sides in the engine

The adversary with its layer of pads is one program in three games. In the first all streams come from one table. In the second
the common streams and the tests of cut sides are calls, and the other streams of cut sides and the pads are tables in the state.
The third is the game with no cuts, behind the guard. -/
noncomputable section
namespace MoulinBlock.EngineWire.Apart
open MoulinUnaided.EngineWire
open Moulin.Engine (distM pieces)
open Common Common.Channels MoulinBlock.Engine Classical Finset Function
open MoulinBlock.Engine (Rest)
open Suite (lookup)
variable {G : Setup} {α β : Type} {F : Face G} {Γ : Suite G} (Φ : Wider Γ) (ρ : Rules G) (L : Limits) (s : Crs G) (K : After F α)

/-! ## A move, with the primitives on streams left open -/
abbrev Base (Γ : Suite G) := (Parties G × K.σ) × Tosses.State Γ.plan × Parts.Known Γ.tables
abbrev Prims (Γ : Suite G) := Prog (K.Z ⊕ Prim Γ) (Two K.V (Prim.Ans Γ))
def bottom : (x : (Op F ⊕ Prim Γ) ⊕ Small Γ) → Base K Γ → Prims K Γ (Asked F Γ x × Base K Γ)
  | .inl (.inl x), z => (fun r => (r.1.1, (r.1.2, r.2), z.2)) <$>
      ((ofCoins (parties ρ s x z.1.1)).serve K.around z.1.2).via fun y => .ask (.inl y) .ret
  | .inl (.inr (.toss x)), z => (fun r => (r.1.1, z.1, r.1.2, r.2)) <$>
      (Tosses.steps _ _ true x z.2.1).serve (fun c t => sample (Parts.byParts c t)) z.2.2
  | .inl (.inr x), z => .ask (.inr x) fun r => .ret (r, z)
  | .inr y, z => (fun r => (r.1, z.1, z.2.1, r.2)) <$> sample (Parts.byParts (.part y.1 y.2) z.2.2)
abbrev Floor (Γ : Suite G) := Desk G × Base K Γ
def core (x : Move F Γ ⊕ Small Γ) (z : Floor K Γ) : Prims K Γ (Asking F Γ x × Floor K Γ) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (wiring L s.W x z.1).serve (bottom ρ s K) z.2
def Floor.init (k : K.σ) : Floor K Γ := (⟨fun _ => none, fun _ => {}, fun _ => [], fun _ => none⟩, (⟨[], [], 0⟩, k), .init _, fun _ _ => none)
/-- The primitives on the named keys alone. -/
def keyed (x : Prim Γ) (k : Named Γ) : Streams Γ (x.Ans × Named Γ) := (fun r => (r.1, r.2.1)) <$> primitives x (k, .init _)

/-! ## The three games -/
abbrev Padded (F : Face G) (Γ : Suite G) := ((Move F Γ ⊕ Small Γ) ⊕ Cut G) ⊕ Read G
abbrev Padded.Ans : Padded F Γ → Type := Two (Two (Asking F Γ) fun _ => Unit) fun _ => Wide.Ans Γ
/-- The adversary with its layer of pads, on a host `h` over the oracles that `ora` reaches. It wins if the later game says so and `ok` holds. -/
def play {Q σ : Type} {R : Q → Type} (ora : (y : K.Z) → Prog Q R (K.V y))
    (h : Crs G → (x : Padded F Γ) → σ → Prog Q R (x.Ans × σ)) (start : K.σ → σ) (last : σ → K.σ) (ok : σ → Prop)
    (A : Cutter F Γ α) : Prog Q R Prop := do
  let s ← constants
  let y ← K.init.via ora
  let r ← (Prod.fst <$> (A (y.1, s)).serve (padded Φ) (.init, ⊥)).serve (h s) (start y.2)
  (fun v => v = true ∧ ok r.2) <$> (K.last r.1 (last r.2)).via ora
def Sides.mark (T : Sides G) (i : Option (Party G)) (h : Handle G) : Sides G :=
  { T with read := fun j k => T.read j k ∨ i = some j ∧ k = h }
def Sides.more (T : Sides G) (p : Cut G) : Sides G := ⟨T.cut ⊔ p, T.read, T.late ∨ ∃ i h, p i h ∧ T.read i h⟩

abbrev One (Γ : Suite G) := Prog (K.Z ⊕ Read G) (Two K.V fun _ => Wide.Ans Γ)
def primOne : (y : K.Z ⊕ Prim Γ) → Named Γ × Sides G → One K Γ (Two K.V (Prim.Ans Γ) y × Named Γ × Sides G)
  | .inl y, u => .ask (.inl y) fun r => .ret (r, u)
  | .inr x, u => (fun r => (r.1.1, r.1.2, r.2)) <$> (keyed x u.1).serve (fun y T =>
      .ask (.inr (x.reader.filter (T.cut · (handle y.2)), .inl y.2)) fun r => .ret (r.1, T.mark x.reader (handle y.2))) u.2
def hostOne : (x : Padded F Γ) → Floor K Γ × Named Γ × Sides G → One K Γ (x.Ans × Floor K Γ × Named Γ × Sides G)
  | .inl (.inl x), u => (fun r => (r.1.1, r.1.2, r.2)) <$> (core ρ L s K x u.1).serve (primOne K) u.2
  | .inl (.inr p), u => pure ((), u.1, u.2.1, u.2.2.more p)
  | .inr y, u => .ask (.inr y) fun r => .ret (r, u)
def gameOne (A : Cutter F Γ α) : One K Γ Prop := play Φ K (fun y => .ask (.inl y) .ret) (fun s => hostOne ρ L s K)
  (fun k => (.init K k, fun _ _ _ => default, .init)) (·.1.2.1.2) (¬ ·.2.2.late) A

/-- The streams of cut sides other than their tests, and the pads. -/
abbrev Own (Γ : Suite G) := Party G × In G → Option (Γ.Tag × Dealt)
abbrev Pads (Γ : Suite G) := Read G → Option (Wide.Ans Γ)
abbrev Probing (Γ : Suite G) := Prog ((K.Z ⊕ Handle G × In G) ⊕ (Party G × In G) × Γ.Tag)
  (Two (Two K.V fun _ => Γ.Tag × Dealt) fun _ => Prop)
def readBy (i : Option (Party G)) (y : Handle G × In G) (u : Sides G × Own Γ) : Probing K Γ ((Γ.Tag × Dealt) × Sides G × Own Γ) :=
  (i.filter (u.1.cut · (handle y.2))).elim (.ask (.inl (.inr y)) fun r => .ret (r, u.1.mark i (handle y.2), u.2)) fun j =>
    (fun r => (r.1, u.1.mark i (handle y.2), r.2)) <$> lookup u.2 (j, y.2)
def readAll (x : Prim Γ) (u : Named Γ × Sides G × Own Γ) : Probing K Γ (x.Ans × Named Γ × Sides G × Own Γ) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (keyed x u.1).serve (readBy K x.reader) u.2
def primTwo : (y : K.Z ⊕ Prim Γ) → Named Γ × Sides G × Own Γ → Probing K Γ (Two K.V (Prim.Ans Γ) y × Named Γ × Sides G × Own Γ)
  | .inl y, u => .ask (.inl (.inl y)) fun r => .ret (r, u)
  | .inr (.test e j i d x t), u => let y : In G := .inl (e, j, i, between j i d, x)
      if j ∉ G.C ∧ j ≠ i ∧ u.2.1.cut i (handle y) then .ask (.inr ((i, y), t)) fun r => .ret (r, u.1, u.2.1.mark i (handle y), u.2.2)
      else readAll K (.test e j i d x t) u
  | .inr x, u => readAll K x u
abbrev StTwo (Γ : Suite G) := Pads Γ × Floor K Γ × Named Γ × Sides G × Own Γ
def hostTwo : (x : Padded F Γ) → StTwo K Γ → Probing K Γ (x.Ans × StTwo K Γ)
  | .inl (.inl x), u => (fun r => (r.1.1, u.1, r.1.2, r.2)) <$> (core ρ L s K x u.2.1).serve (primTwo K) u.2.2
  | .inl (.inr p), u => pure ((), u.1, u.2.1, u.2.2.1, u.2.2.2.1.more p, u.2.2.2.2)
  | .inr y, u => (fun r => (r.1, r.2, u.2)) <$> lookup u.1 y
def gameTwo (A : Cutter F Γ α) : Probing K Γ Prop := play Φ K (fun y => .ask (.inl (.inl y)) .ret) (fun s => hostTwo ρ L s K)
  (fun k => (fun _ => none, .init K k, fun _ _ _ => default, .init, fun _ => none)) (·.2.1.2.1.2) (¬ ·.2.2.2.1.late) A
section
variable {O X Tag : Type} {RO : O → Type} [Fintype Tag] [Nonempty Tag]
/-- A test reads a random function, or it fails. -/
def probe : (y : O ⊕ X × Tag) → (X → Option Tag) → Prog O RO (Two RO (fun _ => Prop) y × (X → Option Tag))
  | .inl y, T => .ask y fun r => .ret (r, T)
  | .inr y, T => (fun r => (r.1 = y.2, r.2)) <$> lookup T y.1
def refuse : (y : O ⊕ X × Tag) → Prog O RO (Two RO (fun _ => Prop) y) | .inl y => .ask y .ret | .inr _ => pure False
/-- The calls of the second kind get the values of `g`. -/
def fixing {Y : Type} (g : X → Y) : (y : O ⊕ X) → Prog O RO (Two RO (fun _ => Y) y) | .inl y => .ask y .ret | .inr y => pure (g y)
end

def primThree : (y : K.Z ⊕ Prim Γ) → Named Γ → Open K Γ (Two K.V (Prim.Ans Γ) y × Named Γ)
  | .inl y, k => .ask (.inl y) fun r => .ret (r, k)
  | .inr x, k => (keyed x k).via fun y => .ask (.inr y) .ret
def plainMove (x : Move F Γ ⊕ Small Γ) (u : Floor K Γ × Named Γ) : Open K Γ (Asking F Γ x × Floor K Γ × Named Γ) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (core ρ L s K x u.1).serve (primThree K) u.2
abbrev StThree (Γ : Suite G) := Pads Γ × Guard G × Floor K Γ × Named Γ
def hostThree : (x : Padded F Γ) → StThree K Γ → Open K Γ (x.Ans × StThree K Γ)
  | .inl x, u => (fun r => (r.1.1, u.1, r.1.2, r.2)) <$> (guard x u.2.1).serve (plainMove ρ L s K) u.2.2
  | .inr y, u => (fun r => (r.1, r.2, u.2)) <$> lookup u.1 y
def gameThree (A : Cutter F Γ α) : Open K Γ Prop := play Φ K (fun y => .ask (.inl y) .ret) (fun s => hostThree ρ L s K)
  (fun k => (fun _ => none, ⟨⊥, [], fun _ => none, fun _ => False⟩, .init K k, fun _ _ _ => default)) (·.2.2.1.2.1.2) (fun _ => True) A

/-! ## The steps -/
abbrev Each (p : ∀ (G : Setup) (α : Type) (F : Face G) (Γ : Suite G), Wider Γ → Rules G → Limits → After F α → Cutter F Γ α → Prop) : Prop :=
  ∀ G α F Γ Φ ρ L K A, p G α F Γ Φ ρ L K A
/-- Pads that are not counted as reads make fewer cuts late. -/
def ToOne : Prop := Each fun _ _ _ _ Φ ρ L K A => (game Φ ρ L K A).Below (gameOne Φ ρ L K A)
/-- One table is four tables. -/
def ToTwo : Prop := Each fun _ _ _ _ Φ ρ L K A => (Env.random K.ν).Pr (aside (fun _ => unif _) (gameOne Φ ρ L K A)) ≤
  (Env.random K.ν).Pr (aside (fun _ => unif _) (Prod.fst <$> (gameTwo Φ ρ L K A).serve probe fun _ => none))
def FewTests : Prop := Each fun _ _ _ _ Φ ρ L K A => ∀ n q, Asks A n q → (gameTwo Φ ρ L K A).Calls Sum.isRight (256 * n)
def Guess : Prop := ∀ (O X Tag : Type) (RO : O → Type) [Fintype Tag] [Inhabited Tag] (E : Env O RO)
  (p : Prog (O ⊕ X × Tag) (Two RO fun _ => Prop) Prop) (n : ℕ), p.Calls Sum.isRight n →
  E.Pr (Prod.fst <$> p.serve probe fun _ => none) ≤ E.Pr (p.via refuse) + n / Fintype.card Tag
/-- A bound that holds for each function holds for a random one. -/
def Fixed : Prop := ∀ (O X Y : Type) (RO : O → Type) [Fintype Y] [Nonempty Y] (E : Env O RO) (p p' : Prog (O ⊕ X) (Two RO fun _ => Y) Prop),
  (∀ g, (p.via (fixing g)).Below (p'.via (fixing g))) → E.Pr (aside (fun _ => unif Y) p) ≤ E.Pr (aside (fun _ => unif Y) p')
/-- The core: behind the guard, the game with no cuts follows the game with cuts until a cut comes late. -/
def Guarded : Prop := Each fun _ _ _ _ Φ ρ L K A => ρ.Ok → ∀ g,
  (((gameTwo Φ ρ L K A).via refuse).via (fixing g)).Below ((gameThree Φ ρ L K A).via (fixing g))
def FromThree : Prop := Each fun _ _ _ _ Φ ρ L K A => (gameThree Φ ρ L K A).Below (openParts ρ L K (guarded Φ A))
/-- On a random function of plain inputs, the game by parts is below the engine's network, but for the guesses. -/
def ToNetwork : Prop := ∀ (G : Setup) (α : Type) (K : Rest G α) (ρ : Rules G) (Γ : Suite G) (L : Limits) (B : Asker K.face Γ α) n q,
  G.Ok → ρ.Ok → Blind K → EngineWire.Asks B n q → let P := K.after ρ.lay
  (Env.random P.ν).Pr (aside (fun _ => unif _) (openParts ρ L P B)) ≤
    (Engine.Shared.game (naming L G) ρ P).chance (compileParts L B) + guesses Γ n q
end MoulinBlock.EngineWire.Apart
