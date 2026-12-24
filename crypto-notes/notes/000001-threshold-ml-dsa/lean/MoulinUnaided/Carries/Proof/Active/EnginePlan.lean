import MoulinUnaided.Carries.Statement.EngineApart
import MoulinUnaided.Proof.Active.EnginePlan
/-! # The plan of the proof for cut sides in the engine

The adversary with its layer of pads is one program in three games. In the first all streams come from one table. In the second
the common streams and the tests of cut sides are calls, and the other streams of cut sides and the pads are tables in the state.
The third is the game with no cuts, behind the guard. -/
noncomputable section
namespace MoulinUnaided.EngineWire.Apart
open Common Common.Channels Moulin.Engine Classical Finset Function
open MoulinUnaided.Engine (Rest)
open Suite (lookup)
variable {G : Setup} {α β : Type} {F : Face G} {Γ : Suite G} (Φ : Wider Γ) (ρ : Rules G) (L : Limits) (s : Crs G) (K : After F α)

/-! ## A move, with the primitives on streams left open -/
def bottomC : (x : (Op F ⊕ Prim Γ) ⊕ Small Γ) → Base K Γ → Prims K Γ (Asked F Γ x × Base K Γ)
  | .inl (.inl x), z => (fun r => (r.1.1, (r.1.2, r.2), z.2)) <$>
      ((ofCoins (partiesC ρ s x z.1.1)).serve K.around z.1.2).via fun y => .ask (.inl y) .ret
  | .inl (.inr (.toss x)), z => (fun r => (r.1.1, z.1, r.1.2, r.2)) <$>
      (Tosses.steps _ _ true x z.2.1).serve (fun c t => sample (Parts.byParts c t)) z.2.2
  | .inl (.inr x), z => .ask (.inr x) fun r => .ret (r, z)
  | .inr y, z => (fun r => (r.1, z.1, z.2.1, r.2)) <$> sample (Parts.byParts (.part y.1 y.2) z.2.2)
def coreC (x : Move F Γ ⊕ Small Γ) (z : Floor K Γ) : Prims K Γ (Asking F Γ x × Floor K Γ) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (wiring L s.W x z.1).serve (bottomC ρ s K) z.2

/-! ## The three games -/

def hostOneC : (x : Padded F Γ) → Floor K Γ × Named Γ × Sides G → One K Γ (x.Ans × Floor K Γ × Named Γ × Sides G)
  | .inl (.inl x), u => (fun r => (r.1.1, r.1.2, r.2)) <$> (coreC ρ L s K x u.1).serve (primOne K) u.2
  | .inl (.inr p), u => pure ((), u.1, u.2.1, u.2.2.more p)
  | .inr y, u => .ask (.inr y) fun r => .ret (r, u)
def gameOneC (A : Cutter F Γ α) : One K Γ Prop := play Φ K (fun y => .ask (.inl y) .ret) (fun s => hostOneC ρ L s K)
  (fun k => (.init K k, fun _ _ _ => default, .init)) (·.1.2.1.2) (¬ ·.2.2.late) A

def hostTwoC : (x : Padded F Γ) → StTwo K Γ → Probing K Γ (x.Ans × StTwo K Γ)
  | .inl (.inl x), u => (fun r => (r.1.1, u.1, r.1.2, r.2)) <$> (coreC ρ L s K x u.2.1).serve (primTwo K) u.2.2
  | .inl (.inr p), u => pure ((), u.1, u.2.1, u.2.2.1, u.2.2.2.1.more p, u.2.2.2.2)
  | .inr y, u => (fun r => (r.1, r.2, u.2)) <$> lookup u.1 y
def gameTwoC (A : Cutter F Γ α) : Probing K Γ Prop := play Φ K (fun y => .ask (.inl (.inl y)) .ret) (fun s => hostTwoC ρ L s K)
  (fun k => (fun _ => none, .init K k, fun _ _ _ => default, .init, fun _ => none)) (·.2.1.2.1.2) (¬ ·.2.2.2.1.late) A

def plainMoveC (x : Move F Γ ⊕ Small Γ) (u : Floor K Γ × Named Γ) : Open K Γ (Asking F Γ x × Floor K Γ × Named Γ) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (coreC ρ L s K x u.1).serve (primThree K) u.2
def hostThreeC : (x : Padded F Γ) → StThree K Γ → Open K Γ (x.Ans × StThree K Γ)
  | .inl x, u => (fun r => (r.1.1, u.1, r.1.2, r.2)) <$> (guard x u.2.1).serve (plainMoveC ρ L s K) u.2.2
  | .inr y, u => (fun r => (r.1, r.2, u.2)) <$> lookup u.1 y
def gameThreeC (A : Cutter F Γ α) : Open K Γ Prop := play Φ K (fun y => .ask (.inl y) .ret) (fun s => hostThreeC ρ L s K)
  (fun k => (fun _ => none, ⟨⊥, [], fun _ => none, fun _ => False⟩, .init K k, fun _ _ _ => default)) (·.2.2.1.2.1.2) (fun _ => True) A

/-! ## The steps -/
/-- Pads that are not counted as reads make fewer cuts late. -/
def ToOneC : Prop := Each fun _ _ _ _ Φ ρ L K A => (gameC Φ ρ L K A).Below (gameOneC Φ ρ L K A)
/-- One table is four tables. -/
def ToTwoC : Prop := Each fun _ _ _ _ Φ ρ L K A => (Env.random K.ν).Pr (aside (fun _ => unif _) (gameOneC Φ ρ L K A)) ≤
  (Env.random K.ν).Pr (aside (fun _ => unif _) (Prod.fst <$> (gameTwoC Φ ρ L K A).serve probe fun _ => none))
def FewTestsC : Prop := Each fun _ _ _ _ Φ ρ L K A => ∀ n q, Asks A n q → (gameTwoC Φ ρ L K A).Calls Sum.isRight (256 * n)
/-- The core: behind the guard, the game with no cuts follows the game with cuts until a cut comes late. -/
def GuardedC : Prop := Each fun _ _ _ _ Φ ρ L K A => ρ.Ok → ∀ g,
  (((gameTwoC Φ ρ L K A).via refuse).via (fixing g)).Below ((gameThreeC Φ ρ L K A).via (fixing g))
def FromThreeC : Prop := Each fun _ _ _ _ Φ ρ L K A => (gameThreeC Φ ρ L K A).Below (openPartsC ρ L K (guarded Φ A))
/-- On a random function of plain inputs, the game by parts is below the engine's network, but for the guesses. -/
def ToNetworkC : Prop := ∀ (G : Setup) (α : Type) (K : Rest G α) (ρ : Rules G) (Γ : Suite G) (L : Limits) (B : Asker K.face Γ α) n q,
  G.Ok → ρ.Ok → Blind K → EngineWire.Asks B n q → let P := K.after ρ.lay
  (Env.random P.ν).Pr (aside (fun _ => unif _) (openPartsC ρ L P B)) ≤
    (Engine.Shared.gameC (naming L G) ρ P).chance (compileParts L B) + guesses Γ n q
end MoulinUnaided.EngineWire.Apart
