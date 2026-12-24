import SeedEngine.Proof.Game.Front
/-! Worlds of parties that share a world of values, and what a complete view gives. -/
noncomputable section
namespace SeedEngine.Proof.Game
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}

/-- The worlds `D j` of the holders in `S` share the values `W`, lasting wires aside. -/
structure Spread (P : G.Program) (W : G.World) (D : G.H → G.World) (S : Set G.H) : Prop where
  values : P.Values W.toHand
  t : ∀ j ∈ S, ∀ U : G.Sets, j ∉ U.1 → (D j).t U = W.t U ∧ (D j).side U = W.side U
  vals : ∀ j ∈ S, ∀ s c, j ∈ P.knows s c → (D j).vals s c = W.vals s c
  car : ∀ s c a, P.reads s c = some a →
    (G.kind s).pts.Shares ((G.kind s).slot a.slot) S G.f (fun j => (D j).car s c) (W.car s c)

/-- They share the lasting wires too. -/
def Lasts (P : G.Program) (W : G.World) (D : G.H → G.World) (S : Set G.H) : Prop := ∀ s l, P.needs s l →
  (G.kind s).pts.Shares ((G.kind s).slot (G.lasSlot s l)) S G.f (fun j => (D j).las s l) (W.las s l)

/-- The coins of the tree that a place reads on a view that holds its round. -/
def coinsOf (P : G.Program) (v : G.Seen) : G.Spot → ℕ → G.K.Λ
  | .part j _ => (v.step (P.tied + 4)).z j
  | _ => 0

/-- What the simulator holds on a whole view on which Verdict is complete, against the values `W` and private values `x`. -/
structure Whole (P : G.Program) (N : G.Matching) (W : G.World) (x : G.H → G.Priv) (T : G.Track) (t : G.Table) (v : G.View)
    (sums : G.Replies) : Prop where
  len : v.len = P.last
  spread : Spread P W (T.world t v.rid 0) G.plus.1
  allowed : ∀ j ∈ P.targets, j ∉ G.corrupt → P.allowed j (x j)
  record : ∀ y, P.Recorded y → ¬ P.IsLoose y → T.value y = actual P W x v.seen (coinsOf P v.seen y) y
  stands : ∀ y j, P.when y ≠ 0 → P.owner y = some j → j ∉ G.corrupt → (∀ p a, y = .prog p → P.role p ≠ .note j a) →
    P.reply v.seen y = actual P W x v.seen (coinsOf P v.seen y) y
  gaps : P.Linked → T.gaps N P t v sums = P.gap W.toHand (P.replies v.seen)
  doom : T.doomed → ∃ p, P.Checked p ∧ P.replies v.seen p ≠ P.truth W.toHand x (P.replies v.seen) p

end SeedEngine.Proof.Game
