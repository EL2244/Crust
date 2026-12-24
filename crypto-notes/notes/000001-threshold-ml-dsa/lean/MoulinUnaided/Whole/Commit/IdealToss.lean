import Common.Hops.Statement.Boxes
import Moulin.Engine.Reductions
/-! # Tosses from pieces and a random oracle G

This module defines the full protocol in which each toss is the value of G at a point: a name of the session, the
number of the toss, and the sum of the parties' pieces. G on these points is an ideal random oracle whose value is a
whole toss, and the CRS seed is drawn at the start of the game. An honest party's commitment shows nothing, so the
party draws its piece when it opens it. A corrupt party's commitment fixes its piece, which a `Reader` takes from the
party's entry in `aux` of the reply to round 1. Beyond the protocol, the adversary may call G directly. The layer
`plain` moves the adversary to the game with ideal tosses, and `Coined` bounds the distance between the two games. -/
open Common Common.Coin
noncomputable section
namespace Moulin.Engine
open Classical Finset
open _root_.Common (ofCoins Two Near)
open _root_.Common (Layer Game Gains Sends onBelow)
variable {G : Setup} {F : Face G} {α β : Type}

/-- A value of G. Tosses 1 to 3 read the first part, and toss 4 reads the second. -/
abbrev Val (G : Setup) := Coins G × Coin
/-- The digest on which the toss of `e` opens. It is `d.near` for toss 4, and `d` itself otherwise. -/
def Digest.under (d : Digest G) (e : Echo) : Digest G := if e = .four then d.near else d
/-- A point of G. It consists of the name of the session, the `Echo` that names the toss, and the sum of the pieces. -/
abbrev Point (_ : Setup) := Piece × Echo × Piece
structure Reader (G : Setup) where (name : Digest G → Piece) (bound : Echo → Party G → List ℕ → Piece) (piece : List ℕ → Piece)
variable (κ : Reader G)
def point (e : Echo) (d : Digest G) (x : Party G → Piece) : Point G := (κ.name d.near, e, ∑ j ∈ e.pieces d.1, x j)
def pledged (e : Echo) (d : Digest G) (j : Party G) : Piece := κ.bound e j (d.2.getLast?.elim [] (·.aux j))
/-- The pieces that honest parties have opened. Each piece is keyed by the party, the `Echo` of the toss and the digest. -/
abbrev Opened (G : Setup) := List ((Party G × Echo × Digest G) × Piece)
def spot (l : Opened G) (e : Echo) (d : Digest G) : Point G :=
  point κ e d fun i => if i ∈ G.C then pledged κ e d i else (l.lookup (i, e, d)).getD 0

/-- The adversary's calls. Each is either a move of the game, whose reply may carry the party's piece of a toss, or a call
of G at a point. -/
inductive Act (F : Face G) | move (x : Move F) | oracle (p : Point G)
abbrev Act.Reply : Act F → Type | .move x => x.Reply × Option Piece | .oracle _ => Val G
inductive Down (F : Face G)
  | move (x : Move F) | ask (p : Point G) | fix (e : Echo) (d : Digest G) (v : Val G)
  | pick (e : Echo) (d : Digest G) (f : Piece → Point G)
abbrev Down.Reply : Down F → Type | .move x => x.Reply | .ask _ => Val G | .fix .. => Unit | .pick .. => Piece
def opens (c : ℕ) (u : Opened G) : Coin.Prog (Down F) Down.Reply (Option Piece × Opened G) := do
  let seen : List (Party G × Digest G × Option Echo) ← Coin.call (Down.move .look)
  let some (j, d, some e) := seen[c]? | pure (none, u)
  let d := d.under e
  if j ∉ e.pieces d.1 ∨ (u.lookup (j, e, d)).isSome then pure (none, u) else
  let put (x : Piece) : Opened G := ((j, e, d), x) :: u
  (fun x : Piece => (some x, put x)) <$> if ∃ i ∈ e.pieces d.1 \ G.C, (put 0).lookup (i, e, d) = none then Coin.unif Piece
    else Coin.call (Down.pick e d fun x => spot κ (put x) e d)
def layer : (x : Act F) → Opened G → Coin.Prog (Down F) Down.Reply (x.Reply × Opened G)
  | .oracle p, u => (·, u) <$> Coin.call (Down.ask p)
  | .move (.coin ..), u => pure ((none, none), u)
  | .move (.reply c r held off), u => do
    let seen : List (Party G × Digest G × Option Echo) ← Coin.call (Down.move .look)
    let go : Coin.Prog (Down F) Down.Reply ((Seen G × Option Piece) × Opened G) := do
      let y : Seen G ← Coin.call (Down.move (.reply c r held off))
      (fun z => ((y, z.1), z.2)) <$> opens κ c u
    let some (j, d, some e) := seen[c]? | go
    let x (i : Party G) : Piece := κ.piece (r.aux i); let uses := e = .four ∨ j ∈ d.1.old
    if (∀ i ∈ e.pieces d.1 \ G.C, ∃ d' : Digest G, d'.held j = d.held j ∧ u.lookup (i, e, d'.under e) = some (x i)) ∧
        (uses → ∀ i ∈ e.pieces d.1 ∩ G.C, x i = pledged κ e d i) then
      if uses then do let v : Val G ← Coin.call (Down.ask (point κ e d x)); Coin.call (Down.fix e d v); go else go
    else (fun _ => ((none, none), u)) <$> Coin.call (Down.move (.audit c))
  | .move x, u => (fun y => ((y, none), u)) <$> Coin.call (Down.move x)

/-- Sets the toss of `e` on the digest `d` to the value `v`. Each tag with this echo and digest takes `v.1`. For toss 4,
the pair of `d.near` and `v.2` also joins `fours`. -/
def World.fix (w : World G) (e : Echo) (d : Digest G) (v : Val G) : World G := { w with
  tags := w.tags.map fun τ => if τ.echo = e ∧ τ.dg = d then { τ with coin := v.1 } else τ
  fours := if e = .four then (d.near, v.2) :: w.fours else w.fours }
variable (K : After F α) (ρ : Rules G)
/-- Runs the program `p` on the oracles of the game after the final check, beside calls of type `Q` below. Each call of
`p` goes to the right-hand side. -/
def After.beside {Q : Type} {R : Q → Type} (p : Common.Prog K.Z K.V β) : Common.Prog (Q ⊕ K.Z) (Two R K.V) β :=
  p.via fun z => Common.call (Sum.inr z)
def After.over {Q : Type} {R : Q → Type} (ask : Point G → Common.Prog (Q ⊕ K.Z) (Two R K.V) (Val G))
    (pick : (Piece → Point G) → Common.Prog (Q ⊕ K.Z) (Two R K.V) Piece) :
    Layer (F.I × Crs G) (Act.Reply (F := F)) α Unit R Bool where
  σ := Crs G × Opened G × World G × K.σ
  Z := K.Z
  V := K.V
  ν := K.ν
  first _ := K.beside do let s ← draws crs; let y ← K.init; pure ((y.1, s), s, [], ⟨[], [], [], []⟩, y.2)
  host x t := (fun r : (x.Reply × Opened G) × World G × K.σ => (r.1.1, t.1, r.1.2, r.2)) <$>
    (ofCoins (layer κ x t.2.1)).serve (fun
      | .move y, w => (fun r : (y.Reply × World G) × K.σ => (r.1.1, r.1.2, r.2)) <$>
        K.beside ((ofCoins (Engine.answer ρ t.1 (Engine.real ρ t.1) y w.1)).serve K.around w.2)
      | .ask p, w => (·, w) <$> ask p
      | .fix e d v, w => pure ((), w.1.fix e d v, w.2)
      | .pick _ _ f, w => (·, w) <$> pick f) t.2.2
  last a t := K.beside (K.last a t.2.2.2)
def oracle (G : Setup) : Game Unit (fun _ : Point G => Val G) Bool :=
  Hop.box (V := fun _ : Point G => Val G) (fun _ => Common.unif _) () (fun p u => (·, u) <$> Common.call p) fun _ => True
def After.whole (A : F.I × Crs G → Common.Prog (Act F) Act.Reply α) : ℝ := (oracle G).chance
  ((K.over κ ρ (fun p => Common.call (Sum.inl p)) fun _ => sample (Common.unif Piece)).run A)

/-- Takes from `v` the part that the toss of `e` reads, and takes the other part from `z`. -/
def Echo.mix (e : Echo) (v z : Val G) : Val G := if e = .four then (z.1, v.2) else (v.1, z.2)
def plain : Layer (F.I × Crs G) (Act.Reply (F := F)) α (F.I × Crs G) (Move.Reply (F := F)) α where
  σ := Opened G × (Point G → Option (Val G))
  Z := Point G
  V _ := Val G
  ν _ := Common.unif _
  first i := pure (i, [], fun _ => none)
  host x t := (fun r : (x.Reply × Opened G) × (Point G → Option (Val G)) => (r.1.1, r.1.2, r.2)) <$>
    (ofCoins (layer κ x t.1)).serve (fun
      | .move y, T => (·, T) <$> Common.call (Sum.inl y)
      | .ask p, T => (·, T) <$> (T p).elim (Common.call (Sum.inr p)) pure
      | .fix .., T => pure ((), T)
      | .pick e d f, T => do
        let x ← sample (Common.unif Piece)
        let v : Option (Val G) ← Common.call (Sum.inl (Move.coin e d))
        let z ← sample (Common.unif (Val G))
        pure (x, v.elim T fun v => Function.update T (f x) (some (e.mix v z)))) t.2
  last a _ := pure a

/-- Marks the moves that call an oracle of the game after the final check, as `o` marks them. No other move is marked. -/
def Move.isOra (o : F.Q → Bool) : Move F → Bool | .base x => o x | _ => false
/-- Marks the calls of oracles among the adversary's calls. A move counts when `Move.isOra o` marks it, and each call of G
counts. -/
def Act.isOra (o : F.Q → Bool) : Act F → Bool | .move x => x.isOra o | .oracle _ => true
def Coined : Prop := ∀ (G : Setup) (F : Face G) (α : Type) κ (K : After F α) (ρ : Rules G) (o : F.Q → Bool) A (v : Gains) M,
  G.Ok → ρ.Ok → K.IdealRules ρ.lay → K.ideal.Profile o (fun _ => false) (fun _ => 1) →
  v.Bounds (Act.isOra o) A → Sends (Act.isOra o) A M →
  Near (K.whole κ ρ A) ((K.real ρ).chance ((plain κ).run A)) (v.freshX 1 (M + 2) (4 * ρ.nb) (1 / 2 ^ 512))
    (v.freshE 1 (M + 2) (4 * ρ.nb) (1 / 2 ^ 512) + 16 * ρ.nb ^ 2 / 2 ^ 512)
def Passing : Prop := ∀ (G : Setup) (F : Face G) (α : Type) κ (o : F.Q → Bool),
  (∃ ans, (plain (F := F) (α := α) κ).Reads (Act.isOra o) (Move.isOra o) (·.2) ans (max · 1)) ∧
  (plain (F := F) (α := α) κ).Steps (Act.isOra o) (Sum.elim (Move.isOra o) fun _ => true) (fun _ => True) 1 ∧
  (plain (F := F) (α := α) κ).Steps (Act.isOra o) (onBelow (!Move.isOra o ·)) (fun _ => True) 4
end Moulin.Engine
