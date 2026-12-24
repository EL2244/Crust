import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Shared.Gauss.Hints.HintRing
import Moulin.Model.Window.Defs
import Moulin.Proof.Majority.Link.Lazy
import MoulinUnaided.Whole.Commit.Seed
/-! # Commitment keys from a random oracle, with covered committees and a toss 4 that the coordinator names
This module defines the protocol game in which the lattice commitment takes its keys from fixed constants or from a
random oracle at a CRS seed. It also defines the store of keys for the layer `CrsLayer.plain`, which moves the adversary to a game in which the coordinator names
toss 4. The oracle is ideal. It answers with uniform values at the inputs of toss 4 and at each seed, including the
empty seed. Key generation starts only on committees whose corrupt parties have places in a fixed set `D` and whose
first honest party has none. Resharing goes only to committees whose corrupt parties have places in `D`. Honest
parties other than the first honest party (i_0) may hold keys with trapdoors, and such keys do not hide. So the layer
sends no piece of toss 4 late and does not fix the oracle at the point of toss 4. Instead it moves the adversary to
the game in which the coordinator names toss 4. That game serves unforgeability and secrecy, but not consistency of
keys. -/
open Moulin.Engine Moulin.Engine.Maj Moulin.Engine.Maj.Com MoulinUnaided.Whole.SeedLayer
noncomputable section
namespace MoulinUnaided.Whole.KeyStore
open Classical Finset
open _root_.Common (ofCoins Two Near)
open _root_.Common (Layer Game Gains Sends Nothing onBelow)
open scoped ENNReal
variable {G : Setup} {F : Face G} {α β ι κ X : Type}

/-- The origin of a set of commitment keys. It is either the constants in one of two placements, where `new` selects the
placement for resharing, or the CRS seed `s` that opening `n` of toss 2 by a first honest party produced, counted from 0 over key generations and resharings. -/
inductive Source | fixed (new : Bool) | string (s : Piece) (n : ℕ)
/-- The commitment keys of a run. It holds the keys for each toss other than toss 4 and for the steps after the final check, with their
`source` and `name`, and the keys for toss 4. -/
structure Ring (G : Setup) (ι : Type) where (source : Source) (two : ComKeys G) (name : ι) (four : ComKeys G)
structure Book (G : Setup) (ι : Type) where
  (notes : Notes G) (rings : List (ℕ × Ring G ι)) (drawn : List (ℕ × Piece × Value)) (leads : ℕ) (moments : List ℕ)
  (totals : List (ℕ × Piece)) (gates : List (Option (ℕ × Piece × ℕ)))
def Book.empty : Book G ι := ⟨⟨[], [], []⟩, [], [], 0, [], [], []⟩
structure Moment (G : Setup) where
  (n : ℕ) (d : Maj.Digest G) (rest : Piece) (source : Source) (K : ComKey) (made : Value) (y : Piece × Bits)
inductive Tell (F : Face G) (ι X : Type)
  | move (x : Maj.Move (lower F ι X)) | ask (p : Point) | fix (d : Maj.Digest G) (g : Coin) | last (d : Maj.Digest G) (l : Opened G)
  | block (s : Option Piece) | ring (s : Source) | moment (m : Moment G)
abbrev Tell.Reply : Tell F ι X → Type
  | .move x => x.Reply | .ask _ => Coin | .block _ => Block | .ring _ => ComKeys G × ι | .moment _ => Piece × Bits | _ => Unit
abbrev Telling (F : Face G) (ι X : Type) := Common.Prog (Tell F ι X) Tell.Reply
def look : Telling F ι X (List (Party G × Maj.Digest G × Option Maj.Echo)) := Common.call (Tell.move .look)
def Book.rest (u : Book G ι) (d : Maj.Digest G) (j : Party G) : Piece := ∑ i ∈ (d.t.old \ G.C).erase j,
  ((d.past.getLast?.bind fun r => (r.nonces i).getLeft?).bind (u.drawn.lookup ·)).elim 0 (·.1)
def opens (c : ℕ) (u : Book G ι) : Telling F ι X (List ℕ × Book G ι) := do
  let some (j, d, some e) := (← look)[c]? | pure ([], u)
  let d := d.under e
  if j ∉ e.pieces d.t ∨ (u.notes.opened.lookup (j, e, d)).isSome then pure ([], u) else
  let some y := u.notes.kept.lookup (c, number e) | pure ([], u)
  let now := e = .two ∧ (honest d.t.old).head? = some j
  let y ← match u.rings.lookup c, u.drawn.lookup c with
    | some r, some x => if now then Common.call (Tell.moment ⟨u.moments.length, d, u.rest d j, r.source, r.two j, x.2, y⟩) else pure y
    | _, _ => pure y
  let u := { u with
    notes := { u.notes with kept := u.notes.kept.filter (·.1 ≠ (c, number e)), sent := ((j, e, d), Com.opening y) :: u.notes.sent }
    moments := if now then u.moments ++ [c] else u.moments }
  (fun _ => (Com.opening y, u)) <$> if e = .four ∧ ∀ i ∈ d.t.new \ G.C, (u.notes.opened.lookup (i, e, d)).isSome then
    Common.call (Tell.last d u.notes.opened) else pure ()
variable (D : Finset (Fin 256)) (name : Maj.Digest G → Piece) (gate : ℕ → ℕ) (nb : ℕ)
/-- Committee `ρ` is covered when each of its corrupt parties has a place in `D` under `new`. For key generation (`new`
false), its first honest party must also have a place outside `D`. -/
def Covered (new : Bool) (ρ : ℕ) : Prop := (∀ j ∈ G.on ρ ∩ G.C, place new j ∈ D) ∧
  (new = false → ∀ h ∈ (honest (G.on ρ)).head?, place false h ∉ D)
def Book.source (u : Book G ι) (j : Party G) (t : Moulin.Engine.Task G) : Option Source :=
  let held (home no : ℕ) := (u.gates[gate no]?.join.filter (·.1 = home)).map fun y => Source.string y.2.1 y.2.2
  match t.kind with
  | .make ρ => if Covered (G := G) D false ρ then some (.fixed false) else none
  | .batch _ home no _ => held home no
  | .hand P home no ρ => if Covered (G := G) D true ρ then (if j ∈ P then held home no else some (.fixed true)) else none
def layer (draw : Prop → Source → ℕ → ComKey → ComKey → PMF (Fin 2 → Pledge)) :
    (x : Act (upper F)) → Book G ι → Telling F ι X (Reply x × Book G ι)
  | .oracle p, u => (·, u) <$> Common.call (Tell.ask p)
  | .move (.base (.inr s)), u => (fun b => ((some b, []), u)) <$> Common.call (Tell.block s)
  | .move (.base (.inl x)), u => (fun y => ((y, []), u)) <$> Common.call (Tell.move (.base (x, none)))
  | .move (.coin _), u => pure ((none, []), u)
  | .move (.start j t), u => let leads := (honest t.old).head? = some j ∧ t.to.isSome
    if j ∈ G.C ∨ nb ≤ u.notes.made.length ∨ leads ∧ G.R ≤ u.leads then pure ((none, []), u) else do
    let some s := u.source D gate j t | pure ((none, []), u)
    let c := (← look).length
    let some y ← (Common.call (Tell.move (.start j t)) : Telling F ι X (Maj.Seen G)) | pure ((none, []), u)
    let two : ComKeys G × ι ← Common.call (Tell.ring s)
    let four : ComKeys G × ι ← Common.call (Tell.ring (.fixed (t.kind matches .hand ..)))
    let o ← Common.sample (draw leads s u.moments.length (two.1 j) (four.1 j))
    let m := own t j ((List.ofFn o).flatMap (·.2.1.list))
    pure ((some y, m), { u with
      notes := { u.notes with made := (c, m) :: u.notes.made
                              kept := .ofFn (fun e => ((c, e), (o e).1, (o e).2.2)) ++ u.notes.kept }
      rings := (c, ⟨s, two.1, two.2, four.1⟩) :: u.rings, drawn := (c, (o 0).1, (o 0).2.1) :: u.drawn
      leads := if leads then u.leads + 1 else u.leads })
  | .move (.reply c r q), u => do
    let go (u : Book G ι) : Telling F ι X ((Maj.Seen G × List ℕ) × Book G ι) := do
      let y : Maj.Seen G ← Common.call (Tell.move (.reply c r q))
      (fun z => ((y, z.1), z.2)) <$> opens c u
    let drop : Telling F ι X ((Maj.Seen G × List ℕ) × Book G ι) := (fun _ => ((none, []), u)) <$> Common.call (Tell.move (.audit c))
    let some (j, d, e) := (← look)[c]? | go u
    if d.past = [] ∧ u.notes.made.lookup c ≠ some (r.aux j) then drop else
    let some e := e | go u
    let some k := u.rings.lookup c | drop
    if u.notes.Passes (if e = .four then k.four else k.two) e d r then
      if e = .four then do
        let g : Coin ← Common.call (Tell.ask (name d.near, ∑ i ∈ d.t.new, piece (r.aux i)))
        Common.call (Tell.fix d g); go u
      else go (if e = .two then { u with totals := (c, ∑ i ∈ d.t.old, piece (r.aux i)) :: u.totals } else u)
    else drop
  | .move (.gate c l v), u => do
    let some (_, d, _) := (← look)[c]? | pure ((none, []), u)
    let some k := u.rings.lookup c | pure ((none, []), u)
    let y : Option F.T ← (Common.call (Tell.move (F := F) (.gate c l (v, k.name))) : Telling F ι X _)
    let made := d.t.to.bind fun ρ => (u.totals.lookup c).map fun s => (ρ, s, u.moments.idxOf c)
    pure ((y, []), if y.isSome then { u with gates := u.gates ++ [made] } else u)
  | .move (.audit c), u => (fun y => ((y, []), u)) <$> Common.call (Tell.move (.audit c))
  | .move .look, u => (fun y => ((y, []), u)) <$> look
def pledges (_ : Prop) (_ : Source) (_ : ℕ) (two four : ComKey) : PMF (Fin 2 → Pledge) :=
  (Common.unif (Fin 2 → Piece × Bits)).map fun o e => ((o e).1, com (![two, four] e) (digits (o e).1.val) (o e).2, (o e).2)

/-- The 256 places of the constants, viewed as the parties of a setup with `D` as its corrupt parties. -/
abbrev numbers : Setup := ⟨256, 0, 0, 0, 0, D, 0, 0, 0⟩
/-- Commitment keys for the 256 places, together with the trapdoors of those keys that have one. -/
abbrev Row := ComKeys (numbers univ) × Trap (numbers univ)
/-- Two rows of keys by place. The first row serves honest parties and the second row serves corrupt parties. -/
abbrev Rows := Row × Row
/-- Draws a pair of rows. The honest row is uniform, and `x` draws the corrupt row. -/
def rows (x : M Row) : M Rows := do pure (← comKeys 0, ← x)
/-- The keys and trapdoors for the parties of `G`. Each party reads at its place under `new`, taking the honest row if it
is honest and the corrupt row if it is corrupt. -/
def Rows.ring (r : Rows) (new : Bool) : ComKeys G × Trap G := let at' (j : Party G) := if j ∈ G.C then r.2 else r.1
  (fun j => (at' j).1 (place new j), fun j => (at' j).2 (place new j))
/-- A store of commitment keys. It holds the constants with their trapdoors, a pair of rows for each opening of toss 2 that `Source` numbers
below `G.R`, and a spare pair for committees that take no constants. -/
structure Store (G : Setup) where (fixed : ComKeys (numbers D) × Trap (numbers D)) (blocks : Fin G.R → Rows) (spare : Rows)
/-- Draws a store. The constants come from `a`. Each opening `i` gets a uniform honest row and a corrupt row from `b i`,
and the spare pair gets a uniform honest row and a corrupt row with trapdoors. -/
def store (a : M (ComKeys (numbers D) × Trap (numbers D))) (b : Fin G.R → M Row) : M (Store D G) := do
  pure ⟨← a, ← Common.each G.R fun i => rows (b i), ← rows (comKeys 256)⟩
/-- The names of the key sets in a store. These are the two placements of the constants and one entry for each opening of
toss 2 that `Source` numbers below `G.R`. -/
abbrev Slot (G : Setup) := Bool ⊕ Fin G.R
/-- The slot of the store that a source reads. A fixed source reads its placement of the constants. A CRS seed from
opening `n` reads slot `n`, or the first placement of the constants when `n` is not below `G.R`. -/
def Source.slot : Source → Slot G | fixed b => .inl b | string _ n => if h : n < G.R then .inr ⟨n, h⟩ else .inl false
variable {D}
/-- The keys and trapdoors that a slot of the store gives to the parties of `G`. Under the constants, a party whose
committee is covered reads the constant at its place, and every other party reads the spare rows. Slot `n` gives the
rows of opening `n`. -/
def Store.ring (k : Store D G) : Slot G → ComKeys G × Trap G
  | .inl b => let on (j : Party G) := Covered (G := G) D b (G.home j)
    (fun j => if on j then k.fixed.1 (place b j) else (k.spare.ring b).1 j,
      fun j => if on j then k.fixed.2 (place b j) else (k.spare.ring b).2 j)
  | .inr n => (k.blocks n).ring false
def Store.gap (k : Store D G) : ℝ≥0∞ := gaps k.fixed.1 + ∑ x, .ofReal (LatticeCommit.gap (k.spare.1.1 x)) +
  ∑ n, ∑ x, .ofReal (LatticeCommit.gap ((k.blocks n).1.1 x))
def Store.total (k : Store D G) (m : Moment G) : Piece := m.y.1 + m.rest +
  ∑ i ∈ m.d.t.old ∩ G.C, piece (LatticeCommit.read ((k.ring m.source.slot).2 i) (entry .two (m.d.past.getLast?.elim [] (·.aux i)))).list
def Store.block (k : Store D G) (m : Moment G) (b : Block) : Block := fun x =>
  if h : ∃ j ∈ m.d.t.new, place false j = x then cellsOf ((k.ring (Source.string 0 m.n).slot).1 h.choose) else b x
abbrev Written := (Option Piece → Option Block) × Bool
def Store.first (k : Store D G) : Written := (fun s => if s = none then some fun x => cellsOf (k.fixed.1 x) else none, false)
def Store.write (k : Store D G) (m : Moment G) (T : Written) : PMF Written := (Common.unif Block).map fun b =>
  (Function.update T.1 (some (k.total m)) (some (k.block m b)), T.2 || (T.1 (some (k.total m))).isSome)

abbrev Cell2 : Point ⊕ Option Piece → Type := Two (fun _ => Coin) fun _ => Block
def oracles (κ : Type) : Layer κ Cell2 Bool κ Nothing Bool where
  σ := Unit
  Z := Point ⊕ Option Piece
  V := Cell2
  ν := Common.laws (fun _ => Common.unif _) fun _ => Common.unif _
  first i := pure (i, ())
  host x u := (·, u) <$> Common.call (Sum.inr x)
  last b _ := pure b
variable (D) (K : Taking F α) (ρ : Maj.Rules G)
def layered (late : Bool) (n : ℕ) (k : κ → M (Option (Store D G))) : Layer F.I (Reply (F := upper F)) α κ Cell2 Bool where
  σ := Book G (ComKeys G) × Maj.World G × K.σ × Option (Store D G) × Written
  Z := K.Z
  V := K.V
  ν := K.ν
  first i := beside K do
    let s ← draws (k i); let y ← K.init
    pure (y.1.2, .empty, .empty, y.2, s, s.elim (fun _ => none, false) (·.first))
  host x t := (fun r : (Reply x × Book G (ComKeys G)) × Maj.World G × K.σ × Option (Store D G) × Written => (r.1.1, r.1.2, r.2)) <$>
    let read (s : Option Piece) (T : Written) : Common.Prog ((Point ⊕ Option Piece) ⊕ K.Z) (Two Cell2 K.V) Block :=
      (T.1 s).elim (Common.call (R := Two Cell2 K.V) (Sum.inl (Sum.inr s))) pure
    (layer (X := Unit) D name gate ρ.nb pledges x t.1).serve (fun
      | .move y, w => (fun r : (y.Reply × Maj.World G) × K.σ => (r.1.1, r.1.2, r.2, w.2.2)) <$>
        beside K ((ofCoins (paired ρ late y w.1)).serve K.around w.2.1)
      | .ask p, w => (·, w) <$> Common.call (R := Two Cell2 K.V) (Sum.inl (Sum.inl p))
      | .fix d g, w => pure ((), w.1.fix d g, w.2)
      | .last .., w => pure ((), w)
      | .block s, w => (·, w) <$> read s w.2.2.2
      | .ring (.fixed b), w => (fun y => ((y.keys b, y.keys b), w)) <$> read none w.2.2.2
      | .ring (.string s _), w => (fun y => ((y.keys false, y.keys false), w)) <$> read (some s) w.2.2.2
      | .moment m, w => match w.2.2.1 with
        | some s => if m.n < n then (fun T => (m.y, w.1, w.2.1, w.2.2.1, T)) <$> Common.sample (s.write m w.2.2.2) else pure (m.y, w)
        | none => pure (m.y, w)) t.2
  last a t := (· && !t.2.2.2.2.2) <$> beside K (K.last a t.2.2.1)
def text (late : Bool) (n : ℕ) (k : κ → M (Option (Store D G))) := (layered D name gate K ρ late n k).comp (oracles κ)
def entire (late : Bool) : Game F.I (Reply (F := upper F)) α := text D name gate K ρ late 0 fun _ => pure none

/-- Whether a slot suits task `t`. The constants suit only a key generation, and only in their first placement. Every
opening slot suits every task. -/
def Suits (t : Moulin.Engine.Task G) : Slot G → Prop
  | .inl b => b = false ∧ ∃ ρ, t.kind = .make ρ
  | .inr _ => True

/-- The store whose constants carry trapdoors at the places in `D`. Its corrupt rows carry trapdoors at openings below `n`, come from `x` at
opening `n`, and are uniform at later openings. -/
def upTo (n : ℕ) (x : M Row) : M (Store D G) :=
  store D (comKeys 256) fun i => if i.val < n then comKeys 256 else if i.val = n then x else comKeys 0
/-- The store whose constants at the places in `D` and whose corrupt rows at every opening are drawn with trapdoors. The honest rows stay
uniform. -/
def withTrapdoors : M (Store D G) := store D (comKeys 256) fun _ => comKeys 256
def Stored : Prop := ∀ (G : Setup) D, G.Ok → (∀ k ∈ (distM 0 (withTrapdoors (G := G) D)).support, ∀ i, Bound (k.ring i)) ∧
  (∀ (k : Store D G) n ρ, ∑ j ∈ G.on ρ \ G.C, .ofReal (gap ((k.ring (.inr n)).1 j)) ≤ k.gap) ∧
  (∀ (k : Store D G) ρ, ∀ h ∈ (honest (G.on ρ)).head?, .ofReal (gap ((k.ring (.inl false)).1 h)) ≤ k.gap) ∧
  Common.mean (distM 0 (withTrapdoors (G := G) D)) (·.gap) ≤ (G.R + 2) * 256 / 2 ^ 257
end MoulinUnaided.Whole.KeyStore
