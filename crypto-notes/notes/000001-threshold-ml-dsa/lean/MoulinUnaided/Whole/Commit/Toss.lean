import MoulinUnaided.Whole.Commit.IdealToss
import MoulinUnaided.Whole.Commit.Scheme
/-! # Real commitments on the pieces of the tosses

This module defines the whole protocol with real commitments on the parties' pieces of the tosses. A party draws four
pieces when it starts. It lists the commitments of its own tosses in round 1 and opens each piece later. The module
states no claim. The call `Tell.last` reports that all honest pieces of a toss are open, and the game answers it
with no effect.
The commitments are real, everything else stays ideal, and `name`
is any function. Beyond the protocol, the adversary gets three things. First, the test of form (C3) on a listed
commitment or opening waits for the test of an opening (C5). Second, no test of form covers the length of an entry.
Third, no test of form covers the entry that a corrupt party lists for toss 1 when a new party reads it, or the entry
of a party that has no piece of the toss. -/
open _root_.Common Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.LatticeCommit
open Classical Finset
open _root_.Common (ofCoins Two Near)
open _root_.Common (Layer Game Gains Sends Nothing onBelow)
variable {G : Setup} {F : Face G} {α β ι : Type}

/-- The place of the toss of echo `e` among a party's four commitments. Tosses 1, 2 and 4 take places 0, 1 and 3, and
every other echo, including the echo of the final check, takes place 2. -/
def number : Echo → Fin 4 | .one => 0 | .two => 1 | .four => 3 | _ => 2
/-- The commitment for the toss of `e` in a party's entry `l` of round 1 is the block of 1792 numbers at place `number e`.
The commitment at place 3 is read as the last 1792 numbers of `l`. -/
def entry (e : Echo) (l : List ℕ) : List ℕ := (l.drop (if number e = 3 then l.length - 1792 else 1792 * number e)).take 1792
/-- Of the four commitments in `l`, these are the ones for the tosses in which party `j` holds a piece in task `t`. The
result is the first three commitments if `j` is an old party, followed by the last one if `j` is a new party. -/
def own (t : Moulin.Engine.Task G) (j : Party G) (l : List ℕ) : List ℕ :=
  (if j ∈ t.old then l.take 5376 else []) ++ if j ∈ t.new then l.drop 5376 else []
/-- A piece of a toss, its commitment, and the randomness of that commitment. -/
abbrev Pledge := Piece × Value × Bits
def pledges (K : ComKey) : PMF (Fin 4 → Pledge) := (unif (Fin 4 → Piece × Bits)).map fun o e =>
  ((o e).1, com K (digits (o e).1.val) (o e).2, (o e).2)
/-- The opening of a piece is the digits of the piece followed by the randomness of its commitment. -/
def opening (y : Piece × Bits) : List ℕ := (digits y.1.val).list ++ y.2.list
/-- The state of the layer holds three lists. They record each run's entry of round 1, the pieces that have not yet opened
by run and place, and the openings that were sent, indexed by party, echo and digest. -/
structure Notes (G : Setup) where
  (made : List (ℕ × List ℕ)) (kept : List ((ℕ × Fin 4) × Piece × Bits)) (sent : List ((Party G × Echo × Digest G) × List ℕ))
/-- The openings sent so far, each reduced to the piece that it opens. -/
def Notes.opened (u : Notes G) : Opened G := u.sent.map fun y => (y.1, piece y.2)
/-- The reply to an action. A move's reply comes with the party's commitments or opening, or an empty list if it sends
none, and an oracle call returns a value. -/
abbrev Reply : Act F → Type | .move x => x.Reply × List ℕ | .oracle _ => Val G
inductive Tell (F : Face G)
  | move (x : Move F) | ask (p : Point G) | fix (e : Echo) (d : Digest G) (v : Val G)
  | last (e : Echo) (d : Digest G) (l : Opened G)
abbrev Tell.Reply : Tell F → Type | .move x => x.Reply | .ask _ => Val G | _ => Unit
abbrev Telling (F : Face G) := Prog (Tell F) Tell.Reply
def look : Telling F (List (Party G × Digest G × Option Echo)) := call (Tell.move .look)
def opens (c : ℕ) (u : Notes G) : Telling F (List ℕ × Notes G) := do
  let some (j, d, some e) := (← look)[c]? | pure ([], u)
  let d := d.under e
  if j ∉ e.pieces d.1 ∨ (u.opened.lookup (j, e, d)).isSome then pure ([], u) else
  let y ← (u.kept.lookup (c, number e)).elim (sample (unif _)) pure
  let u := { u with kept := u.kept.filter (·.1 ≠ (c, number e)), sent := ((j, e, d), opening y) :: u.sent }
  (fun _ => (opening y, u)) <$> if ∃ i ∈ e.pieces d.1 \ G.C, u.opened.lookup (i, e, d) = none then pure ()
    else call (Tell.last e d u.opened)
variable (name : Digest G → Piece) (nb : ℕ) (K : ComKeys G)
/-- These are the tests that party `j` makes on the openings in `r` for the toss of `e` under its digest `d`. The test of
echoes (C4) requires that each honest party's opening equal one that the party sent under a digest that agrees with
`d` on what `j` holds. When `j` uses the toss, either because `e` is toss 4 or because `j` is an old party, the test
of an opening (C5) also requires that each opening consist of digits that open, under the party's key in `K`, its
commitment in the last entry of `d`. -/
def Notes.Passes (u : Notes G) (j : Party G) (e : Echo) (d : Digest G) (r : Common G) : Prop :=
  (∀ i ∈ e.pieces d.1 \ G.C, ∃ d' : Digest G, d'.held j = d.held j ∧ u.sent.lookup (i, e, d'.under e) = some (r.aux i)) ∧
  ((e = .four ∨ j ∈ d.1.old) → ∀ i ∈ e.pieces d.1, ∃ x : Digits, (r.aux i).take 256 = x.list ∧
    Opens (K i) (entry e (d.2.getLast?.elim [] (·.aux i))) x ((r.aux i).drop 256))
def layer (draw : Party G → PMF (Fin 4 → Pledge)) : (x : Act F) → Notes G → Telling F (Reply x × Notes G)
  | .oracle p, u => (·, u) <$> call (Tell.ask p)
  | .move (.coin ..), u => pure ((none, []), u)
  | .move (.start j t), u => if j ∈ G.C ∨ nb ≤ u.made.length then pure ((none, []), u) else do
    let c := (← look).length
    let some y ← (call (Tell.move (.start j t)) : Telling F (Seen G)) | pure ((none, []), u)
    let o ← sample (draw j)
    let m := own t j ((List.ofFn o).flatMap (·.2.1.list))
    pure ((some y, m), { u with made := (c, m) :: u.made, kept := .ofFn (fun e => ((c, e), (o e).1, (o e).2.2)) ++ u.kept })
  | .move (.reply c r held off), u => do
    let go : Telling F ((Seen G × List ℕ) × Notes G) := do
      let y : Seen G ← call (Tell.move (.reply c r held off))
      (fun z => ((y, z.1), z.2)) <$> opens c u
    let drop : Telling F ((Seen G × List ℕ) × Notes G) := (fun _ => ((none, []), u)) <$> call (Tell.move (.audit c))
    let some (j, d, e) := (← look)[c]? | go
    if d.2 = [] ∧ u.made.lookup c ≠ some (r.aux j) then drop else
    let some e := e | go
    if u.Passes K j e d r then
      if e = .four ∨ j ∈ d.1.old then do
        let v : Val G ← call (Tell.ask (name d.near, e, ∑ i ∈ e.pieces d.1, piece (r.aux i)))
        call (Tell.fix e d v); go
      else go
    else drop
  | .move x, u => (fun y => ((y, []), u)) <$> call (Tell.move x)

variable (V : Keyed F α) (ρ : Rules G)
def Keyed.over (k : ι → M (ComKeys G × Trap G)) :
    Layer ((ComKeys G × F.I) × Crs G) (Reply (F := face F)) α ι (fun _ : Point G => Val G) Bool where
  σ := (Crs G × ComKeys G) × Notes G × World G × V.K.σ
  Z := V.K.Z
  V := V.K.V
  ν := V.K.ν
  first i := V.K.beside do
    let s ← draws crs; let y ← (V.on (k i)).init
    pure (((y.1.1.1, y.1.2), s), (s, y.1.1.1), ⟨[], [], []⟩, ⟨[], [], [], []⟩, y.2)
  host x t := (fun r : (Reply x × Notes G) × World G × V.K.σ => (r.1.1, t.1, r.1.2, r.2)) <$>
    (layer name ρ.nb t.1.2 (fun j => pledges (t.1.2 j)) x t.2.1).serve (fun
      | .move y, w => (fun r : (y.Reply × World G) × V.K.σ => (r.1.1, r.1.2, r.2)) <$>
        V.K.beside ((ofCoins (answer ρ t.1.1 (real ρ t.1.1) y w.1)).serve (V.on (pure 0)).around w.2)
      | .ask p, w => (·, w) <$> call (Sum.inl p)
      | .fix e d v, w => pure ((), w.1.fix e d v, w.2)
      | .last .., w => pure ((), w)) t.2.2
  last a t := V.K.beside (V.K.last a t.2.2.2)
def coins (G : Setup) (ι : Type) : Layer ι (fun _ : Point G => Val G) Bool ι Nothing Bool where
  σ := Unit
  Z := Point G
  V _ := Val G
  ν _ := unif _
  first i := pure (i, ())
  host p u := (·, u) <$> call (Sum.inr p)
  last b _ := pure b
def Keyed.text (k : ι → M (ComKeys G × Trap G)) := (V.over name ρ k).comp (coins G ι)
def Keyed.whole : Game ((ComKeys G × F.I) × Crs G) (Reply (F := face F)) α := V.text name ρ fun _ => comKeys 0

def reader (s : Trap G) : Reader G := ⟨name, fun e j l => piece (read (s j) (entry e l)).list, piece⟩

end MoulinUnaided.Whole.LatticeCommit
