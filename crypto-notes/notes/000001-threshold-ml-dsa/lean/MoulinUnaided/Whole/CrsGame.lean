import MoulinUnaided.Whole.Crs
/-! # Commitment keys and escrow matrices from the CRS seed, on any committee

This module defines a game in which each run reads its commitment keys and the engine's escrow matrices from a source.
The source is either a CRS seed or a fixed source. The game fixes no set of committees, so each resharing may start
toward any committee. With `strict` unset, each key generation may start on any committee. With `strict` set, key
generation starts only on committees that `early` accepts, and a start from a stored share also needs `whole` to hold
for the share's index. The engine layer runs over the game's oracles. The game `entire` has no store and bound zero,
so G is set at no moment and the store's flag stays unset. The list of moments is still kept in the state
and is still passed to `draw`. -/
open _root_.Common Moulin.Engine MoulinUnaided.Engine.Shared
noncomputable section
namespace MoulinUnaided.Whole.CrsLayer.Any
open Classical Finset
open _root_.Common (ofCoins Two Near)
open _root_.Common (Layer Game Gains Sends Nothing onBelow)
open MoulinUnaided.Whole.LatticeCommit (ComKey ComKeys Trap Value Bits Pledge Notes Reply entry com piece reader comKeys challenged p)
open MoulinUnaided.Whole.SeedLayer (Cells keyOf cellsOf place relabel lower Taking pulled Narrow)
open MoulinUnaided.Whole.KeyStore (Source Ring Covered numbers Store store upTo Suits)
variable {G : Setup} {F : Face G} {α β ι κ X : Type}

variable (strict : Bool) (name : Digest G → Piece) (gate : ℕ → ℕ) (whole early : ℕ → Prop) (nb : ℕ)
/-- Gives the source of a run's keys, or none if the start is not taken. Key generation on committee `ρ` uses a fixed
source. With `strict` set, it also requires `early ρ`. Other runs look up the entry that the final check stored at
place `gate no`. They take it only if the committee in that entry is `home`. With `strict` set, they also require
`whole no`. The source is then the CRS seed of that stored share, together with the number of the moment at which the first honest party opened toss 2 in the run that wrote it. -/
def source (u : Book G ι) (t : Moulin.Engine.Task G) : Option Source := match t.kind with
  | .make ρ => if strict → early ρ then some (.fixed false) else none
  | .batch _ home no _ | .hand _ home no _ =>
    ((u.gates[gate no]?.join.filter (·.1 = home)).filter fun _ => strict → whole no).map fun y => Source.string y.2.1 y.2.2
/-- Runs the engine's steps for the adversary and keeps the book of runs. A start is skipped if the party is corrupt, if
`nb` runs exist, or if `source` gives none. A key generation or resharing run of a first honest party (i_0) is also skipped once `G.R` such runs have started on
all committees together. For an honest party, `draw` gives its
pieces under its two commitment keys. It also reads whether the party is i_0, whether the run is key generation or
resharing, the source of the keys and the count of moments; a run that fails a test is dropped. -/
def layer (draw : Prop → Prop → Source → ℕ → ComKey → ComKey → PMF (Fin 4 → Pledge)) :
    (x : Act (upper F)) → Book G ι → Telling F ι X (Reply x × Book G ι)
  | .oracle p, u => (·, u) <$> call (Tell.ask p)
  | .move (.base (.inr s)), u => (fun b => ((some b, []), u)) <$> call (Tell.block s)
  | .move (.base (.inl x)), u => (fun y => ((y, []), u)) <$> call (Tell.move (.base (x, none)))
  | .move (.coin ..), u => pure ((none, []), u)
  | .move (.start j t), u => let leads := (honest t.old).head? = some j ∧ t.to.isSome
    if j ∈ G.C ∨ nb ≤ u.notes.made.length ∨ leads ∧ G.R ≤ u.leads then pure ((none, []), u) else do
    let some s := source strict gate whole early u t | pure ((none, []), u)
    let c := (← look).length
    let some y ← (call (Tell.start j (t.at (match s with | .string _ n => n | _ => 0)) s) : Telling F ι X (Seen G)) |
      pure ((none, []), u)
    let two : ComKeys G × ι ← call (Tell.ring s)
    let four : ComKeys G × ι ← call (Tell.ring (.fixed (t.kind matches .hand ..)))
    let o ← sample (draw ((honest t.old).head? = some j) t.to.isSome s u.moments.length (two.1 j) (four.1 j))
    let m := LatticeCommit.own t j ((List.ofFn o).flatMap (·.2.1.list))
    pure ((some y, m), { u with
      notes := { u.notes with made := (c, m) :: u.notes.made
                              kept := .ofFn (fun e => ((c, e), (o e).1, (o e).2.2)) ++ u.notes.kept }
      rings := (c, ⟨s, two.1, two.2, four.1⟩) :: u.rings, drawn := (c, fun e => ((o e).1, (o e).2.1)) :: u.drawn
      leads := if leads then u.leads + 1 else u.leads })
  | .move (.reply c r held off), u => do
    let go (u : Book G ι) : Telling F ι X ((Seen G × List ℕ) × Book G ι) := do
      let y : Seen G ← call (Tell.move (.reply c r held off))
      (fun z => ((y, z.1), z.2)) <$> opens c u
    let drop : Telling F ι X ((Seen G × List ℕ) × Book G ι) := (fun _ => ((none, []), u)) <$> call (Tell.move (.audit c))
    let some (j, d, e) := (← look)[c]? | go u
    if d.2 = [] ∧ u.notes.made.lookup c ≠ some (r.aux j) then drop else
    let some e := e | go u
    let some k := u.rings.lookup c | drop
    if u.notes.Passes (if e = .four then k.four else k.two) j e d r then
      if e = .four ∨ j ∈ d.1.old then do
        let s := ∑ i ∈ e.pieces d.1, piece (r.aux i)
        let v : Val G ← call (Tell.ask (name d.near, e, s))
        call (Tell.fix e d v); go (if e = .two then { u with totals := (c, s) :: u.totals } else u)
      else go u
    else drop
  | .move (.pass c v), u => do
    let some (_, d, _) := (← look)[c]? | pure ((none, []), u)
    let some k := u.rings.lookup c | pure ((none, []), u)
    let y : Option F.T ← (call (Tell.move (F := F) (.pass c (v, k.name))) : Telling F ι X _)
    let made := d.1.to.bind fun ρ => (u.totals.lookup c).map fun s => (ρ, s, u.moments.idxOf c)
    pure ((y, []), if y.isSome then { u with gates := u.gates ++ [made] } else u)
  | .move (.audit c), u => (fun y => ((y, []), u)) <$> call (Tell.move (.audit c))
  | .move .look, u => (fun y => ((y.map fun z => (z.1, z.2.1.back, z.2.2), []), u)) <$> look
variable (K : Taking F α) (ρ : Rules G)
/-- Gives the engine's steps and the game after the final check, with keys and matrices read from G. If `k` gives a
store, the constants come from that store and G is set at each moment with a number below `n`. The game then outputs false when the
store's flag is set. -/
def layered (n : ℕ) (k : κ → M (Option (Supply ∅ G))) : Layer F.I (Reply (F := upper F)) α κ (Cell2 G) Bool where
  σ := Book G (ComKeys G) × World G × K.σ × Option (Supply ∅ G) × Written
  Z := K.Z
  V := K.V
  ν := K.ν
  first i := K.beside do
    let s ← draws (k i); let y ← K.init
    pure (y.1.2, .empty, ⟨[], [], [], []⟩, y.2, s, s.elim (fun _ => none, false) (·.first))
  host x t := (fun r : (Reply x × Book G (ComKeys G)) × World G × K.σ × Option (Supply ∅ G) × Written => (r.1.1, r.1.2, r.2)) <$>
    let read (s : Option Piece) (T : Written) : Prog ((Point G ⊕ Option Piece) ⊕ K.Z) (Two (Cell2 G) K.V) Block :=
      (T.1 s).elim (call (R := Two (Cell2 G) K.V) (Sum.inl (Sum.inr s))) pure
    let step (s : Crs G) (y : Move (lower F (ComKeys G) Unit)) (w : World G × K.σ × Option (Supply ∅ G) × Written) :=
      (fun r : (y.Reply × World G) × K.σ => (r.1.1, r.1.2, r.2, w.2.2)) <$>
        K.beside ((ofCoins (Engine.Shared.answer ρ (fun _ => s) (Engine.Shared.real ρ) y w.1)).serve K.around w.2.1)
    (layer (X := Unit) strict name gate whole early ρ.nb pledges x t.1).serve (fun
      | .move y, w => step noStr y w
      | .start j t s, w => do
        let c ← read none w.2.2.2
        let b ← match s with | .fixed _ => pure c | .string s _ => read (some s) w.2.2.2
        step (c.str b) (.start j t) w
      | .ask p, w => (·, w) <$> call (R := Two (Cell2 G) K.V) (Sum.inl (Sum.inl p))
      | .fix e d v, w => pure ((), w.1.fix e d v, w.2)
      | .last .., w => pure ((), w)
      | .block s, w => (·, w) <$> read s w.2.2.2
      | .ring (.fixed b), w => (fun y => ((y.keys b, y.keys b), w)) <$> read none w.2.2.2
      | .ring (.string s _), w => (fun y => ((y.keys false, y.keys false), w)) <$> read (some s) w.2.2.2
      | .lead m, w => match w.2.2.1 with
        | some s => if m.Keys ∧ m.n < n then (fun T => (m.y, w.1, w.2.1, w.2.2.1, T)) <$> sample (s.write m w.2.2.2) else pure (m.y, w)
        | none => pure (m.y, w)) t.2
  last a t := (· && !t.2.2.2.2.2) <$> K.beside (K.last a t.2.2.1)
/-- Composes the engine layer with the game's oracles, for the bound `n` and the store from `k`. -/
def text (n : ℕ) (k : κ → M (Option (Supply ∅ G))) := (layered strict name gate whole early K ρ n k).comp (oracles G κ)
/-- Defines the whole protocol game: the engine layer over the oracles, with no store and bound zero. -/
def entire : Game F.I (Reply (F := upper F)) α := text strict name gate whole early K ρ 0 fun _ => pure none

end MoulinUnaided.Whole.CrsLayer.Any
