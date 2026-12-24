import Graupel.Keygen.Links.Statement.Wire
/-! # From real messages to the game with ideal channels

The simulator runs an adversary on real messages in the game of Whole.Statement.Game. It keeps the public part of each honest
party and tests each reply as the party would. Tags and sealed points between honest parties are uniform, and a tag passes if it
was made. An honest commitment is uniform, and G is set to fit it at the opening. At a corrupt party G reads its pad from a
table of the first 64 bytes, so that a commitment has one value, which the simulator reads from this table. -/
noncomputable section
namespace Graupel.Keygen.Links
open Classical Finset Function Common Common.Threshold Whole
open MoulinUnaided (Bits shareBits)
open Channels.Suite (lookup)
variable (Λ : Tools) (T N : ℕ) (C : Finset Party)

/-- The named keys, the tags that were made, the table of G at honest parties, its two tables at corrupt parties, the sealed points
between honest parties, and the names of keys and the history on which each party padded in each round. -/
structure Tables where
  (names : Party → Party → Λ.KeyName) (keys : Party → Party → Key) (tags : Λ.Paired Λ.Name Λ.Hist → Option Key)
  (com : Digest × Party × Digest → Option Vow) (prints : Digest × Party × Digest → Option Digest) (pads : Digest × Party × Digest → Option Bits)
  (sealed : Party → Party → Point) (said : ℕ → Party → Option ((Party → Λ.KeyName) × Λ.Hist))
variable {Λ}
namespace Tables
variable (t : Tables Λ) {Q : Type} {R : Q → Type}
/-- The stream of honest i with corrupt c, and the part of a zero-share that comes from it. -/
def known (i c : Party) (x : Input Λ.Name Λ.Hist) : Lines := Λ.pair (t.keys i c) (Λ.hashed x)
def side (i : Party) (ι : ℕ) (h : Λ.Hist) (c : Party) : Padded := signed i c (t.known i c (min i c, max i c, .pad ι h)).1
def sides (i : Party) (ι : ℕ) (h : Λ.Hist) : Padded := ∑ c ∈ C with Peer N i c, t.side i ι h c
/-- Tags, tests and G. A test on the commitment of a corrupt party fixes its pad. -/
def answer : (x : Prim Λ) → Tables Λ → Prog Q R (x.Ans × Tables Λ)
  | .tag i j e h, t => if j ∈ C then pure ((t.known i j (i, j, .tag e h)).2.2, t) else
      (fun r => (r.1, { t with tags := r.2 })) <$> lookup t.tags ((t.names i j, min i j, max i j), i, j, .tag e h)
  | .test i j e h y, t => if j ∈ C then ((t.known i j (j, i, .tag e h)).2.2 = y, ·) <$> match e with
      | .vow c => (fun r => { t with pads := r.2 }) <$> lookup t.pads (Λ.sid h.1, j, c.1)
      | _ => pure t
    else pure (t.tags ((t.names i j, min i j, max i j), j, i, .tag e h) = some y, t)
  | .G x, t => if x.2.1 ∈ C then do
      let a ← lookup t.prints x; let b ← lookup t.pads (x.1, x.2.1, a.1)
      pure ((a.1, b.1), { t with prints := a.2, pads := b.2 })
    else (fun r => (r.1, { t with com := r.2 })) <$> lookup t.com x
  | .link i names keys, t => pure ((), { t with names := update t.names i names, keys := update t.keys i keys })
  | .pad .., t | .point .., t | .encrypt .., t | .decrypt .., t | .stored .., t | .masks .., t | .errors .., t | .coinKey .., t
  | .vow .., t | .reveal _, t => pure (0, t)
/-- An honest party padded earlier in round ι under another key or on another history. -/
def Split (i : Party) (ι : ℕ) (h : Λ.Hist) : Prop := ∃ j ∈ (honest N C).erase i, ∃ y ∈ t.said ι j, (y.1 i, y.2) ≠ (t.names i j, h)
/-- The reply to the ideal game for party b, which holds the new history. The values that it names are the streams and keys of pairs
with a corrupt party, all that is added to the points of honest dealers, the committed values with the pads that they cancel, and
the name of the group key. -/
def told (seats : Party → Seat Λ) (b : Seat Λ) : Part → Reply := let i := b.me; let h := b.dealt
  Part.reply (fun c => (t.known i c (i, c, .point h.1 h)).2.1)
    (∑ j with j.val < T ∧ j ≠ i, if i ∈ follows T N j then (if j ∈ C then (t.known i j (j, i, .point h.1 h)).2.1 else 0)
      else b.sealed j - if j ∈ C then (t.known i j (j, i, .encrypt h.1 h)).2.1 else t.sealed j i)
    (fun c => if c ∈ C ∧ c.val < N then (partialInv shareBits ((b.vows c).2 - (t.pads (Λ.sid h.1, c, (b.vows c).1)).getD 0)).getD 0 +
      ∑ j ∈ honest N C, (t.side j 31 (b.hist.1, b.hist.2.tail) c).2.2.2 else 0)
    b.group fun p => let j := if p.1 ∈ C then p.2 else p.1; let c := if p.1 ∈ C then p.1 else p.2
      (t.known j c (p.1, p.2, .stored (seats j).hist.1)).2.2
end Tables

variable {E : Evaluator} (F : Primitives E)
/-- Programs that move in the ideal game. -/
abbrev Moves := Prog (Whole.Call T N F ⊕ Names) (Tamper.Named (Whole.Call.Ans T N F) Names)
/-- Runs channel code on the tables, with the oracles of the ideal game. -/
def running {β : Type} (p : Steps Λ β) (t : Tables Λ) : Moves T N F (β × Tables Λ) := p.serve (fun
  | .inl (.inl z), t => .ask (.inl (.inl (.oracle z))) fun r => .ret (r, t)
  | .inl (.inr z), t => .ask (.inl (.inr (.inl z))) fun r => .ret (r, t)
  | .inr x, t => Tables.answer C x t) t
/-- The real message of party b in round ι, from its message m in the ideal game. -/
def dress (b : Seat Λ) (ι : ℕ) (m : Whole.Message) (t : Tables Λ) : Moves T N F (Message × Seat Λ × Tables Λ) :=
  let b := { b with round := ι }; let i := b.me; let h := b.hist
  let tagged (e : Echoed) (y : Message) (b : Seat Λ) (t : Tables Λ) :=
    (fun r => ({ y with tags := r.1 }, b, r.2)) <$> running T N C F (b.tagsTo N e) t
  match ι with
  | 24 => let sealed (j : Party) := if i.val < T ∧ Peer N i j ∧ j ∉ follows T N i then
        if j ∈ C then m.points j + (t.known i j (i, j, .encrypt h.1 h)).2.1 else t.sealed i j else 0
    pure ({ rows := m.rows, sealed }, b, t)
  | 30 => do let c ← sample (unif Vow); tagged (.vow c) { vow := c } { b with vow := c } t
  | 31 => do
    let r ← sample (unif Digest); let x := shareBits (m.padded + t.sides N C i 31 (h.1, h.2.tail)).2.2.2
    tagged (.opening r) { opening := r } { b with opening := r } { t with com := update t.com (Λ.sid h.1, i, r) (b.vow.1, b.vow.2 - x) }
  | _ => do
    let u ← if t.Split N C i ι h then sample (unif Padded) else pure 0
    let y : Message := { padded := used ι (m.padded + u + t.sides N C i ι h), shown := m.shown, list := m.list }
    let t := { t with said := update t.said ι (update (t.said ι) i (t.names i, h)) }
    if ι = 28 then tagged .weights y b t else pure (y, b, t)
variable (Λ) in
/-- Whether the shares are named, the public part of each party, and the tables. -/
abbrev Desk := Bool × (Party → Seat Λ) × Tables Λ
/-- One order to party i. -/
def relay (i : Party) (o : Order Λ) (s : Party → Seat Λ) (t : Tables Λ) : Moves T N F (Option Message × Seat Λ × Tables Λ) :=
  let b := s i; let send (r : Reply) : Moves T N F (Option Whole.Message) := .ask (.inl (.inr (.inr (i, r)))) .ret
  let dressed (b : Seat Λ) (t : Tables Λ) (m : Option Whole.Message) := m.elim (pure (none, { b with round := 0 }, t)) fun m =>
    (fun y => (some y.1, y.2)) <$> dress T N C F b (b.round + 1) m t
  match o with
  | .begin name past names keys => if b.round ≠ 22 then pure (none, b, t) else do
      dressed { b with hist := (name, past.map .inl) } { t with names := update t.names i names, keys := update t.keys i keys } (← send .begin)
  | .reply p sealed tags => let p := p.cut N
    match b.view.take b.round (p.reply 0 0 0 0 0) with
    | none => pure (none, b, t)
    | some next => do
      let (ok, t) ← running T N C F (b.hear N tags p) t
      if ¬ ok then pure (none, { b with round := 0 }, t) else
      let (v, t) ← running T N C F (next.via fun z => .ask (.inl z) .ret) t
      let b := b.after p sealed v
      let m ← send (t.told T N C s b p)
      if b.round = 31 then (fun r => (some { tags := r.1 }, { b with round := 32 }, r.2)) <$> running T N C F (b.tagsTo N (.stored b.group)) t
      else dressed b t m
/-- How the simulator answers a move of the real game. -/
def simulated : (x : Call Λ T N F ⊕ Names) → Desk Λ → Moves T N F (Tamper.Named (Call.Ans Λ T N F) Names x × Desk Λ)
  | .inr σ, (named, s, t) => .ask (.inr σ) fun _ => .ret ((), true, if named then s else fun i => { s i with round := 22 }, t)
  | .inl (.inl x), d => .ask (.inl (.inl x)) fun r => .ret (r, d)
  | .inl (.inr (.inl z)), d => .ask (.inl (.inr (.inl z))) fun r => .ret (r, d)
  | .inl (.inr (.inr (.inl x))), (named, s, t) => (fun r => (r.1, named, s, r.2)) <$> Tables.answer C (.G x) t
  | .inl (.inr (.inr (.inr (i, o)))), (named, s, t) => if i ∉ honest N C then pure (none, named, s, t) else
      (fun y => (y.1, named, update s i y.2.1, y.2.2)) <$> relay T N C F i o s t
/-- **The simulator.** -/
def simulate {loads : Table → Prop} (A : Adversary Λ T N C loads F) : Whole.Adversary T N C loads F := fun _ => do
  let sealed ← sample (unif _)
  Prod.fst <$> (A ()).serve (simulated T N C F)
    (false, Seat.blank, ⟨default, 0, fun _ => none, fun _ => none, fun _ => none, fun _ => none, sealed, fun _ _ => none⟩)
end Graupel.Keygen.Links
