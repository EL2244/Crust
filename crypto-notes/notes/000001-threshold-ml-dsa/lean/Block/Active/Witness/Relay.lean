import Block.Active.Statement.EngineWhole
import Block.Engine.Witness.Run
import Block.Joined.Witness.Told
/-! # A relay for the engine's rounds of blocks on real messages

The relay of `MoulinUnaided.Witness.EnginePlayed`. It passes the messages of honest parties on and runs the engine's code for each corrupt party
of the session, which commits to the piece 0 and uses the default key. It also reads toss 1 from `G` once the openings are listed, and so the
public values of a block. The honest runs of the session have the numbers from `o`. -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinBlock.EngineWire.Witness
open MoulinUnaided.EngineWire
open Moulin.Engine (distM)
open Common MoulinBlock.Engine Classical Finset
export MoulinBlock.Engine (Party Task Layout Dealt Kept Run Tag World Coins Digest Setup Face Rules Crs Body Common Echo Got Sent Steps Mid Scene)
variable {G : Setup} {Γ : Suite G} {β : Type}
/-- The entry for party `i` in a list that party `j` sent to all others in `S`. -/
def entryFor (S : Finset (Party G)) (j i : Party G) (l : List β) (d : β) : β := l.getD (((S.erase j).sort (· ≤ ·)).idxOf i) d
variable (t : Task G) (y : Party G → Option (Message Γ))
def bodies (j : Party G) : Body G := (y j).elim {} (·.body)
def tagsFor (i j : Party G) : Γ.Tag := (y j).elim default fun m => entryFor (t.old ∪ t.new) j i m.tags default
def sumFor (i : Party G) : Dealt := ∑ j ∈ t.old.erase i, (y j).elim 0 fun m => entryFor t.new j i m.sealed 0
end MoulinBlock.EngineWire.Witness

namespace MoulinBlock.EngineWire.Played
open MoulinUnaided.EngineWire
open Moulin.Engine (distM)
open Common Common.Channels MoulinBlock.Engine Classical Finset
open Witness (bodies tagsFor sumFor)
export MoulinBlock.Engine (Party Task Layout Dealt Kept Run Tag World Coins Digest Setup Face Rules Crs Body Common Echo Got Sent Steps Mid Scene)
variable {G : Setup} {F : Face G} {Γ : Suite G} (Φ : Wider Γ) {β : Type}

abbrev Player (F : Face G) (Γ : Suite G) := Prog (Move F Γ ⊕ Small Γ) (Asking F Γ)
def move (x : Move F Γ) : Player F Γ x.Reply := .ask (.inl x) .ret
/-- One action for each party of the list, with its place there. -/
def turn (l : List (Party G)) (d : β) (f : ℕ → Party G → Player F Γ β) : Player F Γ (Party G → β) :=
  (fun r j => r.getD (l.idxOf j) d) <$> l.zipIdx.mapM fun x => f x.2 x.1
/-- Where the code of a party stands: at its end, or at a message with the steps that follow. -/
abbrev Stop (G : Setup) := Option (Kept G) ⊕ Sent G × (Got G → PartyProg G (Option (Kept G)))
def onward (p : PartyProg G (Option (Kept G))) : Player F Γ (Stop G) := sample (lawD false (Engine.Witness.upTo p))

/-! ## A corrupt party -/
def known (y : Input G (Digest G) (Name G)) : Γ.Tag × Dealt := Γ.F default (Γ.hashed y)
/-- Its message at the digest `d`. -/
def speak (j : Party G) (d : Digest G) (r : Stop G) : Message Γ := let m : Sent G := r.elim (fun _ => { echo := some .final }) (·.1)
  match m.echo.filter (j ∈ ·.senders d.1) with
  | none => ⟨m.body, [], [], []⟩
  | some e => let x := if e ≠ .final ∧ j ∈ e.pieces d.1 then [0] else []
    ⟨m.body, x, (((d.1.old ∪ d.1.new).erase j).sort (· ≤ ·)).map fun i => (known (.inl (e, j, i, between j i d, x))).1,
      if e = .one ∧ j ∈ d.1.old then ((d.1.new.erase j).sort (· ≤ ·)).map fun i : Party G =>
        m.dealing i + (known (Γ := Γ) (.inr (nameOf d, j, i))).2 else []⟩
/-- Its commitments to the piece 0, with the opening 0. -/
def vows (s : Name G) (j : Party G) : Player F Γ (List ℕ) := List.flatten <$> [Echo.one, .two, .three, .four].mapM fun e =>
  if j ∈ e.pieces s.1 then (fun y => [y.1.val, (Γ.enc.symm (y.2 + Γ.enc 0)).val]) <$> move (.G (.commit (s, e) j 0)) else pure [0, 0]
/-- The toss, from the commitments in `d` and the openings in `r`. -/
def tossed (e : Echo) (d : Digest G) (r : Common G) : Player F Γ (Coins G × Coin) := do
  let s := (nameOf d, e)
  let m ← ((holders s).sort (· ≤ ·)).mapM fun i =>
    (fun y => Γ.enc.symm ((Γ.plan.list s (view e d) i).2 - y.2)) <$> move (.G (.commit s i (((r.aux i).headD 0 : ℕ) : Piece)))
  move (.G (.toss s m.sum))
/-- Its zero-share. -/
def ownPad (j : Party G) (d : Digest G) : Pad := ∑ i ∈ d.1.old.erase j,
  let y := (Φ.F default (.inr (min j i, max j i, chain (Γ.hash ∘ .inl) (nameOf d) (Γ.marked j i d).2))).2; if j < i then y else -y

/-! ## The session -/
variable (t : Task G) (o : ℕ)
/-- The honest parties in the order of their runs, and the corrupt ones. -/
def crowd : List (Party G) := honest t.old ++ honest (t.new \ t.old)
def bought : List (Party G) := ((t.old ∪ t.new) ∩ G.C).sort (· ≤ ·)
def nonces (i : Party G) : ℕ ⊕ ℕ := if i ∈ (t.old ∪ t.new) \ G.C then .inl (o + (crowd t).idxOf i) else .inr 0
/-- The replies so far, the last message of each party, where the corrupt parties stand, and the public signs of toss 1. -/
structure Stage (Γ : Suite G) where (cs : List (Common G)) (y : Party G → Option (Message Γ)) (own : Party G → Stop G) (signs : Signs)
def round (F : Face G) (L : Layout G) (z : Stage Γ) (_ : ℕ) : Player F Γ (Stage Γ) := do
  let d : Digest G := (t, z.cs); let held := Engine.Witness.held t L (bodies z.y)
  let r := Γ.fill t ⟨Engine.Witness.common t L (bodies z.y), nonces t o, fun j => (z.y j).elim [] (·.listed), 0⟩
  let y ← turn (crowd t) none fun c i => move (.reply (o + c) r (held i) (sumFor t z.y i) (tagsFor t z.y i))
  let own ← turn (bought t) (.inl none) fun _ j => match z.own j with
    | .inr (m, k) => do
      let v ← m.echo.elim (pure Value.none.1) fun e => tossed e d r
      let given := if j ∈ t.new then sumFor t z.y j - ∑ i ∈ t.old.erase j, (known (Γ := Γ) (.inr (nameOf d, i, j))).2 +
        if j ∈ t.old then m.dealing j else 0 else 0
      onward (k ⟨r.body, if z.cs = [] ∧ j ∈ t.old then cells (ownPad Φ j (t, [bare r])) else held j, given, v.1,
        if m.echo = some .four then v.2 else 0, none⟩)
    | done => pure done
  let g ← if z.cs.length = 1 then (·.1.1.2) <$> tossed .one d r else pure z.signs
  pure ⟨r :: z.cs, fun j => if j ∈ G.C then some (speak j (t, r :: z.cs) (own j)) else y j, own, g⟩
/-- A session on the string `s` with `n` rounds of replies. The word `v` at the last echo may read the digest. The relay gets the reply
of the later game, what the corrupt parties hold, that digest, and the public values of a block. -/
def session (s : Crs G) (ρ : Rules G) (n : ℕ) (v : Piece → F.W) :
    Player F Γ (Option F.T × (Party G → Option (Kept G)) × Piece × Option (List Moulin.Fp)) := do
  let _ ← turn (crowd t) false fun _ j => move (.start j t)
  let y ← turn (crowd t) none fun c _ => move (.begin (o + c) (nonces t o))
  let own ← turn (bought t) (.inl none, []) fun _ j => do
    pure (← onward (if j ∈ t.old then (do (scene ρ s t).party j (← drawn j (ρ.lay t).block)) else newcomer j (t.to.getD 0) : Steps G _).run,
      ← vows (t, nonces t o) j)
  let z ← (List.range n).foldlM (round Φ t o F (ρ.lay t))
    ⟨[], fun j => if j ∈ G.C then some { speak j (t, []) (own j).1 with listed := (own j).2 } else y j, fun j => (own j).1, 0⟩
  let d := chain (Γ.hash ∘ .inl) (t, nonces t o) (Digest.near (t, z.cs)).2
  let r ← (honest t.old).head?.elim (pure none) fun h => move (.pass o (v d) (tagsFor t z.y h))
  pure (r, fun j => (z.own j).getLeft?.join, d, Engine.Witness.toldBy (ρ.lay t) z.signs z.cs)
end MoulinBlock.EngineWire.Played
