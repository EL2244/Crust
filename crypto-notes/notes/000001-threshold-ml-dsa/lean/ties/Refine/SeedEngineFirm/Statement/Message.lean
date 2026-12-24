import Refine.SeedEngineFirm.Statement.Member
/-! # The messages of a party in a firm batch or run

Section 3 of specs/exact-robust.md as a machine on the state of one party, up to send. As in the engine, a step halts where a stream of
coins holds too few good strings, or where the code would read a vector that is not there. -/
noncomputable section
namespace Refine.SeedEngineFirm
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Function (update)
open Refine.Mldsa (read)
open seed_engine.firm.crew (Crew)
open seed_engine.run.firm (Phase)

/-- The pad of count values of a ring, from value a on in the stream of a key on the input x. -/
def padOf (key x : Bytes) (ring : Ring) (count a : ℕ) : Vec :=
  let value := padValue key x (classAt ring)
  let next (n : ℕ) := (List.range n).map fun i => value (a + i)
  match ring with
  | .Bit => bitsOf count (number (read (padTape key x 0) a ((count + 7) / 8)))
  | .K => wholeK count (read (padTape key x 0) a (32 * count))
  | .F => wholeF count (next (11 * count))
  | .Short => .ten ((next count).map (↑))
  | .P26 => .p26 (pList count (next (26 * count)))
  | .Z n => numbersOf n.val ((List.range count).map fun i => wideAt n.val count value (a + i))
  | .L n => .two n.val (wholeL n.val count ((List.range (256 * count)).map fun i =>
      if 16 < n.val then wideAt n.val 1 value (a + 2 * i) else value (a + i)))
  | _ => residuesOf (next count)
/-- The place takes a list, as an input or a note. IsLock says that it is a note of bits. -/
def IsList (s : Step) : Prop := ∃ j, s.kind = .Input j ∨ s.kind = .Note j
def IsLock (s : Step) : Prop := s.ring = .Bit ∧ ∃ j, s.kind = .Note j

namespace Member
abbrev Move (α : Type) := Except Abort α × Member
variable (aes : Cipher) (k : keys.Keys) (x : Member)
/-- The phase that the caller sees. -/
def now : Phase := if x.stage = .Stopped then .Stopped else x.phase
/-- The salt of tally number n, or the preimage of the lock for n = 2^16. -/
def secret (n : ℕ) : Bytes := short x.key.1 "seed-engine/firm-salt" (x.key.2 ++ x.views[0]! ++ le 4 n)
def noKey : Bytes × Bytes := (List.replicate 32 0, List.replicate 32 0)
/-- A stop also erases the keys of sets, the open tally, the claims in work and the key of salts. -/
def stop : Member := { x with toOnline := x.toOnline.stop, crew := none, tally := none, works := [], key := noKey }
def ends {α : Type} (a : Move α) : Move α := match a.1 with
  | .ok _ => a
  | .error _ => (a.1, a.2.stop)
/-- Closing keeps points, messages and digests. -/
def close : Member := if x.now = .Working then { x with phase := .Closed, tally := none, works := [] } else x

/-! ## Words and tallies -/
/-- The own words of round r. Those of a commit come as whole values. -/
def words (r : ℕ) : List Vec :=
  let all := asks x.plan r; let first := (worded x.plan r).length
  (List.range all.length).map fun i =>
    let w := wordOf aes k (wordLabel x.views[0]! r x.views[r - 1]!) (preparers x.plan) all i x.me
    if i < first then w else wholeOf (deg x.plan) (committed x.plan r)[i - first]! 1 w
/-- Step 1 of the tally with this name and number, on the own element in each ring. -/
def commit (label : Bytes) (n : ℕ) (rings : List Ring) (sums : List Vec) : Bytes × Member :=
  let entry := (List.zipWith wholeBytes rings sums).flatten ++ x.secret n
  (commitOf label x.g x.me entry, { x with tally := some ⟨label, x.g, entry, none, false⟩ })
/-- Step 2, only after a root was taken. -/
def reveal : Move Bytes := match x.tally with
  | some p => if p.root.isSome ∧ p.revealed = false then (.ok p.entry, { x with tally := some { p with revealed := true } })
      else (.error .Order, x)
  | none => (.error .Order, x)
/-- The gap of the ties in ring i of check c, by slot. -/
def gap (c i : ℕ) : Vec := let t := testAt x.plan c i
  if t.gap.val = [] then .none else x.link.elim .none fun y => linkGap x.plan y x.mem (if t.ring = .P26 then 1 else 0) x.plan.terms.slots.val
/-- The blinds of check c, and the own element in each of its rings under the words w. -/
def sums (c : ℕ) (w : List Vec) : Halts (List Vec × Member) := do
  let P := x.plan; let T := (tallies P)[c]!; let a := T.«name».val
  let mem := if P.run then drawnOn aes P k x.names[a]! (Among P .RunBlind a T.regions.1.val T.regions.2.val) x.mem
    else Batch.drawn aes P k .Blind x.rid x.mem
  let y : Member := { x with mem, works := x.works.filter (·.check ≠ c) }
  let mine (i : ℕ) := x.works.filter fun u => u.check = c ∧ u.ring = i
  need ((P.run → a < x.names.length) ∧ ∀ i < (ringsOf P c).length, let t := testAt P c i
    (∃ u, mine i = [u] ∧ u.level = t.blocks.val.length) ∧ Slots.BlindsThere P t mem ∧ (t.gap.val ≠ [] → ∀ l ∈ x.link, GapNeeds P l mem))
  pure ((List.range (ringsOf P c).length).flatMap fun i => (mine i).map (·.claims.total P (testAt P c i) mem x.me (y.gap c i) w[i]!), y)
/-- The tail of the message of round r: a commit or a reveal. -/
def tail (r : ℕ) (w : List Vec) : Halts (Move Bytes) := do
  let a ← (commitIn x.plan r).elim (pure ([], x)) fun c => do
    let s ← x.sums aes k c (w.drop (worded x.plan r).length)
    pure (s.2.commit (tallyName x.rid (tallies x.plan)[c]!.«name».val c) c (ringsOf x.plan c) s.1)
  pure (if (revealIn x.plan r).isSome then (a.2.reveal.1.map (a.1 ++ ·), a.2.reveal.2) else (.ok a.1, a.2))

/-! ## Before a message -/
/-- The claims of ring i of check c, if their weights come from the last digest. -/
def weigh (c i : ℕ) : Halts Member := let t := testAt x.plan c i
  if t.weighed.val = x.done then do
    need (Slots.RowsThere x.plan t x.mem ∧ x.works.length + 1 < cap)
    let σ ← draws (Spread.first x.plan t x.mem (coinsOf x.views[x.done]! c t.ring))
    pure { x with works := x.works ++ [⟨c, i, 0, σ⟩] }
  else pure x
/-- The values of the next level, and the points of X before Open. -/
def handIn (m : Mem) (u : Work) : Halts Mem := do
  let t := testAt x.plan u.check u.ring; let l := x.done - t.weighed.val
  need (t.weighed.val ≤ x.done)
  let m ← if l < t.levels.val.length then do
      need (u.level = l ∧ Slots.GroupsThere x.plan t m l)
      pure { m with handed := update m.handed (nats t.levels.val)[l]! (u.claims.values x.plan t m l x.me) }
    else pure m
  t.lasts.val.foldlM (init := m) fun m a =>
    if (step x.plan a.place.val).round.val = x.done + 1 ∧ Sends (step x.plan a.place.val) x.me then do
      need (u.level = t.blocks.val.length)
      pure { m with handed := update m.handed a.place.val (u.claims.left x.plan m a.slot.val) }
    else pure m
/-- The steps of the engine, and then those on checks. -/
def prepare : Halts (Move Unit) := do
  let a ← x.toParty.prepare
  let y : Member := { x with toParty := a.2 }
  if a.1 ≠ .ok () then pure (a.1, y) else do
    let z ← (List.range (tallies x.plan).length).foldlM (init := y) fun u c =>
      (List.range (ringsOf x.plan c).length).foldlM (init := u) fun v i => v.weigh c i
    let mem ← z.works.foldlM z.handIn z.mem
    pure (.ok (), { z with mem })

/-! ## The vectors of a message -/
/-- The places of the next round that the party sends as parts or lists of the engine. -/
def parted : List ℕ := (places x.plan (x.done + 1)).filter fun p => let s := step x.plan p
  Sends s x.me ∧ s.packed = none ∧ if IsList s then ¬ IsLock s else ¬ IsBare x.plan p ∧ ¬ (x.plan.run ∧ s.ring = .Bit)
/-- What the party tests before it sends. -/
def Owed (p : ℕ) : Prop := let s := step x.plan p
  (s.kind = .Kept → ∀ a ∈ s.mask, (x.mem.points a.val).There) ∧ (p ∈ x.parted → match s.kind with
    | .Input _ => ∀ a ∈ s.out.toList ++ s.mask.toList, (x.mem.values a.val).There
    | _ => s.form = none → (x.mem.handed p).There)
/-- The part of place p, which is vector i of the list all, under the pads with all other senders. -/
def padded (all : List Load) (i p : ℕ) : Vec := let s := step x.plan p
  x.crew.elim (x.part p) fun c => (besides s.senders.val x.me).foldl (init := x.part p) fun v l => let B := 2 ^ x.me + 2 ^ l
    v.move (x.me < l) (padOf (keyList c.pairs)[l]! (padInput x.setup (x.done + 1) x.g (classAt s.ring) B) s.ring s.count.val (padAt all i B))
/-- The term of vector i under its word or cover. -/
def hidden (w : List Vec) (all : List Load) (i : ℕ) : Vec := let l := all[i]!; let v := termOf x.plan x.mem.points l x.me
  l.word.elim (x.crew.elim v fun c => v.add (coverOf x.plan c x.setup (x.done + 1) x.g l (coverAt (deg x.plan) all i) x.me)) fun a =>
    v.add (w[a]!.scale (if l.Plain then weightsAt x.plan.terms l.senders x.me 0 else 1))
/-- The bytes of vector i under the words w. -/
def vector (w : List Vec) (all : List Load) (i : ℕ) : Bytes := let l := all[i]!; let m := deg x.plan
  if l.senders.testBit x.me then match l.carry with
    | .list p => encode m l.ring (x.part p)
    | .bare p => putPoints m l.ring (masked x.mem.points (step x.plan p) .none)
    | .plain p => if x.plan.run ∧ l.ring = .Bit then putPoints m l.ring (x.hidden w all i) else
        encode m l.ring (l.word.elim (x.padded all i p) fun a => (x.padded all i p).add
          ((narrowed l.ring (wholeOf m l.ring (step x.plan p).count.val w[a]!)).scale (weightsAt x.plan.terms l.senders x.me 0)))
    | .packed _ => putPoints m l.ring (x.hidden w all i)
  else []
/-- All vectors of the next round. The stars of packed places are kept first. -/
def vectors (w : List Vec) : Halts (Move Bytes) := do
  let P := x.plan; let r := x.done + 1; let all := loads P r
  need ((∀ p ∈ places P r, let s := step P p; Sends s x.me → (IsLock s → (x.mem.handed p).There) ∧
    ∀ f ∈ s.form, ∀ a ∈ reads f ++ dotWires s ++ nats s.parts.val, (x.mem.points a).There) ∧ x.mem.stars.length < 2 ^ 57)
  if ∃ p ∈ places P r, ¬ x.Owed p then pure (.error .Order, x) else
    let stars (l : List ℕ) := l.flatMap fun p => keptStar x.mem.points (step P p)
    pure (.ok ((List.range all.length).flatMap (x.vector w all)), { x with
      lists := (List.range all.length).flatMap fun i => if ∃ p, all[i]!.carry = .list p then x.vector w all i else []
      mem.handed := fun p => if p ∈ x.parted then .none else x.mem.handed p
      mem.stars := x.mem.stars ++ stars ((places P r).filter fun p => (step P p).packed.isSome) ++ stars x.parted })

/-! ## send -/
/-- The message of the next round. An audit ends with its reveal. -/
def round : Halts (Move Bytes) :=
  let r := x.done + 1
  if rounds x.plan < r then pure (.error .Order, x) else do
    let a ← if x.stage = .Prepared then pure (.ok (), x) else x.prepare
    match a.1 with
    | .error e => pure (.error e, a.2)
    | .ok _ => do
      let b ← a.2.vectors (x.words aes k r)
      match b.1 with
      | .error e => pure (.error e, b.2)
      | .ok out => do
        let c ← b.2.tail aes k r (x.words aes k r)
        match c.1 with
        | .error e => pure (.error e, c.2)
        | .ok rest =>
          let y : Member := { c.2 with stage := .Sent, sent := c.2.sent ++ [out ++ rest] }
          pure (.ok (out ++ rest), if (revealIn x.plan r).isSome ∧ IsAudit x.plan then y.close else y)
/-- The reveal of Join, the message of a round, or the preimage of the lock. A refusal on other keys or in another phase changes nothing. -/
def send : Halts (Move Bytes) :=
  if ¬ x.On k then pure (.error .Order, x)
  else if x.now = .Locked ∧ x.stage = .Ready then pure (.ok (x.secret (2 ^ 16)), { x with stage := .Verdict })
  else if x.now = .Joining then pure (ends (match x.reveal with
    | (.ok out, y) => (.ok out, { y with sent := y.sent.set 0 out })
    | a => a))
  else if x.now = .Working then ends <$> x.round aes k else pure (.error .Order, x)
end Member

end Refine.SeedEngineFirm
