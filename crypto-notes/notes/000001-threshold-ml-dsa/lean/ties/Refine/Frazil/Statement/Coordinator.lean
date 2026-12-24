import Refine.Frazil.Statement.View
import Refine.Frazil.Statement.Commit
import Refine.Frazil.Statement.Garble
import Refine.SeedEngine.Statement.Name
import Fips204.Statement.Derived
import Rust.FrazilRun.Funs.Coordinator
/-! # The coordinator

Sections 4 to 6, 11 and 12 of specs/frazil.md, as the coordinator follows them. A board holds what changes between calls. A round gives
none if a stream holds too few good strings. The plan of a batch and the calls of the relay are taken as they return.

Where that file is silent, these are the choices of the code: the schedule of lists, the usual batch, the turn of the next batch, the
counts, the order in which items are spent, a Show and a new list after a pass whose signature Verify refuses, and a request that
replaces the batch in work. -/
noncomputable section
namespace Refine.Frazil.Desk
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil Refine.SeedEngine Classical
open frazil.profile (Profile)
open frazil.items (Order)
open frazil.key (Group)
open frazil.coordinator (Coordinator Schedule)
open seed_engine (Abort)
open seed_engine.relay (Relay)
open Common (Bytes Vec)
open _root_.Moulin (Digits)
open Fips204 (ml65 real verifyMu ofVec)
open Refine.Mldsa (used IsPublic)
open Refine.SeedEngine.Large (P unpackP sixFrom sixBytes)

/-! ## Entries and sums -/
/-- An entry on an item: its kind, the short name and the rest. The kinds are Step 1, Show 2, Close 3, Spend 4 and Respond 6. -/
def entry (kind : ℕ) (x : Ident) (rest : Bytes) : Bytes := le 1 kind ++ nameBytes 8 x ++ rest
/-- The bytes of the first n entries of a run of Shows, Closes and Spends. -/
def leading (p : Profile) : ℕ → Bytes → ℕ
  | 0, _ => 0
  | n + 1, o => if o = [] then 0 else
    let len := if (o.getD 0 0).val = 2 then 12 + keyBytes p else if (o.getD 0 0).val = 4 then 12 else 11
    len + leading p n (o.drop len)
/-- What one message takes of a debt, up to 1,024 entries, and what stays owed. -/
def paid (p : Profile) (o : Bytes) : Bytes := o.take (leading p 1024 o)
def unpaid (p : Profile) (o : Bytes) : Bytes := o.drop (leading p 1024 o)
/-- The debts after a message to each holder of S. -/
def afterPaying (p : Profile) (S : ℕ) (owed : List Bytes) : List Bytes := owed.mapIdx fun j o => if S.testBit j then unpaid p o else o
/-- The values of a list in the order of their first places. -/
def firsts (l : List Bytes) : List Bytes := l.foldl (fun seen x => if x ∈ seen then seen else seen ++ [x]) []
/-- The entry List names each batch once, and each item by the number of its batch and its index. -/
def listEntry (p : Profile) (S : ℕ) (coin : Ident) (l : List (Ident × Ident)) : Bytes :=
  let items := coin :: l.flatMap fun x => if Three p then [x.1, x.2] else [x.1]
  let batches := firsts (items.map (·.1))
  le 1 0 ++ le 4 S ++ le 1 batches.length ++ batches.flatMap (·.take 8) ++ le 1 l.length ++
    items.flatMap fun x => le 1 (batches.idxOf x.1) ++ le 2 x.2
/-- The same entry, of kind 5 if the index goes first. -/
def formEntry (index : Bool) (e : Bytes) : Bytes := if index then le 1 5 ++ e.drop 1 else e
def Sizes (m : List Bytes) (count len : ℕ) : Prop := m.length = count ∧ ∀ x ∈ m, x.length = len
/-- The len bytes of each message from place i on, and their sum. -/
def cutAt (m : List Bytes) (i len : ℕ) : List Bytes := m.map fun x => (x.drop i).take len
def xorAt (m : List Bytes) (i len : ℕ) : Bytes := (cutAt m i len).foldl xorBytes (List.replicate len 0)
/-- e plus the values of the points at the lanes, if all points are in range and the sum is short. -/
def response (p : Profile) (S : ℕ) (points : List Bytes) (e : Vec 5 Fq) : Option (Vec 5 Fq) := do
  let Z ← ((rising S).zip points).mapM fun x => (unpackQ (bundles p) x.2).map (x.1, ·)
  let z : Vec 5 Fq := fun i => e i + (Z.map fun x => weight pointQ (-(i % lanes p + 1 : ℕ)) S x.1 * (x.2[i / lanes p]! : ℕ)).sum
  if Common.size (Common.centred z) < 2 ^ 21 then some z else none
/-- The keys of count keepers, from terms of 37 bytes from place i on. -/
def keeperKeys (m : List Bytes) (i count : ℕ) : Option (List Bytes) :=
  (List.range count).mapM fun g => ((cutAt m (i + 37 * g) 37).mapM (unpackP 6)).map fun l => sixBytes (l.map sixFrom).sum
/-- The sums D* of count masked numbers, which fill the messages from place i on. -/
def maskedSums (m : List Bytes) (i count : ℕ) : Option Bytes :=
  ((m.map (·.drop i)).mapM (unpackP count)).map fun l => pack 49 ((List.range count).map fun k => (l.map (·[k]!)).sum % P)
/-- The signature from the response less its public part, if the format holds and Verify accepts. -/
def signature (g : Group) (μ : Bytes) (z : Vec 5 Fq) (y : Chosen) : Option Bytes :=
  (Fips204.assemble ml65 real used (bytes g.pk.val) y.pick.ct (ofVec (z + y.shift)) (ofVec fun i => ((y.w₁ i).val : ℤ))).filter
    fun sig => verifyMu ml65 real used (bytes g.pk.val) μ sig = some true

/-! ## The board -/
/-- What is kept of an attempt: e, w*, d_a and, in two rounds, tables, bundles and rows. -/
structure Held where (e : Vec 5 Fq) (w : Digits) (d : Bytes) (tables : Option Garbled)
/-- A batch, with the number of its items that are not spent. -/
structure Stored where (digest : Bytes) (attempts : List (Option Held)) (left : ℕ)
/-- A list in work. Its positions were named before the last Step, were asked for in it, or have opened. index says that it sends the index
first, and due holds the accept keys that left with Respond. -/
structure Live where
  coin : Ident
  positions : List (Ident × Ident)
  (first d shown : Bytes)
  chains : List Bytes
  picks : List Chosen
  (named asked opened : ℕ)
  index : Bool
  due : List Bytes
structure Tally where (lists masked bodies tested passed : ℕ) (spent : List ℕ)
structure Board where
  schedule : Schedule
  counts : Tally
  batches : List Stored
  /-- The free items. -/
  (attempts kits coins : List Ident)
  /-- The entries owed to each holder. Up to 1,024 go ahead of a call for salts or a message of a list. -/
  owed : List Bytes
  work : Option (Relay × Order)
  turn : ℕ
  /-- The signers and μ. -/
  task : Option (ℕ × Bytes)
  run : Option Live
  /-- Later lists send the index first. -/
  index : Bool
/-- What follows a call on a message. -/
inductive Next | list (messages : List Bytes) | step (messages : List Bytes) | signed (sig : Bytes) | empty
/-- The accept keys of a position, and the signature if there is one. -/
abbrev Pass := List Bytes × Option Bytes
abbrev Move (α : Type) := Except Abort α × Board

def Suits (s : Schedule) : Prop := 0 < s.width.val ∧ 0 < s.least.val ∧ s.least.val ≤ s.length.val ∧ s.length.val ≤ 16 ∧
  s.width.val ≤ 16 ∧ s.ahead.val ≤ 16
def fresh (s : Schedule) (n : ℕ) : Board := ⟨s, ⟨0, 0, 0, 0, 0, [0, 0, 0]⟩, [], [], [], [], List.replicate n [], none, 0, none, none, false⟩

/-! ## Commit -/
def secondBytes (p : Profile) (o : Order) (a j : ℕ) : ℕ := if Three p then 0 else garbleBytes p o.turn.val a j
/-- Where the terms of attempt a start in the message of holder j, and where its tables start. -/
def termsFrom (p : Profile) (a j : ℕ) : ℕ := ∑ i ∈ Finset.range a, commitBytes p i j
def tablesFrom (p : Profile) (o : Order) (a j : ℕ) : ℕ := termsFrom p o.attempts.val j + ∑ i ∈ Finset.range a, secondBytes p o i j
def shownBytes (w : Digits) : Bytes := pack 14 (List.ofFn fun i => (w i).val)
/-- Attempt a of the batch with the last digest γ. -/
def keptAt (g : Group) (γ : Bytes) (o : Order) (m : List Bytes) (a : ℕ) : Except Abort Held := do
  let p := g.profile
  let x ← addParts g a (m.mapIdx fun j y => (y.drop (termsFrom p a j)).take (commitBytes p a j))
  let tables ← if Three p then pure none else
    some <$> keepParts p o.turn.val a (m.mapIdx fun j y => (y.drop (tablesFrom p o a j)).take (secondBytes p o a j))
  pure ⟨x.1, x.2, attemptDigest (γ, a) (shownBytes x.2), tables⟩
/-- The turn of the next batch. In three rounds it moves only if the check folds on slots. -/
def nextTurn (p : Profile) (o : Order) : ℕ :=
  if Three p then (if Spreads p then (o.turn.val + (2 * p.f.val + 1)) % p.n.val else 0)
  else (o.turn.val + o.attempts.val * (late p + 1)) % p.n.val
def namesOf (γ : Bytes) (count : ℕ) : List Ident := (List.range count).map (γ, ·)

/-! ## The parts of an answer -/
namespace Live
variable (p : Profile) (f : Live)
def bodies : ℕ := if Three p then f.named - f.opened else f.asked
def masks : ℕ := if Three p then f.asked else 0
def keys : ℕ := if f.opened = 0 ∧ 0 < f.bodies p then p.t.val else 0
def keepers : ℕ := if Three p ∧ 0 < f.bodies p then late p + 1 else 0
/-- Where the bodies start, where the masked numbers start, and the bytes of an answer. -/
def bodiesFrom : ℕ := 32 * f.keys p + 37 * f.keepers p
def masksFrom : ℕ := f.bodiesFrom p + bodyBytes p * f.bodies p
def answerBytes : ℕ := if f.shown = [] then 64 else f.masksFrom p + (f.masks p * 49 + 7) / 8
/-- The coin has opened on a list with the index first. There the masked numbers follow first parts, and rests answer Respond. -/
def Cuts : Prop := f.index ∧ f.shown ≠ []
def headsEnd : ℕ := f.bodiesFrom p + headBytes p * f.bodies p
def cutBytes : ℕ := if f.due = [] then f.headsEnd p + (f.masks p * 49 + 7) / 8 else restBytes p
/-- The lock of signer l at position i, on or off. -/
def unlocked (i l : ℕ) (key x : Bytes) : Bytes := locked f.d i l (lockKey (Guarded p) f.positions[i]!.2 key) x
end Live

/-- The last digest of no held batch begins with the first eight bytes of this one. -/
def New (b : Board) (γ : Bytes) : Prop := ∀ s ∈ b.batches, ¬ γ.take 8 <+: s.digest

namespace Board
variable (g : Group) (b : Board)
def kept (x : Ident) : Option Held := (b.batches.find? (·.digest = x.1)).bind (·.attempts[x.2]?.join)
def oweAll (e : Bytes) : Board := { b with owed := b.owed.map (· ++ e) }
/-- Signer number i is owed e i. -/
def oweSigners (e : ℕ → Bytes) : Board :=
  { b with owed := (b.task.elim [] (rising ·.1)).zipIdx.foldl (fun o x => o.modify x.1 (· ++ e x.2)) b.owed }
/-- The entry for each signer, after the part of its debt that the message takes. -/
def send (S : ℕ) (e : Bytes) : List Bytes × Board :=
  ((rising S).map (paid g.profile b.owed[·]! ++ e), { b with owed := afterPaying g.profile S b.owed })

/-- The commitments for all holders, and the new items. -/
def add (γ : Bytes) (o : Order) (m : List Bytes) : Except Abort (Bytes × Board) :=
  let p := g.profile
  if m.length = p.n.val ∧ ∀ j < p.n.val, m[j]!.length = tablesFrom p o o.attempts.val j then do
    let all ← (List.range o.attempts.val).mapM (keptAt g γ o m)
    pure (γ.take 8 ++ all.flatMap (shownBytes ·.w), { b with
      batches := b.batches ++ [⟨γ, all.map some, o.attempts.val + o.kits.val + o.coins.val⟩]
      attempts := b.attempts ++ namesOf γ o.attempts.val
      kits := b.kits ++ namesOf γ o.kits.val
      coins := b.coins ++ namesOf γ o.coins.val
      turn := nextTurn p o })
  else .error .Malformed
/-- All holders are told to drop a batch that has ended, unless it repeats a short name that is held. -/
def dropped (γ : Bytes) : Board := if New b γ then b.oweAll (entry 4 (γ, 0) [3]) else b
/-- Commit on a batch that has ended. A batch that repeats a held short name is refused. -/
def committed (γ : Bytes) (o : Order) (m : List Bytes) : Move Bytes :=
  match if New b γ then b.add g γ o m else .error .Used with
  | .ok x => (.ok x.1, x.2)
  | .error e => (.error e, b.dropped γ)

/-- An attempt (kind 0), kit (1) or coin (2) is spent. All holders are told to drop a batch that is used up. -/
def spend (kind : ℕ) (x : Ident) : Board :=
  let i := b.batches.findIdx (·.digest = x.1)
  b.batches[i]?.elim b fun s =>
    let b := { b with counts := { b.counts with spent := b.counts.spent.modify kind (· + 1) } }
    if s.left = 1 then { b with batches := b.batches.eraseIdx i }.oweAll (entry 4 x [3])
    else { b with batches := b.batches.set i ⟨s.digest, if kind = 0 then s.attempts.set x.2 none else s.attempts, s.left - 1⟩ }
/-- The end of a list. The attempts from position k on and their unmasked kits are free again and go first. All else is spent, from
the last position down. -/
def ends (f : Live) (k : ℕ) : Board :=
  let masked := max k (f.named + f.asked)
  let b : Board := { b with attempts := (f.positions.drop k).map Prod.fst ++ b.attempts
                            kits := (if Three g.profile then (f.positions.drop masked).map Prod.snd else []) ++ b.kits }
  (f.positions.zipIdx.reverse.foldl (init := b) fun b x =>
    let b := if x.2 < k then b.spend 0 x.1.1 else b
    if Three g.profile ∧ x.2 < masked then b.spend 1 x.1.2 else b).spend 2 f.coin
/-- After a pass each signer is owed a Show with its accept key. After a list with no pass it is owed a Close, but after Respond a Show of
the same key. -/
def «show» (f : Live) (keys : List Bytes) : Board :=
  (b.oweSigners fun i => entry 2 f.coin (le 1 (f.opened - 1) ++ keys[i]!)).ends g f f.opened
def close (f : Live) : Board :=
  if f.due = [] then (b.oweSigners fun _ => entry 3 f.coin []).ends g f f.positions.length else b.show g f f.due
def abandon : Board := b.run.elim b ({ b with run := none }.close g)

/-- The first coin and the first k attempts and kits leave the free items. -/
def taken (k : ℕ) : Board :=
  { b with coins := b.coins.tail, attempts := b.attempts.drop k, kits := if Three g.profile then b.kits.drop k else b.kits }
/-- A new list on the message in work. -/
def resume : Move Next := match b.task, b.run with
  | some (S, μ), none =>
    let kits := if Three g.profile then b.kits else b.attempts
    let positions := (b.attempts.zip kits).take b.schedule.length.val
    match b.coins.head?.filter fun _ => b.schedule.least.val ≤ positions.length with
    | none => (.ok .empty, b)
    | some coin => match positions.mapM fun x => (b.kept x.1).map fun h => (h.d, x.2) with
      | none => (.error .Used, b.taken g ((positions.takeWhile fun x => (b.kept x.1).isSome).length + 1))
      | some digests =>
        let d := withForm g.profile (listDigest g S μ coin digests) b.index
        let x := (b.taken g positions.length).send g S (formEntry b.index (listEntry g.profile S coin positions))
        (.ok (.list x.1), { x.2 with run := some ⟨coin, positions, d, d, [], [], [], 0, 0, 0, b.index, []⟩
                                     counts := { b.counts with lists := b.counts.lists + 1 } })
  | _, _ => (.error .Order, b)
/-- μ for a context and a message. -/
def muOf (ctx M : Bytes) : Bytes := real.h (bytes g.tr.val ++ (le 1 0 ++ le 1 ctx.length ++ ctx ++ M)) 64
def begin (S : ℕ) (ctx M : Bytes) : Move Next :=
  if 255 < ctx.length then (.error .Malformed, b)
  else if S < 2 ^ g.profile.n.val ∧ (rising S).length = g.profile.t.val ∧ (Fixed g.profile → S = g.profile.signers.val) ∧
      (namedSet g.profile = 0 ∨ namedSet g.profile = S) then
    { b.abandon g with task := some (S, muOf g ctx M) }.resume g
  else (.error .Order, b)

variable (S : ℕ) (μ : Bytes)
/-- The reject keys and the accept keys of the signers that the terms give. In three rounds both are the sums of the terms. -/
def keysOf (x : Ident) (h : Held) (terms : List Bytes) : Option (Option (List Bytes × List Bytes)) := match h.tables with
  | none => let k := (List.range terms.length).map fun j => xorAt terms (32 * j) 32; some (some (k, k))
  | some L => (openKeys g x L terms).map (·.map fun k => ((rising S).map (k.1[·]!), (rising S).map (k.2[·]!)))
/-- Opens the bodies of the next position. -/
def opens (f : Live) (bodies : List Bytes) : Option (Move (Option Pass × Live)) :=
  let i := f.opened
  let x := f.positions[i]!.1
  let b := { b with counts := { b.counts with tested := b.counts.tested + 1 } }
  match b.kept x with
  | none => some (.error .Used, b)
  | some h =>
    let plain := List.zipWith (wrapped f.d i) f.chains bodies
    (keysOf g S x h (cutAt plain 0 (termsBytes g.profile))).map fun
      | none => (.error .Test, b)
      | some keys =>
        let points := ((rising S).zip (keys.2.zip plain)).map fun y => f.unlocked g.profile i y.1 y.2.1 (y.2.2.drop (termsBytes g.profile))
        match response g.profile S points h.e with
        | none => (.ok (none, { f with opened := i + 1, chains := List.zipWith chainRejected f.chains keys.1 }), b)
        | some z => (.ok (some (keys.2, f.picks[i]?.bind (signature g μ z)), { f with opened := i + 1 }),
            { b with counts := { b.counts with passed := b.counts.passed + 1 } })
/-- Opens n bodies from place i on, up to a pass or a refusal. -/
def opensAll (answers : List Bytes) : ℕ → ℕ → Live → Board → Option (Move (Option Pass × Live))
  | 0, _, f, b => some (.ok (none, f), b)
  | n + 1, i, f, b => (b.opens g S μ f (cutAt answers i (bodyBytes g.profile))).bind fun
    | (.ok (none, f), b) => opensAll answers n (i + bodyBytes g.profile) f b
    | x => some x
/-- The chains with those that start in this answer, on d₁ or under a sealed key on the newest digest. -/
def started (f : Live) (answers : List Bytes) : List Bytes := f.chains ++ (List.range (f.keys g.profile)).map fun l =>
  chainStart (if Guarded g.profile then f.d else f.first) (rising S)[l]! (xorAt answers (32 * l) 32)
/-- The answers give the next reply or a pass. -/
def reads (f : Live) (answers : List Bytes) : Option (Move ((Bytes ⊕ Pass) × Live)) :=
  let p := g.profile
  if ¬ Sizes answers p.t.val (f.answerBytes p) then some (.error .Malformed, b)
  else if f.shown = [] then some (.ok (.inl (xorAt answers 0 64), { f with shown := xorAt answers 0 64 }), b)
  else
    let b := { b with counts := { b.counts with bodies := b.counts.bodies + f.bodies p, masked := b.counts.masked + f.masks p } }
    let chains := started g S f answers
    match keeperKeys answers (32 * f.keys p) (f.keepers p) with
    | none => some (.error .Malformed, b)
    | some keys =>
      (opensAll g S μ answers (f.bodies p) (f.bodiesFrom p)
        { f with chains := chains.mapIdx fun j ch => keys[j]?.elim ch (chainKept ch) } b).map fun
      | (.error e, b) => (.error e, b)
      | (.ok (some x, f'), b) => (.ok (.inr x, f'), b)
      | (.ok (none, f'), b) => ((orElse .Malformed (maskedSums answers (f.masksFrom p) (f.masks p))).map (.inl ·, f'), b)
/-- Opens the first parts of the next position, which passes if the accept keys open all zero bytes. -/
def opensHead (f : Live) (heads : List Bytes) : Option (Move (Option (List Bytes) × Live)) :=
  let i := f.opened
  let x := f.positions[i]!.1
  let b := { b with counts := { b.counts with tested := b.counts.tested + 1 } }
  match b.kept x with
  | none => some (.error .Used, b)
  | some h =>
    let plain := List.zipWith (wrapped f.d i) f.chains heads
    (keysOf g S x h (cutAt plain 0 (termsBytes g.profile))).map fun
      | none => (.error .Test, b)
      | some keys =>
        if ∀ y ∈ (rising S).zip (keys.2.zip plain), f.unlocked g.profile i y.1 y.2.1 (y.2.2.drop (termsBytes g.profile)) = List.replicate 8 0 then
          (.ok (some keys.2, { f with opened := i + 1 }), { b with counts := { b.counts with passed := b.counts.passed + 1 } })
        else (.ok (none, { f with opened := i + 1, chains := List.zipWith chainRejected f.chains keys.1 }), b)
def opensHeads (answers : List Bytes) : ℕ → ℕ → Live → Board → Option (Move (Option (List Bytes) × Live))
  | 0, _, f, b => some (.ok (none, f), b)
  | n + 1, i, f, b => (b.opensHead g S f (cutAt answers i (headBytes g.profile))).bind fun
    | (.ok (none, f), b) => opensHeads answers n (i + headBytes g.profile) f b
    | x => some x
/-- Answers with first parts give the next reply, or the accept keys of a pass. -/
def readsHeads (f : Live) (answers : List Bytes) : Option (Move ((Bytes ⊕ List Bytes) × Live)) :=
  let p := g.profile
  let b := { b with counts := { b.counts with bodies := b.counts.bodies + f.bodies p, masked := b.counts.masked + f.masks p } }
  match keeperKeys answers (32 * f.keys p) (f.keepers p) with
  | none => some (.error .Malformed, b)
  | some keys =>
    (opensHeads g S answers (f.bodies p) (f.bodiesFrom p)
      { f with chains := (started g S f answers).mapIdx fun j ch => keys[j]?.elim ch (chainKept ch) } b).map fun
    | (.error e, b) => (.error e, b)
    | (.ok (some x, f'), b) => (.ok (.inr x, f'), b)
    | (.ok (none, f'), b) => ((orElse .Malformed (maskedSums answers (f.headsEnd p) (f.masks p))).map (.inl ·, f'), b)
/-- Respond for each signer, at the position that opened last, after the part of its debt that the message takes. -/
def asksRests (f : Live) (keys : List Bytes) : Move Next :=
  (.ok (.step ((rising S).mapIdx fun i j => paid g.profile b.owed[j]! ++ entry 6 f.coin (le 1 (f.opened - 1) ++ keys[i]!))),
    { b with owed := afterPaying g.profile S b.owed, run := some { f with due := keys } })
/-- The signature that the rests give, if any. Both streams come off from the end of the first parts on. -/
def readsRests (f : Live) (rests : List Bytes) : Except Abort (Option Bytes) := do
  let p := g.profile
  let i := f.opened - 1
  let h ← orElse .Used (b.kept f.positions[i]!.1)
  let whole := List.zipWith (wrapped f.d i) f.chains (rests.map (List.replicate (headBytes p) 0 ++ ·))
  let points := ((rising S).zip (f.due.zip whole)).map fun y => (f.unlocked p i y.1 y.2.1 (y.2.2.drop (termsBytes p))).drop 8
  pure ((response p S points h.e).bind fun z => f.picks[i]?.bind (signature g μ z))
/-- Pick at position i. -/
def pickAt (f : Live) (i : ℕ) : Option (Option Chosen) :=
  (b.kept f.positions[i]!.1).elim (some none) fun h => (shiftOf f.shown f.first i).map (chosen (matrix g) μ h.w)
/-- The next Step, or the end of a list that has opened all its positions or on which Pick fails. -/
def steps (f : Live) (reply : Bytes) : Option (Move Next) := do
  let named := f.named + f.asked
  let asked := min (if f.opened < named then b.schedule.ahead.val else b.schedule.width.val) (f.positions.length - named)
  let found ← (List.range' named asked).mapM (b.pickAt g μ f)
  let f := { f with named, asked, picks := f.picks ++ found.reduceOption }
  if f.opened = f.positions.length ∨ none ∈ found then pure ((b.close g f).resume g) else
  let x := b.send g S (entry 1 f.coin (le 1 asked ++ reply))
  pure (.ok (.step x.1),
    { x.2 with run := some { f with d := stepDigest f.d asked (found.reduceOption.flatMap (challengeBytes ·.pick)) reply } })
/-- A round on a list that sends the index first, once its coin has opened. After rests that it takes the list ends and adds no Show or Close to the debts. At a refusal a Show is owed. -/
def roundCut (f : Live) (answers : List Bytes) : Option (Move Next) :=
  if ¬ Sizes answers g.profile.t.val (f.cutBytes g.profile) then some (.error .Malformed, b.close g f)
  else if f.due = [] then (b.readsHeads g S f answers).bind fun
    | (.error e, b) => some (.error e, b.close g f)
    | (.ok (.inl reply, f), b) => b.steps g S μ f reply
    | (.ok (.inr keys, f), b) => some (b.asksRests g S f keys)
  else some <| match b.readsRests g S μ f answers with
    | .error e => (.error e, b.close g f)
    | .ok (some sig) => (.ok (.signed sig), { b.ends g f f.opened with task := none })
    | .ok none => (b.ends g f f.opened).resume g
/-- A round on the answers of the signers. A refusal closes the list. -/
def round (answers : List Bytes) : Option (Move Next) := match b.task, b.run with
  | some (S, μ), some f => if f.Cuts then { b with run := none }.roundCut g S μ f answers else
    ({ b with run := none }.reads g S μ f answers).bind fun
    | (.error e, b) => some (.error e, b.close g f)
    | (.ok (.inl reply, f), b) => b.steps g S μ f reply
    | (.ok (.inr (keys, some sig), f), b) => some (.ok (.signed sig), { b.show g f keys with task := none })
    | (.ok (.inr (keys, none), f), b) => some ((b.show g f keys).resume g)
  | _, _ => some (.error .Order, b)

/-- The numbers of a usual batch of some attempts: beside the free items and the least list, five kits for each eight attempts that a list
may use in a step with its masks ahead, in whole slots, and a coin for each eight fifths. -/
def usual (attempts : ℕ) : ℕ × ℕ × ℕ :=
  let p := g.profile
  let s := b.schedule
  let used := attempts + b.attempts.length + 1 - s.least.val
  let kits := ceilDiv (used * 5 * (s.width.val + s.ahead.val)) 8 + s.least.val
  (attempts, if Three p then min (ceilDiv (kits - b.kits.length) p.slots.val * p.slots.val) (512 / p.slots.val * p.slots.val) else 0,
    min (max (ceilDiv (used * 5) 8) 1 - b.coins.length) 128)
end Board
/-- The request to all holders on a body, and the name of its batch, which also hashes the names of a move. -/
def requestOn (g : Group) (body : Bytes) (salts : List Bytes) : Bytes := bytes g.kid.val ++ bytes g.setup.val ++
  le 4 (everyone g.profile) ++ le 4 0 ++ le 4 body.length ++ body ++ salts.flatten
def batchName (request : Bytes) (held : Bytes := []) : Bytes := digest "seed-engine/name" (le 4 request.length ++ request ++ held)

/-! ## Readings -/
def idents (v : alloc.vec.Vec view.Name) : List Ident := v.val.map ident
def pairs (l : List (view.Name × view.Name)) : List (Ident × Ident) := l.map fun x => (ident x.1, ident x.2)
def IsHeld (k : coordinator.Kept) (h : Held) : Prop :=
  Below q k.e.val h.e ∧ IsDigits k.w.val h.w ∧ bytes k.d.val = h.d ∧ k.left.map tablesOf = h.tables
def IsStored (s : coordinator.Stored) (x : Stored) : Prop :=
  bytes s.digest.val = x.digest ∧ List.Forall₂ (Option.Rel IsHeld) s.attempts.val x.attempts ∧ s.«open».val = x.left
def IsLive (r : coordinator.Run) (f : Live) : Prop := List.Forall₂ IsChosen r.picks.val f.picks ∧
  f = ⟨ident r.coin, pairs r.positions.val, bytes r.first.val, bytes r.d.val, bytes r.shown.val, r.chains.val.map (bytes ·.val), f.picks,
    r.named.val, r.asked.val, r.opened.val, r.index, owned r.due.val⟩
def tally (c : coordinator.Counts) : Tally := ⟨c.lists.val, c.masked.val, c.bodies.val, c.tested.val, c.passed.val, nats c.spent.val⟩
def next : coordinator.Turn → Next
  | .List m => .list (owned m.val) | .Step m => .step (owned m.val) | .Signed s => .signed (bytes s.val) | .Empty => .empty
/-- The ranges of a list in work. -/
structure FitLive (p : Profile) (f : Live) : Prop where
  order : f.opened ≤ f.named ∧ f.named + f.asked ≤ f.positions.length ∧ f.positions.length ≤ 16 ∧ (¬ Three p → f.opened = f.named)
  picks : f.picks.length = f.named + f.asked
  chains : f.chains.length = if f.opened = 0 then 0 else p.t.val
  shown : f.shown = [] ∧ f.named + f.asked = 0 ∨ f.shown.length = 64
/-- The same after Respond. -/
structure FitDue (p : Profile) (f : Live) : Prop where
  order : 0 < f.opened ∧ f.opened ≤ (if Three p then f.named else f.named + f.asked) ∧ f.named + f.asked ≤ f.positions.length ∧
    f.positions.length ≤ 16
  picks : f.picks.length = f.named + f.asked
  chains : f.chains.length = p.t.val
  shown : f.index ∧ f.shown.length = 64
  due : Sizes f.due p.t.val (keyBytes p)
structure FitBoard (p : Profile) (b : Board) : Prop where
  schedule : Suits b.schedule
  batches : ∀ s ∈ b.batches, 0 < s.left ∧ ∀ h, some h ∈ s.attempts →
    if Three p then h.tables = none else ∃ L ∈ h.tables, FitTables p L
  owed : b.owed.length = p.n.val
  work : ∀ w ∈ b.work, Admits p w.2
  task : ∀ t ∈ b.task, t.1 < 2 ^ p.n.val ∧ (rising t.1).length = p.t.val
  run : ∀ f ∈ b.run, b.task.isSome ∧ if f.due = [] then FitLive p f else FitDue p f
  index : (b.index → Pulls p 4) ∧ ∀ f ∈ b.run, f.index → Pulls p 4
/-- The coordinator holds its group, the table of offsets, the expanded public key and the board b. It holds names of a move only for fixed
signers, and its list in work reads the form of the key and eight zero bytes. -/
structure At (c : Coordinator) (b : Board) : Prop where
  fixed : GroupOn Served c.group ∧ Serves c.terms c.group.profile ∧ HasTable c.table c.group ∧ c.verifier.set = .MlDsa65 ∧
    IsPublic c.verifier (bytes c.group.pk.val) ∧ (¬ Fixed c.group.profile → c.held.val = [])
  plain : b.schedule = c.schedule ∧ b.counts = tally c.counts ∧ [b.attempts, b.kits, b.coins] = c.free.val.map idents ∧
    b.owed = owned c.owed.val ∧ b.work = c.work ∧ b.turn = c.turn.val ∧ b.task = c.task.map fun t => (t.1.val, bytes t.2.val)
  form : b.index = c.index ∧ ∀ r ∈ c.run, r.sealed = (decide (Guarded c.group.profile), decide (Guarded c.group.profile)) ∧ r.zeros.val = 8
  batches : List.Forall₂ IsStored c.batches.val b.batches
  run : Option.Rel IsLive c.run b.run
  fit : FitBoard c.group.profile b
/-- c' holds the board b', and the call has changed nothing else. -/
def Moved (c c' : Coordinator) (b' : Board) : Prop := At c' b' ∧ c'.group = c.group ∧ c'.terms = c.terms ∧ c'.table = c.table ∧
  c'.verifier = c.verifier ∧ (c'.without, c'.held) = (c.without, c.held)
/-- The call gives the answer x.1 in the reading ρ, and moves to the board x.2. -/
def Gave {α β : Type} (ρ : α → β) (c : Coordinator) (x : Move β) (r : core.result.Result α Abort × Coordinator) : Prop :=
  Matches (ρ · = ·) r.1 x.1 ∧ Moved c r.2 x.2
/-- Counts lie under 2^63, and lists and debts under 2^32. -/
def Small (b : Board) : Prop :=
  (∀ x ∈ [b.counts.lists, b.counts.masked, b.counts.bodies, b.counts.tested, b.counts.passed] ++ b.counts.spent, x < 2 ^ 63) ∧
  (∀ l ∈ [b.attempts, b.kits, b.coins], l.length < 2 ^ 32) ∧ b.batches.length < 2 ^ 32 ∧ ∀ o ∈ b.owed, o.length < 2 ^ 32
abbrev sent (v : alloc.vec.Vec U8) : Bytes := bytes v.val
abbrev Messages := Slice (alloc.vec.Vec U8)

/-! ## Claims -/
variable [X : Ext]
/-- **Entries and sums.** -/
def Entries : Prop := Words64 →
  (∀ (kind : U8) x (rest : Slice (Slice U8)), (joined rest).length < 2 ^ 59 →
    coordinator.entry kind x rest ⦃ r => sent r = entry kind.val (ident x) (joined rest) ⦄) ∧
  (∀ p (S : U32) coin (l : Slice (view.Name × view.Name)), l.val.length < 2 ^ 32 →
    coordinator.list_entry p S coin l ⦃ r => sent r = listEntry p S.val (ident coin) (pairs l.val) ⦄) ∧
  (∀ (m : Messages) (i len : Usize), (∀ x ∈ m.val, i.val + len.val ≤ x.val.length) →
    coordinator.xor m i len ⦃ r => sent r = xorAt (owned m.val) i.val len.val ⦄) ∧
  ∀ p, Served p → ∀ (S : U32) (points : Messages) (e : Slice U32) x, (rising S.val).length ≤ points.val.length → Below q e.val x →
    coordinator.response p S points e ⦃ r => Option.Rel (fun v z => Below q v.val z) r (response p S.val (owned points.val) x) ⦄

/-- **A new coordinator, and the calls that read or set a field.** The robust form is refused, and for_named names the signers of all batches. -/
def Fields : Prop := ∀ aes, Real X aes →
  (∀ g t s, GroupOn Loose g → Coordinator.new g t s ⦃ r => match r with
    | .Ok c => At c (fresh s g.profile.n.val) ∧ c.group = g ∧ c.terms = t ∧ c.without.val = 0 ∧ g.profile.firm = false
    | .Err e => e = .Order ∧ ¬ (Serves t g.profile ∧ Suits s ∧ g.profile.firm = false) ⦄) ∧
  (∀ g t s (S : U32), GroupOn Loose g → let g' := { g with profile := { g.profile with guards := .Signers S } }
    Coordinator.for_named g t s S ⦃ r => match r with
      | .Ok c => At c (fresh s g.profile.n.val) ∧ c.group = g' ∧ c.terms = t ∧ c.without.val = 0 ∧ g.profile.guards = .Signers 0#u32 ∧ S.val ≠ 0
      | .Err e => e = .Order ∧ ¬ (g.profile.guards = .Signers 0#u32 ∧ Quorum g.profile S.val ∧ Serves t g.profile ∧ Suits s) ⦄) ∧
  ∀ c b, At c b → Coordinator.impl.schedule c ⦃ s => s = b.schedule ⦄ ∧
    (∀ s, Coordinator.reschedule c s ⦃ Gave id c (if Suits s then (.ok (), { b with schedule := s }) else (.error .Order, b)) ⦄) ∧
    (∀ on, coordinator.levers.Coordinator.index_first c on ⦃
      Gave id c (if Pulls c.group.profile 4 then (.ok (), { b with index := on }) else (.error .Order, b)) ⦄) ∧
    Coordinator.impl.free c ⦃ r => nats r.val = [b.attempts.length, b.kits.length, b.coins.length] ⦄ ∧
    (∀ x, Coordinator.kept c x ⦃ r => Option.Rel IsHeld r (b.kept (ident x)) ⦄) ∧
    Coordinator.ask c ⦃ r c' => owned r.val = b.owed.map (paid c.group.profile) ∧
      Moved c c' { b with owed := b.owed.map (unpaid c.group.profile) } ⦄ ∧
    Coordinator.discard c ⦃ c' => Moved c c' { fresh b.schedule b.owed.length with counts := b.counts, turn := b.turn, index := b.index } ⦄ ∧
    ∀ (attempts : Usize) short, Small b → attempts.val < 2 ^ 32 →
      Coordinator.order c attempts short ⦃ o => (o.attempts.val, o.kits.val, o.coins.val) = b.usual c.group attempts.val ∧
        o.short = short ∧ o.turn.val = b.turn ⦄

/-- **A coordinator for fixed signers** starts on the empty board too. Statement.Second gives its tests and its names. -/
def Enters : Prop := ∀ aes, Real X aes → ∀ g t s n, GroupOn Tabled g →
  Coordinator.for_signers g t s n ⦃ r => ∀ c, r = .Ok c → At c (fresh s g.profile.n.val) ⦄

/-- **A profile that is not valid is refused** by each call that makes a coordinator, on all groups. The refusal is Order, or Malformed on a
group that is not well formed. -/
def OffTable : Prop := Words64 → ∀ (g : Group) t s, ¬ Tabled g.profile →
  let Refused (r : core.result.Result Coordinator Abort) := r = .Err .Order ∨ r = .Err .Malformed ∧ ¬ GroupOn (fun _ => True) g
  Coordinator.new g t s ⦃ Refused ⦄ ∧ (∀ S, Coordinator.for_named g t s S ⦃ Refused ⦄) ∧ ∀ n, Coordinator.for_signers g t s n = .ok (.Err .Order)

/-- **Batches.** The plan and the calls new, round, ended and digest of the relay are taken as they return. All else returns on all salts
and messages. -/
def Batches : Prop := ∀ aes, Real X aes → ∀ c b, At c b → Small b → ∀ m : Messages,
  (∀ o, if Sizes (owned m.val) c.group.profile.n.val 64 then match bodyOf c.group.profile (orderBytes o) with
    | .error e => Coordinator.request c o m ⦃ Gave sent c (.error e, b) ⦄
    | .ok body =>
      let request := requestOn c.group body (owned m.val)
      ∀ x, batch.plan c.group.profile c.terms o = .ok x → match x with
        | .Err e => Coordinator.request c o m ⦃ Gave sent c (.error e, b) ⦄
        | .Ok plan => ∀ id R, bytes id.val = batchName request (bytes c.held.val) → Relay.new plan id = .ok R →
          Coordinator.request c o m ⦃ Gave sent c (.ok request, { b with work := some (R, o) }) ⦄
    else Coordinator.request c o m ⦃ Gave sent c (.error .Malformed, b) ⦄) ∧
  match b.work with
  | none => Coordinator.batch c m ⦃ r c' => r = .Err .Order ∧ c' = c ⦄ ∧ Coordinator.committed c m ⦃ r c' => r = .Err .Order ∧ c' = c ⦄ ∧
    Coordinator.fail c ⦃ c' => c' = c ⦄
  | some (R, o) =>
    (∀ x R' last, Relay.round R m = .ok (x, R') → Relay.ended R' = .ok last → Coordinator.batch c m ⦃ r c' =>
      r = (match x with | .Ok out => .Ok (out, last) | .Err e => .Err e) ∧ Moved c c' { b with work := some (R', o) } ⦄) ∧
    ∀ last γ, Relay.ended R = .ok last → Relay.digest R = .ok γ →
      let b := { b with work := none }
      Coordinator.committed c m ⦃ Gave sent c (if last then b.committed c.group (bytes γ.val) o (owned m.val) else (.error .Order, b)) ⦄ ∧
      Coordinator.fail c ⦃ c' => Moved c c' (if last then b.dropped (bytes γ.val) else b) ⦄

/-- **Lists,** on all messages and answers. -/
def Lists : Prop := ∀ aes, Real X aes → ∀ c b, At c b → Small b →
  (∀ (S : U32) (ctx M : Slice U8), Coordinator.begin c S ctx M ⦃ Gave next c (b.begin c.group S.val (bytes ctx.val) (bytes M.val)) ⦄) ∧
  Coordinator.resume c ⦃ Gave next c (b.resume c.group) ⦄ ∧ Coordinator.abandon c ⦃ c' => Moved c c' (b.abandon c.group) ⦄ ∧
  ∀ (answers : Messages) x, b.round c.group (owned answers.val) = some x → Coordinator.round c answers ⦃ Gave next c x ⦄

omit X in
/-- **A given signature verifies.** Only a round gives one, and Algorithm 3 accepts it on the context and the message of begin. No call
but begin sets a message. -/
def Verifies : Prop := ∀ g (b : Board), GroupOn Served g →
  (∀ answers sig b', b.round g answers = some (.ok (.signed sig), b') → b'.task = none ∧ ∀ S ctx M, ctx.length ≤ 255 →
    b.task = some (S, Board.muOf g ctx M) → Fips204.verify ml65 real used (bytes g.pk.val) M sig ctx = some (some true)) ∧
  (∀ answers x, b.round g answers = some x → x.2.task = b.task ∨ x.2.task = none) ∧
  (b.resume g).2.task = b.task ∧ (b.abandon g).task = b.task ∧ (∀ sig, (b.resume g).1 ≠ .ok (.signed sig)) ∧
  ∀ S ctx M, (∀ sig, (b.begin g S ctx M).1 ≠ .ok (.signed sig)) ∧
    ((b.begin g S ctx M).2.task = b.task ∨ ctx.length ≤ 255 ∧ (b.begin g S ctx M).2.task = some (S, Board.muOf g ctx M))

omit X in
/-- The items that are free or listed: attempts (0), kits (1) and coins (2). -/
def Board.unspent (g : Group) (b : Board) : List (ℕ × Ident) := b.attempts.map (0, ·) ++ b.kits.map (1, ·) ++ b.coins.map (2, ·) ++
  b.run.elim [] fun f => (2, f.coin) :: f.positions.flatMap fun x => (0, x.1) :: if Three g.profile then [(1, x.2)] else []
omit X in
/-- The books agree. No item is free or listed twice. Each batch counts its items that are not spent. Each such item has its batch, so
a batch is dropped only when all its items are spent, and each such attempt is kept. -/
structure Books (g : Group) (b : Board) : Prop where
  once : (b.unspent g).Nodup ∧ (b.batches.map (·.digest)).Nodup
  left : ∀ s ∈ b.batches, s.left = (b.unspent g).countP (·.2.1 = s.digest)
  held : ∀ x ∈ b.unspent g, (∃ s ∈ b.batches, s.digest = x.2.1) ∧ (x.1 = 0 → (b.kept x.2).isSome)
  turn : if Three g.profile ∧ ¬ Spreads g.profile then b.turn = 0 else b.turn < g.profile.n.val
omit X in
/-- What b' keeps of an attempt, b has kept. -/
def Fades (b b' : Board) : Prop := ∀ x h, b'.kept x = some h → b.kept x = some h
omit X in
/-- **The books stay in order** in all calls, and what is kept of an attempt changes only by erasure while its batch is held. The digest of a
batch that was dropped is new again. No call on a list refuses an item as used, and a usual batch of up to 128 attempts is admitted or names no attempt and no kit. -/
def Keeps : Prop := ∀ g : Group, Served g.profile → (∀ s, Books g (fresh s g.profile.n.val)) ∧ ∀ b, FitBoard g.profile b → Books g b →
  (∀ s owed work counts index, Books g { b with schedule := s, owed, work, counts, index }) ∧
  Books g { fresh b.schedule b.owed.length with counts := b.counts, turn := b.turn, index := b.index } ∧
  (∀ γ o m, Admits g.profile o → Books g (b.committed g γ o m).2 ∧ (¬ New b γ → b.committed g γ o m = (.error .Used, b)) ∧
    ∀ x : Ident, x.1 ≠ γ → (b.committed g γ o m).2.kept x = b.kept x) ∧
  (Books g (b.abandon g) ∧ Fades b (b.abandon g)) ∧
  (∀ x, (x = b.resume g ∨ (∃ S ctx M, x = b.begin g S ctx M) ∨ ∃ answers, b.round g answers = some x) →
    Books g x.2 ∧ x.1 ≠ .error .Used ∧ Fades b x.2) ∧
  ∀ o : Order, o.attempts.val ≤ 128 → (o.attempts.val, o.kits.val, o.coins.val) = b.usual g o.attempts.val → o.turn.val = b.turn →
    Admits g.profile o ∨ o.attempts.val + o.kits.val = 0

/-- **The premises can be met** on each group, for a new coordinator and for one that holds items. There begin sends a List, a round
on no answers is refused, and a round on T answers of 64 bytes gives a Step if Pick passes on the commitment 0. -/
def Met : Prop := ∀ aes, Real X aes → ∀ g, FitGroup g → (∃ c s, At c (fresh s g.profile.n.val) ∧ Small (fresh s g.profile.n.val) ∧ c.group = g) ∧
  ∃ c b S m b' b'', At c b ∧ Small b ∧ Books g b ∧ c.group = g ∧ S < 2 ^ 32 ∧ b.begin g S [] [] = (.ok (.list m), b') ∧ Small b' ∧
    b'.round g [] = some (.error .Malformed, b'') ∧ ∀ answers, Sizes answers g.profile.t.val 64 → ∀ f ∈ b'.run,
      ∀ y ∈ shiftOf (xorAt answers 0 64) f.first 0, (chosen (matrix g) (Board.muOf g [] []) 0 y).isSome →
        ∃ out b₁, b'.round g answers = some (.ok (.step out), b₁)

end Refine.Frazil.Desk
