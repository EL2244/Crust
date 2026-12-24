import Refine.Frazil.Statement.Commit
import Refine.Frazil.Statement.List
import Refine.SeedEngine.Statement.Name
import Rust.FrazilRun.Funs.Party
/-! # A holder: batches, Commit, entries and the rules on items

Sections 4 to 6, 8 and 10 to 12 of specs/frazil.md, with fixed signers as in section 3 of specs/moulin-on-coverings.md. The calls of a batch are taken as they return, and Statement.Batch says what they
compute. Signing is a machine on memory and open lists. It has no value if a stream holds too few good strings. -/
noncomputable section
namespace Refine.Frazil.Holder
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil Refine.SeedEngine Classical
open frazil.profile (Profile)
open frazil.party (Party Approval Announcement)
open frazil.stock (Held Mark)
open seed_engine (Abort)
open Common (Bytes)

/-! ## Entries -/
structure Memory where (store : Store) (lists : List Opened)
def memory (P : Party) : Memory := ⟨P.stock.val, P.lists.val.map opened⟩
def need (c : Prop) (e : Abort) : Except Abort Unit := if c then .ok () else .error e
/-- Byte number i, and the short name at the start of some bytes. -/
def byteAt (b : Bytes) (i : ℕ) : ℕ := (b.getD i 0).val
def shortName (b : Bytes) : Ident := (b.take 8, number ((b.drop 8).take 2))
/-- The bytes are empty, or start an entry that has an answer: List (0 or 5), Step (1) or Respond (6). -/
def Last (b : Bytes) : Prop := byteAt b 0 < 2 ∨ byteAt b 0 = 5 ∨ byteAt b 0 = 6
/-- The items of one position are freed or spent. A masked kit is spent. -/
def leave (p : Profile) (frees : Prop) (s : Store) (x : Ident × Ident) : Store :=
  let k : Option Mark := if frees then some .Free else none
  if Three p then (s.markAttempt x.1 k).markKit x.2 (if s.kitMark x.2 = some .Masked then none else k) else s.markAttempt x.1 k
/-- The list is forgotten. It frees the positions from keep on, and spends all else. -/
def forget (p : Profile) (keep : ℕ) (s : Store) (o : Opened) : Store :=
  (o.positions.zipIdx.foldl (fun s x => leave p (keep ≤ x.2) s x.1) s).sweep
/-- The list names what a Spend hits. -/
def Named (p : Profile) (x : Ident) (kind : ℕ) (o : Opened) : Prop :=
  let hits (y : Ident) (k : ℕ) := x.1 <+: y.1 ∧ (kind = 3 ∨ kind = k ∧ y.2 = x.2)
  hits o.coin 2 ∨ ∃ y ∈ o.positions, hits y.1 0 ∨ Three p ∧ hits y.2 1
/-- The bytes begin the own accept key, filled to 64 bytes, of a position whose body was sent. -/
def Accepts (o : Opened) (i : ℕ) (key : Bytes) : Prop := ∃ a ∈ o.accept[i]?, key <+: a

namespace Memory
variable (p : Profile) (m : Memory)
/-- The last digest of a held batch begins with the first eight bytes of g. -/
def Has (g : Bytes) : Prop := ∃ h ∈ m.store, g.take 8 <+: bytes h.digest.val
/-- The first open list on a coin with this short name. -/
def find (x : Ident) : Option ℕ := m.lists.findIdx? fun o => x.1 <+: o.coin.1 ∧ o.coin.2 = x.2
def close (i keep : ℕ) : Memory := m.lists[i]?.elim m fun o => ⟨forget p keep m.store o, m.lists.eraseIdx i⟩
/-- Closes the lists that meet a test, in order. A list has at most 16 positions, so nothing is freed. -/
def closeAll (hit : Opened → Prop) : Memory := ⟨(m.lists.filter hit).foldl (forget p 16) m.store, m.lists.filter (¬ hit ·)⟩
def spend (x : Ident) (kind : ℕ) : Memory :=
  let m := m.closeAll p (Named p x kind)
  ⟨((m.store.batch x.1).elim m.store (m.store.spend · kind x.2)).sweep, m.lists⟩
/-- The bytes are a whole Show with all bytes of the accept key of its position. -/
def Shows (b : Bytes) : Prop := byteAt b 0 = 2 ∧ 12 + keyBytes p ≤ b.length ∧
  ∃ i ∈ m.find (shortName (b.drop 1)), ∃ o ∈ m.lists[i]?, Accepts o (byteAt b 11) ((b.drop 12).take (keyBytes p))
/-- The first entry, of kind Show (2), Close (3) or Spend (4): its length or a refusal, and the new memory. -/
def entry (b : Bytes) : Except Abort ℕ × Memory :=
  let kind := byteAt b 0
  let len := if kind = 2 then 12 + keyBytes p else if kind = 4 then 12 else 11
  let x := shortName (b.drop 1)
  if 4 < kind ∨ b.length < len ∨ kind = 4 ∧ 3 < byteAt b 11 then (.error .Malformed, m)
  else if kind = 4 then (.ok len, m.spend p x (byteAt b 11))
  else (m.find x).elim (.ok len, m) fun i =>
    if m.Shows p b then (.ok len, m.close p i (byteAt b 11 + 1)) else (if kind = 2 then .error .Test else .ok len, m.close p i 16)
/-- At most n such entries, up to the first refusal. It gives the bytes that follow them. -/
def settle : ℕ → Memory → Bytes → Except Abort Bytes × Memory
  | 0, m, b => (if Last b then .ok b else .error .Malformed, m)
  | n + 1, m, b => if Last b then (.ok b, m) else
    match m.entry p b with
    | (.ok len, m') => settle n m' (b.drop len)
    | (.error e, m') => (.error e, m')

/-- The items for each position. -/
def each : ℕ := if Three p then 2 else 1
/-- The coin and the items of the positions, from the bytes after S. -/
def names (b : Bytes) : Except Abort (List Ident) := do
  let β := byteAt b 0
  let n := byteAt b (1 + 8 * β)
  need (1 ≤ n ∧ n ≤ 16 ∧ b.length = 2 + 8 * β + 3 * (1 + each p * n)) .Malformed
  (List.range (1 + each p * n)).mapM fun i => do
    let item := b.drop (2 + 8 * β + 3 * i)
    need (byteAt item 0 < β) .Malformed
    let h ← orElse .Used (m.store.held ((b.drop (1 + 8 * byteAt item 0)).take 8))
    pure (bytes h.digest.val, number ((item.drop 1).take 2))
def pairs (l : List Ident) : List (Ident × Ident) :=
  (List.range ((l.length - 1) / each p)).map fun i => (l[1 + each p * i]!, l[each p * (i + 1)]!)
/-- All items are held and free, and those of one kind are distinct. -/
def Offers (l : List (Ident × Ident)) : Prop := (∀ x ∈ l, m.store.attemptMark x.1 = some .Free) ∧ (l.map (·.1)).Nodup ∧
  (Three p → (∀ x ∈ l, m.store.kitMark x.2 = some .Free) ∧ (l.map (·.2)).Nodup)
def listed (s : Store) (x : Ident × Ident) : Store :=
  if Three p then (s.markAttempt x.1 (some .Listed)).markKit x.2 (some .Listed) else s.markAttempt x.1 (some .Listed)
/-- The open list on the coin that a refused List names is closed. -/
def closeNamed (b : Bytes) : Memory :=
  let i := 6 + 8 * byteAt b 4
  if i + 3 ≤ b.length ∧ byteAt b i < byteAt b 4 then
    (m.find ((b.drop (5 + 8 * byteAt b i)).take 8, number ((b.drop (i + 1)).take 2))).elim m (m.close p · 16)
  else m

variable (aes : Cipher) (s : list.Signer)
/-- List: the tests in order, and then the answer and the new memory. The list waits, or sends the index first, only if this is asked. -/
def start (A : Approval) (b : Bytes) (waits : Bool := false) (index : Bool := false) : Except Abort (Bytes × Memory) := do
  let g := s.share.group
  let S := number (b.take 4)
  need (4 ≤ b.length) .Malformed
  need (Signs g.profile s.share.me.val S ∧ A.key = (g.kid, g.tr) ∧ A.signers.val = S ∧ m.lists.length < 64) .Order
  let l ← m.names g.profile (b.drop 4)
  need (m.store.Serve l S) .Used
  let coin := l[0]!
  let positions := pairs g.profile l
  let h ← orElse .Used (m.store.held coin.1)
  need (m.store.FreeCoin coin ∧ m.Offers g.profile positions) .Used
  let x := starts aes s S (bytes A.mu.val) coin (bytes h.rid.val) positions
    (positions.map fun y => (((m.store.attempt y.1).map (bytes ·.1.d.val)).getD [], y.2)) waits index
  pure (x.2, ⟨(positions.foldl (listed g.profile) (m.store.change coin.1 (coinSpent coin.2))).sweep, m.lists ++ [x.1]⟩)
/-- Step. A refusal on an open list closes it, unless the list waits, a body is due and the tests pass. -/
def advance (b : Bytes) : Option (Except Abort Bytes × Memory) :=
  let p := s.share.group.profile
  if b.length < 10 then some (.error .Malformed, m) else
  match (m.find (shortName b)).bind fun i => m.lists[i]?.map (i, ·) with
  | none => some (.error .Used, m)
  | some (i, o) =>
    if b.length = 10 then some (.error .Malformed, m.close p i 16) else
    if o.HoldsBack p (byteAt b 10) ∧ o.Tested (byteAt b 10) (b.drop 11) then some (.error .Order, m) else
    (o.step aes s m.store (byteAt b 10) (b.drop 11)).run.map fun
      | .ok y => (.ok y.1, ⟨y.2.2, m.lists.set i y.2.1⟩)
      | .error e => (.error e, m.close p i 16)
/-- Respond. It acts as a Show, and gives the rest of the position if the key is accepted. -/
def rest (b : Bytes) : Except Abort Bytes × Memory :=
  let p := s.share.group.profile
  if b.length < 10 then (.error .Malformed, m) else
  match (m.find (shortName b)).bind fun i => m.lists[i]?.map (i, ·) with
  | none => (.error .Used, m)
  | some (i, o) =>
    if b.length ≠ 11 + keyBytes p ∨ ¬ o.index then (.error .Malformed, m.close p i 16)
    else if Accepts o (byteAt b 10) (b.drop 11) then (.ok (o.rests[byteAt b 10]?.getD []), m.close p i (byteAt b 10 + 1))
    else (.error .Test, m.close p i 16)
/-- A message: entries that show, close or spend, and then at most one List (0), Step (1), List with the index first (5) or Respond (6).
The last two need (I). -/
def sign (A : Option Approval) (b : Bytes) (waits : Bool := false) : Option (Except Abort Bytes × Memory) :=
  match m.settle s.share.group.profile 1024 b with
  | (.error e, m) => some (.error e, m)
  | (.ok [], m) => some (.ok [], m)
  | (.ok (kind :: b), m) =>
    if kind = 1 then m.advance aes s b
    else if kind ≠ 0 ∧ ¬ Pulls s.share.group.profile 4 then some (.error .Malformed, m)
    else if kind = 6 then some (m.rest s b) else
    match A.elim (.error .Order) (m.start aes s · b waits (kind = 5)) with
    | .ok x => some (.ok x.1, x.2)
    | .error e => some (.error e, m.closeNamed s.share.group.profile b)
/-- The same with an announcement. A profile without the option reads the message as one with no approval. -/
def announce (A : Approval) (b : Bytes) : Option (Except Abort Bytes × Memory) :=
  m.sign aes s (if s.share.group.profile.late then some A else none) b true
/-- The late approval ends the wait of the first list that has this d₁, S and μ. -/
def approve (A : Approval) (d : Bytes) : Except Abort Unit × Memory :=
  match m.lists.findIdx? (·.Lacks d A.signers.val (bytes A.mu.val)) with
  | some i => if A.key = (s.share.group.kid, s.share.group.tr) then (.ok (), ⟨m.store, m.lists.modify i ({ · with waits := false })⟩)
    else (.error .Order, m)
  | none => (.error .Order, m)
/-- Closes the first list with this d₁, and says whether none of its bodies had left. -/
def decline (d : Bytes) : Bool × Memory := match (m.lists.findIdx? (·.first = d)).bind fun i => m.lists[i]?.map (i, ·) with
  | some (i, o) => (o.accept = [], m.close p i 16)
  | none => (false, m)
end Memory

/-! ## What a party keeps -/
/-- Open lists hold their items alone. A kit is masked just if Pick has run on its position. -/
structure Owned (p : Profile) (m : Memory) : Prop where
  names : ∀ o ∈ m.lists, ∀ x ∈ o.positions, x.1.1.length = 64 ∧ x.2.1.length = 64
  attempts : (m.lists.flatMap (·.positions.map (·.1))).Nodup ∧ ∀ o ∈ m.lists, ∀ x ∈ o.positions, m.store.attemptMark x.1 = some .Listed
  kits : Three p → (m.lists.flatMap (·.positions.map (·.2))).Nodup ∧ ∀ o ∈ m.lists, ∀ x ∈ o.positions.zipIdx,
    m.store.kitMark x.1.2 = some (if x.2 < o.picks.length then .Masked else .Listed)
structure FitMemory (p : Profile) (j : ℕ) (m : Memory) : Prop where
  store : FitStock p m.store
  lists : m.lists.length ≤ 64 ∧ ∀ o ∈ m.lists, FitList p j o
  owned : Owned p m
/-- A party with seeded keys. With fixed signers it holds the lanes of a signer, so helpers are left out. named is the set of signers
that its last batch named. -/
structure FitParty (P : Party) : Prop where
  signer : ServedSigner P.signer
  memory : FitMemory P.signer.share.group.profile P.signer.share.me.val (memory P)
  room : P.work.isSome → P.stock.val.length < 64
  named : let p := P.signer.share.group.profile; if Naming p then P.work.isSome → Quorum p P.named.val else P.named.val = 0
/-- P' is P with the memory m. -/
def With (P P' : Party) (m : Memory) : Prop := P' = { P with stock := P'.stock, lists := P'.lists } ∧ memory P' = m ∧ FitParty P'

/-! ## Batches -/
/-- All tests on a request, in order. It also gives the signers that the body names, which the caller must have admitted. -/
def admitted (P : Party) (b : Bytes) : Except Abort (seed_engine.name.Salt × seed_engine.name.Request × items.Order × ℕ) := do
  let p := P.signer.share.group.profile
  let s ← orElse .Order P.salt
  need P.work.isNone .Order
  let r ← if h : ∃ r, Formed r ∧ requestBytes r = b then .ok h.choose else .error .Malformed
  need (SeedEngine.Admits r P.signer.keys s) .Order
  let x ← asked p (bytes r.body.val)
  let o ← orderOf x.1 x.2
  need (namedSet x.1 = 0 ∨ namedSet x.1 ∈ nats P.admitted.val) .Order
  need (r.preparers.val = everyone p ∧ r.outsiders.val = 0 ∧ P.stock.val.length < 64) .Order
  pure (s, r, o, namedSet x.1)
/-- What the name of a batch hashes beside its request: the names of the move, or nothing. -/
def heldBytes (s : list.Signer) : Bytes := s.second.elim [] fun x => le 4 x.2.names.signers.val ++ bytes x.2.names.setup.val ++ bytes x.2.names.last.val
/-- Commit: both parts of all attempts, and in two rounds the tables, bundles and rows with the own keys. A sealed key first gives each
attempt its private seed. -/
def committed (aes : Cipher) (s : list.Signer) (made : items.Made) (fresh : Bytes) : Option (Bytes × List (List Bytes)) :=
  let made := (ownOf s.share s.keys).elim made fun x => seeded s.share x.2 made
  let layer := layerKeys s.keys (bytes s.share.group.kid.val)
  let x : Garbling := ⟨s.share, layer, ofBatch aes (seedKeys s) (bytes made.rid.val), made, fresh⟩
  (commitMessage s.share layer (bytes made.digest.val) fresh made.nonces.val).bind fun u =>
    if Three s.share.group.profile then some (u, []) else x.message.map fun v => (u ++ v, x.keys)
/-- The batch that is held after Commit. Its attempts wait, its kits and coins are free, and the verdict bits of two rounds are erased. -/
structure Stocked (p : Profile) (made : items.Made) (keys : List (List Bytes)) (h : Held) : Prop where
  names : h.digest = made.digest ∧ h.rid = made.rid ∧ h.turn = made.order.turn ∧ h.steps.val = made.steps
  attempts : h.attempts.val.length = made.attempts.val.length ∧ ∀ a : ℕ, ∀ y ∈ made.attempts.val[a]?, ∃ x : stock.Ready, h.attempts.val[a]? = some (some x) ∧
    x.data = y ∧ x.w.val = [] ∧ bytes x.d.val = List.replicate 64 0 ∧ x.mark = .Sent ∧
    if Three p then x.kit = none ∧ asKeys x.keys.val = List.replicate 2 (List.replicate 64 0)
    else x.kit = made.kits.val[a]?.map ({ · with bits := .new U8 }) ∧ asKeys x.keys.val = keys[a]!
  kits : h.kits.val = if Three p then made.kits.val.map fun k => some (k, .Free) else []
  coins : h.coins.val = List.replicate made.order.coins.val true
/-- Each attempt that waits takes its 2,688 bytes as w*, with d_a, and becomes free. -/
def Took (h : Held) (b : Bytes) (h' : Held) : Prop := h' = { h with attempts := h'.attempts } ∧
  h'.attempts.val.length = h.attempts.val.length ∧ ∀ a : ℕ, ∀ x ∈ h.attempts.val[a]?, let w := (b.drop (2688 * a)).take 2688
    match x.filter (·.mark = .Sent) with
    | none => h'.attempts.val[a]? = some x
    | some x => ∃ y : stock.Ready, h'.attempts.val[a]? = some (some y) ∧ y = { x with w := y.w, d := y.d, mark := .Free } ∧
        nats y.w.val = split 14 1536 (number w) ∧ bytes y.d.val = attemptDigest (bytes h.digest.val, a) w

/-! ## Claims -/
variable [X : Ext]
abbrev Sent (v : alloc.vec.Vec U8) (b : Bytes) : Prop := bytes v.val = b

/-- The call of the engine for a salt, with the keys after it. A sealed key hands in σ. -/
def nextSalt (s : list.Signer) (fresh : Digest) : Result (core.result.Result seed_engine.name.Salt Abort × seed_engine.keys.Keys) :=
  match s.sealed with
  | some x => seed_engine.name.Salt.sealed s.keys s.share.group.kid x.digest fresh
  | none => (fun y => (.Ok y, s.keys)) <$> seed_engine.name.Salt.draw s.keys s.share.group.kid fresh

/-- **Approvals, new parties and counts.** A new party holds nothing and has admitted no set, and its keys lie on the family of its row.
The robust form is refused. -/
def Starts : Prop := ∀ aes, Real X aes →
  (∀ g S (ctx M : Slice U8), Approval.new g S ctx M ⦃ r => (r.isSome ↔ ctx.val.length ≤ 255) ∧ ∀ A ∈ r, A.key = (g.kid, g.tr) ∧ A.signers = S ∧
    bytes A.mu.val = Fips204.real.h (bytes g.tr.val ++ (le 1 0 ++ le 1 ctx.val.length ++ bytes ctx.val ++ bytes M.val)) 64 ⦄) ∧
  (∀ on sh k, ShareOn Loose sh → EitherBy on k → Seeded k → Party.new sh k ⦃ r => match r with
    | .Ok P => FitParty P ∧ P.signer.share = sh ∧ P.signer.keys = k ∧ P.signer.without = (0#u64, 0#u64) ∧ P.salt = none ∧ P.work = none ∧
        memory P = ⟨[], []⟩ ∧ P.used.val = 0 ∧ OnFamily k sh.group.profile ∧ sh.group.profile.firm = false ∧ P.named.val = 0 ∧ P.admitted.val = [] ∧
        P.drawn.val = []
    | .Err e => e = .Order ∧ ¬ (OnFamily k sh.group.profile ∧ MadeOn sh k ∧ sh.group.profile.firm = false) ⦄) ∧
  ∀ P, FitParty P → Party.group P ⦃ g => g = P.signer.share.group ⦄ ∧ Party.impl.used P ⦃ r => r = P.used ⦄ ∧
    (∀ sets, Party.admit P sets ⦃ P' => P' = { P with admitted := P'.admitted } ∧ P'.admitted.val = sets.val ∧ FitParty P' ⦄) ∧ Party.held P ⦃ r =>
    nats r.val = (List.range 3).map (fun i => (P.stock.val.map fun h => (counts h)[i]!).sum) ++ [P.lists.val.length] ⦄

/-- **Salt and Join.** The keys count a sealed salt. A salt that equals the one before is refused. A refusal of the tests on a request changes nothing. If the batch does not start, the salt is lost. The claim on
join holds while the count of attempts lies under 2^64 - 128. -/
def Joins : Prop := Words64 → ∀ P, FitParty P →
  (∀ fresh (b : Slice U8) s keys, nextSalt P.signer fresh = .ok (s, keys) →
    let x := (memory P).settle P.signer.share.group.profile 1024 (bytes b.val)
    Party.impl.salt P fresh b ⦃ r P' =>
      if P.work.isSome then r = .Err .Order ∧ P' = P
      else if x.1 = .ok [] then match s with
        | .Ok s => if s.bytes.val = P.drawn.val then r = .Err .Used ∧ With { P with signer := { P.signer with keys } } P' x.2
          else ∃ v, r = .Ok v ∧ v.val = s.bytes.val ∧ With { P with salt := some s, drawn := v, signer := { P.signer with keys } } P' x.2
        | .Err e => r = .Err e ∧ With P P' x.2
      else r = .Err (match x.1 with | .ok _ => .Malformed | .error e => e) ∧ With P P' x.2 ⦄) ∧
  ∀ b : Slice U8, P.used.val + 128 < 2 ^ 64 → match admitted P (bytes b.val) with
    | .error e => Party.join P b ⦃ r P' => r = .Err e ∧ P' = P ⦄
    | .ok (s, q, o, S) => ∀ (held : Slice U8) x, bytes held.val = heldBytes P.signer →
      batch.Batch.start P.signer.share P.signer.keys s (q, held) o P.signer.without = .ok x → Party.join P b ⦃ r P' =>
        FitParty P' ∧ match x with
        | .Ok (B, out) => r = .Ok out ∧ P' = { P with salt := none, work := some B, used := P'.used, named := P'.named } ∧
            P'.used.val = P.used.val + o.attempts.val ∧ P'.named.val = S
        | .Err e => r = .Err e ∧ P' = { P with salt := none } ⦄

/-- **Rounds, Verdict and Commit.** Each refusal of the batch ends it, and so does the verdict, so Commit goes out once. A batch whose last digest
begins as that of a held one is refused. With fixed signers the claim on Commit asks for a signer whose second keys have its number. A batch keeps the signers that it named, and another holder keeps
nothing of it. -/
def Rounds : Prop := ∀ aes, Real X aes → ∀ P (b : Slice U8) fresh, FitParty P → let s := P.signer
  FitParty { P with work := none } ∧ Party.abandon P ⦃ P' => P' = { P with work := none } ⦄ ∧
  (P.work = none → Party.step P b ⦃ r P' => r = .Err .Order ∧ P' = P ⦄ ∧ Party.verdict P fresh b ⦃ r P' => r = .Err .Order ∧ P' = P ⦄ ∧
    Party.waits_for_verdict P ⦃ r => r = false ⦄) ∧
  ∀ B, P.work = some B → Party.waits_for_verdict P = batch.Batch.waits_for_verdict B ∧
    (∀ x B', batch.Batch.step B s.share (s.keys, seedKeys s) b = .ok (x, B') → Party.step P b ⦃ r P' => r = x ∧ FitParty P' ∧
      P' = { P with work := match x with | .Ok _ => some B' | .Err _ => none } ⦄) ∧
    ∀ x, batch.Batch.finish B s.share b = .ok x → match x with
      | .Err e => Party.verdict P fresh b ⦃ r P' => r = .Err e ∧ P' = { P with work := none } ⦄
      | .Ok made => if (memory P).Has (bytes made.digest.val) then Party.verdict P fresh b ⦃ r P' => r = .Err .Used ∧ P' = { P with work := none } ⦄ else
        FitMade s.share.group.profile s.share.me.val made → (seedKeys s).me = s.share.me →
        (Fixed s.share.group.profile → s.share.group.profile.signers.val.testBit s.share.me.val) → ∀ y ∈ committed aes s made (bytes fresh.val),
        Party.verdict P fresh b ⦃ r P' => (∃ v, r = .Ok v ∧ Sent v y.1) ∧ ∃ h, Stocked s.share.group.profile made y.2 h ∧ h.signers = P.named ∧
          With { P with work := none } P' ⟨P.stock.val ++ if P.named.val = 0 ∨ P.named.val.testBit s.share.me.val then [h] else [],
            (memory P).lists⟩ ⦄

/-- **The commitment is taken once,** on all bytes. A second message of the same length passes, and changes nothing. -/
def Takes : Prop := Words64 → ∀ P (b : Slice U8), FitParty P → let m : Store := P.stock.val
  Party.take P b ⦃ r P' => match (m.batch ((bytes b.val).take 8)).bind fun i => m[i]?.map (i, ·) with
    | none => r = .Err (if b.val.length < 8 then .Malformed else .Used) ∧ P' = P
    | some (i, h) => if b.val.length = 8 + 2688 * h.attempts.val.length then
        r = .Ok () ∧ ∃ h', Took h ((bytes b.val).drop 8) h' ∧ With P P' ⟨m.set i h', (memory P).lists⟩
      else r = .Err .Malformed ∧ P' = P ⦄

/-- **Signing,** on all messages and approvals. -/
def Signing : Prop := ∀ aes, Real X aes → ∀ P, FitParty P →
  Party.withdraw P ⦃ P' => With P P' ((memory P).closeAll P.signer.share.group.profile fun _ => True) ⦄ ∧
  Party.discard P ⦃ P' => With { P with work := none } P' ⟨[], []⟩ ⦄ ∧
  ∀ A (b : Slice U8) x m, (memory P).sign aes P.signer A (bytes b.val) = some (x, m) → Party.sign P A b ⦃ r P' => Matches Sent r x ∧ With P P' m ⦄

/-- **A showing takes the whole key.** On bytes of any length, the step behind Show passes on all bytes of the accept key alone. -/
def Showing : Prop := ∀ P (i n : Usize) (key : Slice U8), FitParty P → ∀ o ∈ (memory P).lists[i.val]?,
  let p := P.signer.share.group.profile; let c := key.val.length = keyBytes p ∧ Accepts o n.val (bytes key.val)
  Party.show P i n key ⦃ r P' => r = (if c then .Ok () else .Err .Test) ∧ With P P' ((memory P).close p i.val (if c then n.val + 1 else 16)) ⦄

/-- **Late approval,** on all messages, announcements, approvals and names of lists. -/
def Late : Prop := ∀ aes, Real X aes →
  (∀ g S ctx M, Announcement.new g S ctx M = Approval.new g S ctx M) ∧ ∀ P, FitParty P → let s := P.signer
  Party.waiting P ⦃ r => r.val.map waitingNames = ((memory P).lists.filter (·.waits)).map fun o => (o.first, o.mu, o.signers, o.coin) ⦄ ∧
  (∀ A (b : Slice U8) x m, (memory P).announce aes s A (bytes b.val) = some (x, m) →
    Party.announce P A b ⦃ r P' => Matches Sent r x ∧ With P P' m ⦄) ∧
  ∀ d : Digest, (∀ A, let x := (memory P).approve s A (bytes d.val)
    Party.approve P A d ⦃ r P' => Matches (· = ·) r x.1 ∧ With P P' x.2 ⦄) ∧
    let x := (memory P).decline s.share.group.profile (bytes d.val)
    Party.decline P d ⦃ r P' => r = x.1 ∧ With P P' x.2 ⦄

/-! ## The rules on items -/
/-- h' holds no item that h does not hold. Marks of attempts stay or move by A, and those of kits by K. -/
structure Later (A K : Mark → Mark → Prop) (h' h : Held) : Prop where
  names : h'.digest = h.digest ∧ h'.rid = h.rid ∧ h'.turn = h.turn ∧ h'.steps = h.steps
  signers : h'.signers = h.signers
  attempts : ∀ (i : ℕ) a', h'.attempts.val[i]? = some (some a') →
    ∃ a, h.attempts.val[i]? = some (some a) ∧ a' = { a with mark := a'.mark } ∧ (a'.mark = a.mark ∨ A a.mark a'.mark)
  kits : ∀ (i : ℕ) k', h'.kits.val[i]? = some (some k') → ∃ k, h.kits.val[i]? = some (some k) ∧ k'.1 = k.1 ∧ (k'.2 = k.2 ∨ K k.2 k'.2)
  coins : ∀ i : ℕ, h'.coins.val[i]? = some true → h.coins.val[i]? = some true
/-- The batches of m' are batches of m, in order and at a later time. -/
def Follows (A K : Mark → Mark → Prop) (m m' : Memory) : Prop := List.SublistForall₂ (Later A K) m'.store m.store
/-- The move from a to b, if c holds. -/
def move (c : Prop) (a b : Mark) : Mark → Mark → Prop := fun x y => c ∧ x = a ∧ y = b
/-- No mark moves. -/
def Erases (m m' : Memory) : Prop := Follows (fun _ _ => False) (fun _ _ => False) m m'

/-- **Marks move by the rules of section 8.** Among Spend, Close and Show only a true Show frees items, and these are listed ones. Bound says the same of
Respond. List takes free items, Step masks listed kits, and Spend and Close erase. So a whole message leaves waiting attempts and masked kits as they are or
spends them. Open lists keep their items to themselves. Batches are compared by their places, and Final compares names. -/
def Rules : Prop := ∀ aes (s : list.Signer) m, let p := s.share.group.profile; let j := s.share.me.val
  FitMemory p j m → ∀ b : Bytes,
  (let f := move (m.Shows p b) .Listed .Free; Follows f f m (m.entry p b).2 ∧ FitMemory p j (m.entry p b).2) ∧
  (∀ hit, Erases m (m.closeAll p hit) ∧ FitMemory p j (m.closeAll p hit)) ∧ (Erases m (m.closeNamed p b) ∧ FitMemory p j (m.closeNamed p b)) ∧
  (∀ A w i x, m.start aes s A b w i = .ok x → let f := move True .Free .Listed; Follows f f m x.2 ∧ Owned p x.2) ∧
  (∀ x ∈ m.advance aes s b, Follows (fun _ _ => False) (move (∃ y, x.1 = .ok y) .Listed .Masked) m x.2 ∧ Owned p x.2) ∧
  ∀ A w, ∀ x ∈ m.sign aes s A b w, Follows (fun a a' => a ≠ .Sent ∧ a' ≠ .Sent) (fun k _ => k ≠ .Masked) m x.2

/-- **What is spent,** if no two held batches have one digest. A list that closes spends its items before position keep and all masked
kits, and frees the others. Lists that close together, as at withdraw, spend all their items. List spends its coin, and Spend its item if its eight bytes fit one held batch alone. -/
def Spends : Prop := ∀ aes (s : list.Signer) m, let p := s.share.group.profile
  FitMemory p s.share.me.val m → (m.store.map (·.digest)).Nodup →
  (∀ i keep, ∀ o ∈ m.lists[i]?, ∀ x ∈ o.positions.zipIdx, let m' := (m.close p i keep).store
    m'.attemptMark x.1.1 = (if x.2 < keep then none else some .Free) ∧
    (Three p → m'.kitMark x.1.2 = if x.2 < max keep o.picks.length then none else some .Free)) ∧
  (∀ A b w i x, m.start aes s A b w i = .ok x → ∀ o ∈ x.2.lists.getLast?, m.store.FreeCoin o.coin ∧ ¬ x.2.store.FreeCoin o.coin) ∧
  (∀ hit, ∀ o ∈ m.lists, hit o → ∀ x ∈ o.positions, let m' := (m.closeAll p hit).store
    m'.attemptMark x.1 = none ∧ (Three p → m'.kitMark x.2 = none)) ∧
  ∀ x kind, ∀ h ∈ m.store.held x.1, let m' := (m.spend p x kind).store; let y := (bytes h.digest.val, x.2)
    (∀ h' ∈ m.store, x.1 <+: bytes h'.digest.val → h' = h) → (kind = 0 ∨ kind = 3 → m'.attempt y = none) ∧
    (kind = 1 ∨ kind = 3 → m'.kit y = none) ∧ (kind = 2 ∨ kind = 3 → ¬ m'.FreeCoin y)

/-- One call on the memory, as the claims above give it, with the last digest of the batch that it brings. -/
inductive Call (aes : Cipher) (s : list.Signer) (m : Memory) : Option Bytes → Memory → Prop
  | salt b : Call aes s m none (m.settle s.share.group.profile 1024 b).2
  | sign A b x : x ∈ m.sign aes s A b → Call aes s m none x.2
  | announce A b x : x ∈ m.announce aes s A b → Call aes s m none x.2
  | approve A d : Call aes s m none (m.approve s A d).2
  | decline d : Call aes s m none (m.decline s.share.group.profile d).2
  | withdraw : Call aes s m none (m.closeAll s.share.group.profile fun _ => True)
  | discard : Call aes s m none ⟨[], []⟩
  | take i h b h' : m.store[i]? = some h → Took h b h' → Call aes s m none ⟨m.store.set i h', m.lists⟩
  | verdict h : ¬ m.Has (bytes h.digest.val) → Call aes s m (some (bytes h.digest.val)) ⟨m.store ++ [h], m.lists⟩
/-- Calls in turn, on memories that fit. seen lists the last digests of all batches so far, and each batch brings a new one. -/
inductive Calls (aes : Cipher) (s : list.Signer) (seen : List Bytes) (m : Memory) : List Bytes → Memory → Prop
  | none : Calls aes s seen m seen m
  | more {seen' m' g m''} : Calls aes s seen m seen' m' → Call aes s m' g m'' → (∀ x ∈ g, x ∉ seen') →
      FitMemory s.share.group.profile s.share.me.val m'' → Calls aes s seen m (seen' ++ g.toList) m''
/-- The held batches have distinct digests, which are among those seen. -/
def Known (seen : List Bytes) (m : Memory) : Prop := (m.store.map (·.digest)).Nodup ∧ ∀ h ∈ m.store, bytes h.digest.val ∈ seen
/-- What the name x holds in s', it held in s. An attempt that has its commitment keeps it, a masked kit stays masked, and the batch keeps the signers
that it named. -/
def Stays (s s' : Store) (x : Ident) : Prop :=
  (∀ a' ∈ s'.attempt x, ∃ a ∈ s.attempt x, (a'.2.rid, a'.2.turn, a'.2.steps) = (a.2.rid, a.2.turn, a.2.steps) ∧
    a'.1 = { a.1 with w := a'.1.w, d := a'.1.d, mark := a'.1.mark } ∧
    (a.1.mark ≠ .Sent → a'.1.w = a.1.w ∧ a'.1.d = a.1.d ∧ a'.1.mark ≠ .Sent)) ∧
  (∀ k' ∈ s'.kit x, ∃ k ∈ s.kit x, k'.2.rid = k.2.rid ∧ k'.1.1 = k.1.1 ∧ (k.1.2 = .Masked → k'.1.2 = .Masked)) ∧
  (s'.FreeCoin x → s.FreeCoin x) ∧ ∀ h' ∈ s'.held x.1, ∃ h ∈ s.held x.1, h'.signers = h.signers

/-- The last digests of held batches differ in their first eight bytes. -/
def Single (m : Memory) : Prop := (m.store.map fun h => (bytes h.digest.val).take 8).Nodup
/-- **Eight bytes name one held batch,** from new on and with no premise on digests. So held digests are distinct, as Spends asks. -/
def Singles : Prop := Single ⟨[], []⟩ ∧
  (∀ aes s m g m', FitMemory s.share.group.profile s.share.me.val m → Single m → Call aes s m g m' → Single m') ∧
  ∀ m, Single m → (m.store.map (·.digest)).Nodup ∧ ∀ x : Bytes, x.length = 8 → ∀ h ∈ m.store, ∀ h' ∈ m.store,
    x <+: bytes h.digest.val → x <+: bytes h'.digest.val → h' = h

/-- **Spent is final,** as long as each batch ends with a new digest, which a holder tests on held batches alone. One Spend
of a whole batch makes its digest unknown, and so do discard and the use of its last item. No call brings back an item of a batch that was seen. The claim binds names, and says nothing on values that repeat under another name. -/
def Final : Prop := Known [] ⟨[], []⟩ ∧ ∀ aes s seen m seen' m', FitMemory s.share.group.profile s.share.me.val m → Known seen m →
  Calls aes s seen m seen' m' → Known seen' m' ∧ ∀ x : Ident, x.1 ∈ seen → x.1.length = 64 → Stays m.store m'.store x

/-- No list that waits has sent a body. -/
def Unsent (m : Memory) : Prop := ∀ o ∈ m.lists, o.waits → o.accept = []
/-- The names of a list. -/
def listNames (o : Opened) : Ident × Bytes × Bytes × ℕ := (o.coin, o.first, o.mu, o.signers)
/-- No wait ends from m to m', and each list that does not wait is an earlier one. -/
def NoneEnds (m m' : Memory) : Prop := ∀ o' ∈ m'.lists, ¬ o'.waits → ∃ o ∈ m.lists, ¬ o.waits ∧ listNames o = listNames o'
/-- **A list that waits sends no body and no term for a key.** Each call keeps Unsent, and without the option no list comes to wait. A
Step on a list that waits passes only if no body is due. It then gives masked numbers alone, and each later Step is held back. If a body
is due and the tests pass, all stays as it is, and each other refusal closes the list. Only two calls give a list that does not wait. A
List with an approval starts one on a free coin, for the μ and S of this approval, and a late approval ends one wait. -/
def Withheld : Prop := ∀ aes s m, let p := s.share.group.profile; let key := (s.share.group.kid, s.share.group.tr)
  FitMemory p s.share.me.val m →
  (∀ g m', Call aes s m g m' → (Unsent m → Unsent m') ∧ (¬ p.late → (∀ o ∈ m.lists, ¬ o.waits) → ∀ o ∈ m'.lists, ¬ o.waits)) ∧
  (∀ b, 10 ≤ b.length → ∀ i ∈ m.find (shortName b), ∀ o ∈ m.lists[i]?, o.waits → ∀ x ∈ m.advance aes s b, let c := byteAt b 10
    match x.1 with
    | .ok y => o.due p c = 0 ∧ Three p ∧ ∃ o' ∈ x.2.lists[i]?, o'.accept = o.accept ∧ o'.masks s o.picks.length c = some y ∧ ∀ c', o'.HoldsBack p c'
    | .error e => if 0 < o.due p c ∧ o.Tested c (b.drop 11) then e = .Order ∧ x.2 = m else e ≠ .Order ∧ x.2 = m.close p i 16) ∧
  (∀ b, (∀ A, ∀ x ∈ m.announce aes s A b, NoneEnds m x.2) ∧ (∀ x ∈ m.sign aes s none b, NoneEnds m x.2) ∧ NoneEnds m (m.decline p b).2 ∧
    NoneEnds m (m.settle p 1024 b).2 ∧ NoneEnds m (m.closeAll p fun _ => True) ∧
    ∀ A, ∀ x ∈ m.sign aes s (some A) b, ∀ o' ∈ x.2.lists, ¬ o'.waits → (∃ o ∈ m.lists, ¬ o.waits ∧ listNames o = listNames o') ∨
      A.key = key ∧ o'.mu = bytes A.mu.val ∧ o'.signers = A.signers.val ∧ o'.accept = [] ∧ (m.settle p 1024 b).2.store.FreeCoin o'.coin) ∧
  ∀ A d, let x := m.approve s A d
    if x.1 = .ok () then A.key = key ∧ ∃ i, ∃ o ∈ m.lists[i]?, o.Lacks d A.signers.val (bytes A.mu.val) ∧
      x.2 = ⟨m.store, m.lists.set i { o with waits := false }⟩
    else x = (.error .Order, m)
/-- **Decline frees nothing.** It erases, spends all items of its list if no two held batches have one digest, and says true just if no
body has left. A late approval leaves all items as they are. If two open lists have one d₁, decline closes the first, and if none has it,
decline says false and changes nothing. -/
def Declines : Prop := ∀ (s : list.Signer) m d, let p := s.share.group.profile; let j := s.share.me.val; let x := m.decline p d
  FitMemory p j m → Erases m x.2 ∧ FitMemory p j x.2 ∧ (∀ A, (m.approve s A d).2.store = m.store ∧ FitMemory p j (m.approve s A d).2) ∧
  ((∀ o ∈ m.lists, o.first ≠ d) → x = (false, m)) ∧ ∀ i ∈ m.lists.findIdx? (·.first = d), ∀ o ∈ m.lists[i]?, (x.1 = true ↔ o.accept = []) ∧ ((m.store.map (·.digest)).Nodup →
    ∀ y ∈ o.positions, x.2.store.attemptMark y.1 = none ∧ (Three p → x.2.store.kitMark y.2 = none))

/-- **A rest leaves for the accept key alone, and items serve the signers that their batch names.** Respond answers only on a list with the index
first and all bytes of the accept key of a position whose body has left. It then spends the attempts up to this position, if digests are distinct,
and frees listed items alone, and else it erases. A list that it names is closed in each case, so no rest leaves twice. Under named signers a
List passes only if each batch that it reads names its signers. -/
def Bound : Prop := ∀ aes s m b, let p := s.share.group.profile; let x := m.rest s b
  FitMemory p s.share.me.val m → (let f := move (∃ y, x.1 = .ok y) .Listed .Free; Follows f f m x.2 ∧ FitMemory p s.share.me.val x.2) ∧
  (∀ y, x.1 = .ok y → ∃ i ∈ m.find (shortName b), ∃ o ∈ m.lists[i]?, o.index ∧ b.length = 11 + keyBytes p ∧
    Accepts o (byteAt b 10) (b.drop 11) ∧ o.rests[byteAt b 10]? = some y ∧ ((m.store.map (·.digest)).Nodup →
      ∀ z ∈ o.positions.zipIdx, x.2.store.attemptMark z.1.1 = if z.2 ≤ byteAt b 10 then none else some .Free)) ∧
  (10 ≤ b.length → ∀ i ∈ m.find (shortName b), x.2.lists = m.lists.eraseIdx i) ∧
  ∀ A w i y, m.start aes s A b w i = .ok y → ∀ o ∈ y.2.lists.getLast?,
    m.store.Serve (o.coin :: o.positions.flatMap fun z => [z.1, z.2]) o.signers ∧ (Naming p →
      ∀ z ∈ o.coin :: o.positions.flatMap (fun z => [z.1, z.2]), ∀ h ∈ m.store.held z.1, h.signers.val = o.signers)

/-- **What a sealed signer does not read.** Its Commit reads no fresh bytes. Neither Commit nor a message reads the count of its salts, so the
claims on calls in turn hold with the keys of any time. -/
def Hedged : Prop := ∀ aes (s : list.Signer), ∀ z ∈ s.keys.«seal»,
  (∀ made fresh fresh', FitMade s.share.group.profile s.share.me.val made → committed aes s made fresh = committed aes s made fresh') ∧
  ∀ c, let s' := { s with keys := { s.keys with «seal» := some { z with drawn := c } } }
    (∀ made fresh, committed aes s' made fresh = committed aes s made fresh) ∧ ∀ (m : Memory) A b w, m.sign aes s' A b w = m.sign aes s A b w

/-- **Open lists have distinct names** from new on, as long as each batch ends with a new digest. -/
def Distinct : Prop := ∀ aes s seen m, Calls aes s [] ⟨[], []⟩ seen m → (m.lists.map listNames).Nodup

omit X in
/-- **The premises can be met.** Under each Listed row a new party fits, and some values have the shape that a batch gives. A party that holds
them after Commit takes a commitment and answers a List, and it refuses the same List a second time. -/
def Met : Prop := Words64 → ∀ p, Listed p → ∀ aes, ∃ X : Ext, Real X aes ∧ ∃ sh k P₀ made keys h P A, ∃ w b : Slice U8,
  sh.group.profile = p ∧ Party.new sh k = .ok (.Ok P₀) ∧ FitParty P₀ ∧ FitMade p sh.me.val made ∧ Stocked p made keys h ∧ With P₀ P ⟨[h], []⟩ ∧
  Party.take P w ⦃ r P₁ => r = .Ok () ∧ Party.sign P₁ (some A) b ⦃ r P₂ => (∃ v, r = .Ok v ∧ v.val.length = 64) ∧
    Party.sign P₂ (some A) b ⦃ r _ => r = .Err .Used ⦄ ⦄ ⦄

omit X in
/-- **A list can wait.** Under each Listed row with the option a party answers a List on an announcement. In two rounds it refuses a first Step
and stays as it is. It takes the approval once, and then closes the list in time. -/
def Waited : Prop := Words64 → ∀ p, Listed p → p.late → ∀ aes, ∃ X : Ext, Real X aes ∧ ∃ P A, ∃ (b t : Slice U8) (d : Digest),
  FitParty P ∧ P.signer.share.group.profile = p ∧ byteAt (bytes t.val) 0 = 1 ∧ Party.announce P A b ⦃ r P₁ => (∃ v, r = .Ok v ∧ v.val.length = 64) ∧
    Party.waiting P₁ ⦃ w => w.val.map (·.list) = [d] ⦄ ∧ (¬ Three p → Party.sign P₁ none t ⦃ r P' => r = .Err .Order ∧ memory P' = memory P₁ ⦄) ∧
    Party.approve P₁ A d ⦃ r P₂ => r = .Ok () ∧ Party.approve P₂ A d ⦃ r _ => r = .Err .Order ⦄ ∧ Party.decline P₂ d ⦃ r _ => r = true ⦄ ⦄ ⦄
omit X in
/-- **A release can be held back.** In three rounds a memory fits on which a list waits with a body due, and the Step changes nothing. -/
def HeldBack : Prop := ∀ aes (s : list.Signer), Listed s.share.group.profile → Three s.share.group.profile → s.share.me.val = 0 →
  ∃ (m : Memory) (b : Bytes), FitMemory s.share.group.profile s.share.me.val m ∧ Unsent m ∧ (∃ o, m.lists = [o] ∧ o.waits ∧ o.picks.length = 1) ∧
    m.sign aes s none (1 :: b) = some (.error .Order, m)

end Refine.Frazil.Holder
