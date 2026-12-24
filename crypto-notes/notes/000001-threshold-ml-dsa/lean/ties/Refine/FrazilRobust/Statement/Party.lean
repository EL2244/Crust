import Refine.FrazilRobust.Statement.Audited
import Rust.FrazilRobust.Funs.Party
/-! # A party

Letters, lists, held lists and timers in section 6 of specs/frazil-robust.md, and its answers on accounts in section 7. -/
noncomputable section
namespace Refine.FrazilRobust
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group Share)
open seed_engine (Abort)
open seed_engine.keys (Keys Terms)
open Common (Bytes Vec)
open Refine.SeedEngine.Large (P)
open frazil_robust.holder (Holder)
open frazil_robust.ahead (Ahead)
open frazil_robust.party (Party Approval)
open seed_engine.firm.claims (Signer)
open Refine.Frazil.Script (word vec)

def byteIn (b : Bytes) (i : ℕ) : ℕ := (b.getD i 0).val
/-- A short name: eight bytes of the last digest of a batch, and an index. The name x has it, or lies in its batch if all items are meant. -/
def shortIn (b : Bytes) : Ident := (b.take 8, number ((b.drop 8).take 2))
def Hits (short : Ident) (all this : Prop) (x : Ident) : Prop := short.1 <+: x.1 ∧ (all ∨ this ∧ x.2 = short.2)
/-- The state of a party, with the approval that its caller holds ready. -/
structure Memory where
  holder : Holder
  salt : Option seed_engine.name.Salt
  work : Option Ahead
  shelf : Shelf
  lists : List Opened
  (batches attempts begun served : ℕ)
  last : ℕ × Bytes × Except Abort Bytes × Option ℕ
  word : Option Approval
structure IsParty (P : Party) (A : Option Approval) (M : Memory) : Prop where
  same : (P.holder, P.salt, P.ahead, P.stock.val, A) = (M.holder, M.salt, M.work, M.shelf, M.word)
  lists : List.Forall₂ IsList P.lists.val M.lists
  used : [P.used.batches.val, P.used.attempts.val, P.used.lists.val, P.used.served.val] = [M.batches, M.attempts, M.begun, M.served]
  last : P.last.1.val = M.last.1 ∧ bytes P.last.2.1.val = M.last.2.1 ∧ Matches (bytes ·.val.val = ·) P.last.2.2.1 M.last.2.2.1 ∧
    P.last.2.2.2.map (·.val) = M.last.2.2.2
/-- An open list holds the marks of its items, and two open lists share none. -/
def Owns (m : Shelf) (o : Opened) : Prop := (o.positions.map (·.1)).Nodup ∧ (o.positions.map (·.2)).Nodup ∧
  ∀ x ∈ o.positions.zipIdx, m.attemptMark x.1.1 = some .Listed ∧ m.kitMark x.1.2 = some (if x.2 < o.picks.length then .Masked else .Listed)
def Disjoint' (a b : Opened) : Prop := a.held ∨ b.held ∨ ∀ x ∈ a.positions, ∀ y ∈ b.positions, x.1 ≠ y.1 ∧ x.2 ≠ y.2
structure FitMemory (M : Memory) : Prop where
  holder : FitHolder M.holder ∧ FitShelf M.holder.share.group M.shelf
  work : ∀ A ∈ M.work, FitBench ⟨A, M.holder, M.shelf⟩
  lists : M.lists.length ≤ 64 ∧ ∀ o ∈ M.lists, FitList M.holder.share.group M.holder.keys.me.val o ∧ o.coin.1.length = 64 ∧
    (∀ x ∈ o.positions, x.1.1.length = 64 ∧ x.2.1.length = 64) ∧ (¬ o.held → Owns M.shelf o)
  apart : M.lists.Pairwise Disjoint'

namespace Memory
variable (M : Memory)
/-! ## Steps on the memory -/
/-- The first list whose coin has this short name. -/
def find (b : Bytes) : Option ℕ := M.lists.findIdx? fun o => Hits (shortIn b) False True o.coin
/-- The attempts from position keep on are freed with their unmasked kits, and all else is spent. -/
def left (o : Opened) (keep : Option ℕ) (m : Shelf) : Shelf := o.positions.zipIdx.foldl (init := m) fun m x =>
  let k := if ∃ a ∈ keep, a ≤ x.2 then some .Free else none
  (m.markAttempt x.1.1 k).markKit x.1.2 (if m.kitMark x.1.2 = some .Masked then none else k)
/-- List number i ends and is held. A held list frees and spends nothing. -/
def close (i : ℕ) (keep : Option ℕ) : Memory := M.lists[i]?.elim M fun o =>
  { M with shelf := (if o.held then M.shelf else left o keep M.shelf).sweep, lists := M.lists.set i o.shut }
/-- Spend closes each list that names the item. -/
def spend (short : Ident) (kind : ℕ) : Memory :=
  let Names (o : Opened) := Hits short (kind = 3) (kind = 2) o.coin ∨ ∃ x ∈ o.positions, Hits short (kind = 3) (kind = 0) x.1 ∨ Hits short (kind = 3) (kind = 1) x.2
  let N := M.lists.zipIdx.foldl (fun N o => if Names o.1 then N.close o.2 none else N) M
  { N with shelf := ((N.shelf.batch short.1).elim N.shelf (N.shelf.spend · kind short.2)).sweep }
/-- The batch in work ends, and attempts with no commitment are spent. -/
def abandon : Memory :=
  { M with work := none, shelf := Shelf.sweep ((M.work.elim M.shelf fun A => (Bench.ended ⟨A, M.holder, M.shelf⟩).shelf).map unsentSpent) }
/-- The number of the oldest list in M that a step of the letter names. -/
def oldest (b : Bytes) : Option ℕ := (((openUp b).getD []).filterMap fun x =>
  if x.1 = 9 ∧ 10 ≤ x.2.length then ((M.find x.2).bind (M.lists[·]?)).map (·.born) else none).min?
/-- The same with the list that the letter begins, if it leads from M to N. -/
def oldestTo (N : Memory) (b : Bytes) : Option ℕ := ((M.oldest b).toList ++ if M.begun < N.begun then [M.begun + 1] else []).min?
/-- A repeat of the last letter gets Used. -/
def unsaid : Memory := { M with last := (M.last.1, M.last.2.1, .error .Used, M.last.2.2.2) }
/-- The open lists with numbers up to n close, and if one closes, a repeat of the last letter gets Used. -/
def closeUpTo (n : ℕ) : Memory := M.lists.zipIdx.foldl (init := M) fun N o => if o.1.born ≤ n ∧ ¬ o.1.held then N.unsaid.close o.2 none else N
/-- The repeat gets Used too if the last letter began a list with a number up to n, open or not, or if a step of it named one. -/
def withdraw (n : ℕ) : Memory := (if ∃ k ∈ M.last.2.2.2, k ≤ n then M.unsaid else M).closeUpTo n
def forget (n : ℕ) : Memory := let N := M.withdraw n; { N with lists := N.lists.dropWhile (·.born ≤ n) }
def discard : Memory := { M with salt := none, work := none, shelf := [], lists := [], last := (0, zeros 64, .error .Order, none) }
/-- The item that three bytes name in a table of batches. -/
def itemIn (table b : Bytes) : Except Abort Ident := do
  need (8 * byteIn b 0 < table.length) .Malformed
  let h ← orElse .Used (M.shelf.held ((table.drop (8 * byteIn b 0)).take 8))
  pure (bytes h.digest.val, number ((b.drop 1).take 2))
/-- The coin and the items of each position in a List, after the signers. -/
def itemsIn (b : Bytes) : Except Abort (List Ident) := do
  let n := byteIn b 0; let c := byteIn b (1 + 8 * n)
  need (1 ≤ c ∧ c ≤ 16 ∧ b.length = 2 + 8 * n + 3 * (1 + 2 * c)) .Malformed
  (List.range (1 + 2 * c)).mapM fun i => M.itemIn ((b.drop 1).take (8 * n)) (b.drop (2 + 8 * n + 3 * i))
/-- A position enters the view with its public terms and its d_a, if its items are held. -/
def entered (y : Tale × List (Bytes × Ident)) (x : Ident × Ident) : Tale × List (Bytes × Ident) :=
  match M.shelf.attempt x.1, M.shelf.kit x.2 with
  | some a, some k => let u := y.1.enter a.2.source; let v := u.2.enter k.2.source
    ({ v.2 with seats := v.2.seats ++ [⟨(u.1, x.1.2), (v.1, x.2.2), nats a.1.data.shown.val, toldIn k.1.1.told⟩] }, y.2 ++ [(bytes a.1.d.val, x.2)])
  | _, _ => y
/-- The short name of the coin in a List, if the bytes reach it. -/
def coinIn (b : Bytes) : Option Bytes := let a := 6 + 8 * byteIn b 4
  if a + 3 ≤ b.length ∧ byteIn b a < byteIn b 4 then some ((b.drop (5 + 8 * byteIn b a)).take 8 ++ (b.drop (a + 1)).take 2) else none
end Memory

variable [X : Ext] (aes : Cipher)
/-- The end of some steps as a value. -/
def caught {σ α : Type} (x : Acts σ α) : Acts σ (Except Abort α) := fun s => thenMap (x.run s) fun y => (.ok y.1, y.2)
/-! ## Lists -/
/-- **List.** It takes the approval, spends the coin and marks the items. -/
def begins (b : Bytes) : Acts Memory Bytes := do
  let M ← get
  let h := M.holder; let g := h.share.group; let S := number (b.take 4)
  inside (test (4 ≤ b.length) .Malformed)
  let word ← inside (plainly (orElse .Order (M.word.filter fun w => S < 2 ^ g.profile.n.val ∧ card S = g.profile.t.val ∧ S.testBit h.keys.me.val ∧
    w.key = (g.kid, g.tr) ∧ M.lists.length < 64)))
  let names ← inside (plainly (M.itemsIn (b.drop 4)))
  let coin := names[0]!; let positions := (List.range (names.length / 2)).map fun i => (names[1 + 2 * i]!, names[2 + 2 * i]!)
  let i ← inside (plainly (orElse .Used (M.shelf.batch coin.1)))
  let first := M.shelf[i]?.elim (0, .empty S) fun x => (Tale.empty S).enter x.source
  let y := positions.foldl M.entered ({ first.2 with coin := (first.1, coin.2) }, [])
  inside (test (M.shelf.FreeCoin coin ∧ M.find (nameBytes 8 coin) = none ∧ (positions.map (·.1)).Nodup ∧ (positions.map (·.2)).Nodup ∧
    (∀ x ∈ positions, M.shelf.attemptMark x.1 = some .Free ∧ M.shelf.kitMark x.2 = some .Free) ∧ ∀ s ∈ y.1.sources, S &&& crew s = S) .Used)
  let μ := bytes word.mu.val
  let x ← inside (rich (starts aes h { y.1 with first := listDigest g S μ coin y.2 } μ coin positions (M.begun + 1)))
  becomes { M with
    word := none, begun := M.begun + 1, lists := M.lists ++ [x.1]
    shelf := (positions.foldl (fun m a => (m.markAttempt a.1 (some .Listed)).markKit a.2 (some .Listed)) (M.shelf.spend i 2 coin.2)).sweep }
  pure x.2
/-- A refused List closes the open list on its coin. -/
def listing (b : Bytes) : Acts Memory Bytes := tryCatch (begins aes b) fun e => do
  modify fun M => ((Memory.coinIn b).bind M.find).elim M (M.close · none)
  throw e
/-- A step on list number i and the holder. -/
def onHeld (i : ℕ) (f : Holder → Opened → Move Bytes (Opened × Holder)) : Acts Memory Bytes := fun M =>
  M.lists[i]?.elim (.fail .panic) fun o => thenMap (f M.holder o) fun x => (x.1, { M with lists := M.lists.set i x.2.1, holder := x.2.2 })
/-- A showing. On an open list a true one frees the later attempts with their unmasked kits, a false one frees nothing, and each one closes the list. -/
def showing (i : ℕ) (b : Bytes) : Acts Memory ℕ := do
  let M ← get
  let Good := ∃ o ∈ M.lists[i]?, ∃ a ∈ o.bodies[byteIn b 0]?, a.accept = (b.drop 1).take 32
  becomes (M.close i (if Good then some (byteIn b 0 + 1) else none))
  inside (test Good .Test)
  pure (byteIn b 0)
/-- A part on list number i, after the short name. All other forms close the list, and a Dismiss erases it also if it is refused. -/
def onList (i kind : ℕ) (b : Bytes) : Acts Memory Bytes := do
  let M ← get
  let o ← inside (rich M.lists[i]?)
  if kind = 9 ∧ b ≠ [] ∧ ¬ o.held then
    match ← inside (rich (o.step aes M.holder M.shelf (byteIn b 0) b.tail).run) with
    | .ok y => do becomes { M with lists := M.lists.set i y.2.1, shelf := y.2.2 }; pure y.1
    | .error e => do becomes (M.close i none); throw e
  else if kind = 10 ∧ b.length = 33 then (fun _ => []) <$> showing i b
  else if kind = 13 ∧ b.length = 65 then do
    let n ← showing i b
    onHeld i fun h o => Calling.andThen (tried (o.lanesOn h n (b.drop 33))) (o, h) fun y => .ok (.ok y.1, y.2, h)
  else if kind = 14 ∧ b.length = 33 then (fun n => pack 23 o.bodies[n]!.places) <$> showing i b
  else if kind = 16 ∧ b.length = 2 then onHeld i fun h o => o.sign aes h (byteIn b 0) (byteIn b 1)
  else
    let N := M.close i none
    becomes (if kind = 12 then { N with lists := N.lists.eraseIdx i } else N)
    if kind = 15 then onHeld i fun h o => o.dispute aes h b else
    (fun _ => []) <$> inside (test ((kind = 11 ∨ kind = 12) ∧ b = []) .Malformed)

/-! ## Answers on accounts and on pairs -/
/-- The values on tails, after the case and what goes beside it. The provers rise and are other holders. -/
def valuesOn (M : Memory) (parts : List Bytes) : Calling Bytes := do
  let h := M.holder; let kid := h.share.group.kid; let text := sliceOf (bytesOf parts[0]!); let tails := parts.drop 2
  let provers ← tails.foldlM (init := []) fun (l : List Usize) t => do
    let x ← call (seed_engine.firm.account.prover.signed h.roster kid text (sliceOf (bytesOf t)))
    test (x.1 ≠ h.keys.me ∧ ∀ a ∈ l.getLast?, a.val < x.1.val) .Malformed
    pure (l ++ [x.1])
  let S ← heldSheets aes h.share h.keys parts[0]! parts[1]! (nats provers) M.work
  let x ← (provers.zip tails).reverse.foldlM (init := (S, [])) fun s a => do
    let y ← ask (lastSheet h.keys s.1 a.1)
    let sheet ← plainly (toExcept y.1)
    let v ← call (seed_engine.firm.account.holder.answer h.roster h.keys kid text (sliceOf (bytesOf a.2)) sheet)
    pure (y.2, bytes v.val :: s.2)
  demand ((joinUp x.2).length < 2 ^ 50)
  pure (joinUp x.2)
/-- (D3): the digest, and the points of the key and of the mask of the pair. -/
def pairOn (h : Holder) (b : Bytes) : Calling (Bytes × Bytes) := do
  let j := byteIn b 0; let l := byteIn b 1; let ring := byteIn b 2
  let x : Feud := ⟨(b.drop 3).take 64, byteIn b 67, (b.drop 68).take 64⟩
  test (134 ≤ b.length ∧ j < l ∧ l < h.keys.terms.n.val ∧ ring ≤ 1) .Malformed
  let claims ← call (seed_engine.firm.spot.Signed.list (sliceOf (bytesOf (b.drop 134))) (if ring = 0 then 32#usize else 37#usize))
  let on := x.signedOn (bytes h.share.group.kid.val) j l ring (number ((b.drop 132).take 2))
  let key ← call (seed_engine.firm.sketch.point h.keys h.roster (Script.set (2 ^ j ||| 2 ^ l)) (digestOf on) (sliceOf claims))
  demand (key.val.length < 2 ^ 50)
  let σ := ofBatch aes h.keys x.masks; let w := maskWish j l ring
  pure (on, bytes key.val ++ if ring = 0 then kBytes (σ.pointK w.1 0 w.2.2) else sixBytes (σ.pointSix w.1 w.2.2))
/-- An answer with its signature. -/
def signing (values : Bytes) (sign : Signer → Result (alloc.vec.Vec U8 × Signer)) : Acts Memory Bytes := do
  let M ← get
  let x ← inside (ask (sign M.holder.signer))
  inside (demand (x.1.val.length < 2 ^ 50))
  becomes { M with holder.signer := x.2 }
  pure (values ++ bytes x.1.val)
def sealing (b : Bytes) : Acts Memory Bytes := do
  let M ← get
  let h := M.holder; let kid := h.share.group.kid
  match b.head?.map Fin.val with
  | some 0 =>
    let parts ← inside (plainly (orElse .Malformed (splitUp 3 b.tail)))
    let values ← inside (valuesOn aes M parts)
    let tail := sliceOf (bytesOf parts[2]!)
    let rings ← inside (call (seed_engine.firm.account.prover.rings tail))
    let x ← inside (call (seed_engine.firm.account.prover.signed h.roster kid (sliceOf (bytesOf parts[0]!)) tail))
    signing values (seed_engine.firm.certificate.sign_value · kid x.2 (sliceOf rings) (sliceOf (bytesOf values)))
  | some 1 => fun _ => thenMap (seed_engine.firm.certificate.sign_point h.signer h.keys h.roster (sliceOf (bytesOf b.tail))) fun x =>
      ((toExcept x.1).map (bytes ·.val), { M with holder.signer := x.2 })
  | some 2 =>
    let x ← inside (pairOn aes h b.tail)
    signing x.2 (Signer.sign · kid .Point (digestOf x.1) (sliceOf (bytesOf x.2)))
  | _ => throw .Malformed

/-! ## Parts and letters -/
/-- Steps on the batch in work. -/
def onWork {α : Type} (x : Acts Bench α) : Acts Memory α := fun M => match M.work with
  | none => .ok (.error .Order, M)
  | some A => thenMap (x.run ⟨A, M.holder, M.shelf⟩) fun y => (y.1, { M with work := some y.2.work, holder := y.2.holder, shelf := y.2.shelf })
def holderActs {α : Type} (x : Acts Holder α) : Acts Memory α := fun M => thenMap (x.run M.holder) fun y => (y.1, { M with holder := y.2 })
/-- A part of any kind but List. A Take ends the batch in work also if it is refused. -/
def onPart (kind : ℕ) (b : Bytes) : Acts Memory Bytes := do
  let M ← get
  let h := M.holder; let v := sliceOf (bytesOf b)
  match kind with
  | 0 =>
    inside (test (b = []) .Malformed)
    inside (test (M.work = none) .Order)
    let coins ← holderActs nextCoins
    let salt ← inside (ask (seed_engine.name.Salt.draw h.keys h.share.group.kid coins))
    modify ({ · with salt := some salt })
    pure (bytes salt.bytes.val)
  | 1 =>
    inside (test (M.work = none ∧ M.shelf.length < 64) .Order)
    let salt ← inside (plainly (orElse .Order M.salt))
    becomes { M with salt := none }
    let x ← holderActs (joins salt v)
    modify fun N => { N with work := some x.1, batches := N.batches + 1, attempts := N.attempts + x.1.source.order.attempts.val }
    pure x.2
  | 2 => onWork (stepped aes v)
  | 3 => onWork (summing aes b)
  | 4 => onWork (keying aes b)
  | 5 =>
    inside (test M.work.isSome .Order)
    let x ← caught (onWork (takes b))
    modify Memory.abandon
    (fun _ => []) <$> inside (plainly x)
  | 6 =>
    inside (test (b = []) .Malformed)
    becomes { M with salt := none }.abandon
    pure []
  | 7 =>
    inside (test (b.length = 11 ∧ byteIn b 10 < 4) .Malformed)
    becomes (M.spend (shortIn b) (byteIn b 10))
    pure []
  | 17 => (·.2) <$> inside (pairOn aes h b)
  | 18 =>
    if 0 < byteIn b 0 then onWork (accounting aes b) else
    inside (test (b.length = 12) .Malformed)
    let i ← inside (plainly (orElse .Used (M.find b.tail)))
    onHeld i fun h o => o.account aes h (byteIn b 11)
  | 19 =>
    inside (test (0 < byteIn b 0 ∧ byteIn b 0 < h.keys.terms.n.val) .Malformed)
    let parts ← inside (plainly (orElse .Malformed (splitUp (byteIn b 0 + 2) b.tail)))
    inside (valuesOn aes M parts)
  | 20 => onWork (asking v)
  | 21 => (bytes ·.2.val) <$> inside (call (seed_engine.firm.spot.point h.keys h.roster v))
  | 22 => sealing aes b
  | _ =>
    inside (test (9 ≤ kind ∧ kind ≤ 16 ∧ 10 ≤ b.length) .Malformed)
    match M.find b with
    | some i => onList aes i kind (b.drop 10)
    | none => if Answered kind then throw .Used else pure []
/-- One part, after these answers and this refusal of a part with no answer. -/
def takesPart (a : List Bytes × Option Abort) (x : Part) : Acts Memory (List Bytes × Option Abort) := do
  modify fun M => { M with served := M.served + if 13 ≤ x.1 then 1 else 0 }
  match ← caught (if x.1 = 8 then listing aes x.2 else onPart aes x.1 x.2) with
  | .ok v => pure (if Answered x.1 then (a.1 ++ [v], a.2) else a)
  | .error e => if ¬ Answered x.1 then pure (a.1, some e) else if x.1 = 8 ∧ a.1 ≠ [] then pure (a.1 ++ [[]], a.2) else throw e
def reads (b : Bytes) : Acts Memory Bytes := do
  let parts ← inside (plainly (orElse .Malformed (openUp b)))
  let x ← parts.foldlM (takesPart aes) ([], none)
  inside (demand ((joinUp x.1).length < 2 ^ 60))
  match x.2 with
  | some e => if x.1 = [] then throw e else pure (joinUp x.1)
  | none => pure (joinUp x.1)
/-- **A numbered letter.** The last one gets the same end again, and another one under its number or a lower one gets Order. -/
def answers (n : ℕ) (b : Bytes) : Acts Memory Bytes := do
  let d := digest "frazil-robust/letter" b
  let K ← get
  if K.last.1 < n then
    let x ← caught (reads aes b)
    modify fun N => { N with last := (n, d, x, K.oldestTo N b) }
  let M ← get
  inside (test (n = M.last.1 ∧ d = M.last.2.1) .Order)
  inside (plainly M.last.2.2.1)

/-! ## Claims -/
/-- **A new party** holds no item, and an approval holds μ under kid and tr. -/
def Starting : Prop :=
  (∀ sh k claims fresh, Party.new sh k claims fresh = thenMap (Holder.new sh k claims fresh) fun
    | .Ok h => .Ok ⟨h, none, none, vec [], vec [], ⟨0#u64, 0#u64, 0#u64, 0#u64⟩, (0#u64, digestOf (zeros 64), .Err .Order, none)⟩
    | .Err e => .Err e) ∧
  (∀ h, FitHolder h → FitMemory ⟨h, none, none, [], [], 0, 0, 0, 0, (0, zeros 64, .error .Order, none), none⟩) ∧
  ∀ (g : Group) (ctx M : Slice U8), Approval.new g ctx M ⦃ r => (r = none ↔ 255 < ctx.val.length) ∧ ∀ A ∈ r, A.key = (g.kid, g.tr) ∧
    bytes A.mu.val = Mldsa.read (Fips204.Keccak.shake256 (bytes g.tr.val ++ (le 1 0 ++ le 1 ctx.val.length ++ bytes ctx.val ++ bytes M.val))) 0 64 ⦄

/-- **answer returns on all letters** where the steps return, and the memory fits again. The counts have room for 256 more parts. -/
def Answering : Prop := ∀ aes, Sound aes → ∀ P A M (n : U64) (b : Slice U8), IsParty P A M → FitMemory M →
  (∀ c ∈ [M.batches, M.attempts, M.begun, M.served], c + 2 ^ 15 < 2 ^ 64) →
  Does (bytes ·.val = ·) (fun y N => IsParty y.1 y.2 N ∧ FitMemory N) (Party.answer P n A b) (answers aes n.val (bytes b.val)) M

omit X in
/-- **The calls of timers and of the caller,** and what a party tells of itself. withdraw and forget act on all lists with numbers up to n, so also on older ones. -/
def Timers : Prop := Words64 → ∀ P A M (n : U64), IsParty P A M → FitMemory M → let Is (N : Memory) (P' : Party) := IsParty P' A N ∧ FitMemory N
  Party.abandon P n ⦃ Is (if n.val < M.batches then M else M.abandon) ⦄ ∧ Party.withdraw P n ⦃ Is (M.withdraw n.val) ⦄ ∧
  Party.forget P n ⦃ Is (M.forget n.val) ⦄ ∧ Party.discard P ⦃ Is M.discard ⦄ ∧ Party.group P ⦃ r => r = M.holder.share.group ⦄ ∧
  Party.held P ⦃ r => nats r.val = (List.range 3).map (fun i => (M.shelf.map fun h => (left h)[i]!).sum) ++
    [M.lists.countP (¬ ·.held), M.lists.countP (·.held)] ⦄ ∧ Party.impl.used P ⦃ r => r = P.used ⦄ ∧
  let g := M.holder.share.group
  Party.report P = seed_engine.keys.Report.of M.holder.keys g.kid g.tr (sliceOf (bytesOf (firmBytes g.profile))) .Run

end Refine.FrazilRobust
