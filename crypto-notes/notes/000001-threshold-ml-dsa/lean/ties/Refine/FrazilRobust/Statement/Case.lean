import Refine.FrazilRobust.Statement.Rows
/-! # A holder's parts of the rows of a case

Section 7 of specs/frazil-robust.md, at a holder: the sheets on some provers, from a case, what came beside it, and the batch that the holder
has in work. -/
noncomputable section
namespace Refine.FrazilRobust
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group Share)
open seed_engine (Abort)
open seed_engine.keys (Keys Terms)
open Common (Bytes Vec)
open Refine.SeedEngine.Large (P)
open seed_engine.store (Data)
open seed_engine.firm.account.sheet (Sheet)
open seed_engine.firm.account.record (Record)
open seed_engine.firm.mirror (Mirror)
open seed_engine.firm.dispute (Basic)
open frazil_robust.ahead (Ahead)
open Refine.SeedEngineFirm (logIn logOf)
open Refine.Frazil.Script (word vec)

/-! ## The rows of a dispute -/
namespace Tale
variable (aes : Cipher) (k : Keys) (y : Tale)
/-- Points of values of the coin, and of the kit of position i with its slot. -/
def ofCoin (block owner : ℕ) : K := wishK aes k y.sources (y.coin.1, block, 0, owner)
def kappa (c : ℕ) : K := y.ofCoin aes k (coinAt y.coin.2 + 2 * c) 0
def slot (i : ℕ) : ℕ := y.sources[y.seats[i]!.kit.1]?.elim 0 (slotOf · y.seats[i]!.kit.2)
def seed (i l n : ℕ) : K := wishK aes k y.sources (y.seats[i]!.kit.1, seedAt y.seats[i]!.kit.2 l + 2 * n, y.slot i, 2 ^ l)
def keeperKey (i g : ℕ) : Six := wishSix aes k y.sources (y.seats[i]!.kit.1, keeperKeyAt y.seats[i]!.kit.2 g, 0, 2 ^ g)
def keeperBlind (i g : ℕ) : Six := wishSix aes k y.sources (y.seats[i]!.kit.1, keeperBlindAt y.seats[i]!.kit.2 g, 0, 0)
/-- The sum of f over the first signers, under these weights. -/
def across {R : Type} [CommRing R] (w : List R) (f : ℕ → R) : R := dot w ((rising y.signers).map f)
/-- The products in K of a group of elements: slot, left factor and right factor. -/
def products (bits : List K) (b : Sheaf × Both) : List (ℕ × K × K) :=
  if b.1.kind = 1 then (List.range 2).map fun c =>
    (0, y.across b.2.k fun l => y.ofCoin aes k (coinKeyAt y.coin.2 l + 2 + 2 * c) 0, y.kappa aes k c)
  else if b.1.kind = 3 then [(y.slot b.1.position, y.across b.2.k (y.seed aes k b.1.position · 1), bits[b.1.position]!)] else []
/-- Its linear part in K, with the slot. -/
def linear (b : Sheaf × Both) : ℕ × K :=
  if b.1.kind = 0 then (0, dot b.2.k [y.kappa aes k 0, y.kappa aes k 1])
  else if b.1.kind = 1 then (0, y.across b.2.k fun l => y.ofCoin aes k (coinKeyAt y.coin.2 l) (2 ^ l))
  else if b.1.kind = 3 then (y.slot b.1.position, y.across b.2.k (y.seed aes k b.1.position · 0)) else (0, 0)
/-- The products and the linear part modulo P, for the parts v of the numbers. -/
def gaps (v : ℕ → Fp) (b : Sheaf × Both) : List (Six × Six) := (guarded b.1).map fun i => (y.across b.2.p (y.keeperBlind aes k i), inSix (v i))
def rest (v : ℕ → Fp) (b : Sheaf × Both) : Six :=
  if b.1.kind = 2 then y.across b.2.p (y.keeperKey aes k b.1.position) else if b.1.kind = 4 then b.2.p.getD 0 0 * inSix (v b.1.position) else 0
end Tale

variable [X : Ext] (aes : Cipher) (sh : Share) (k : Keys)
/-- The provers lie in a set. -/
def Within (U : ℕ) (provers : List ℕ) : Prop := ∀ j ∈ provers, U.testBit j
/-- Kind 1. The terms take the weight L_j at their slot, and the masks are read at the point of j. -/
def disputeSheets (b : Bytes) (provers : List ℕ) : Calling (List Sheet) := do
  let p := sh.group.profile
  let (y, x) ← plainly (taleIn sh.group b)
  test (Within y.signers provers) .Order
  let z := y.sheaves p x.height; let n := countsOf z
  let w ← rich (x.weights n)
  let bits ← verdictParts sh k y.sources ((List.range x.height).map fun i => (y.seats[i]!.kit, y.cell p i))
  let v (i : ℕ) := numberPart aes k y.sources sh y.seats[i]!.attempt y.seats[i]!.kit y.hashes[i]!
  let all := weighed z w
  provers.mapM fun j =>
    let L (s : ℕ) := weight (pointE (degreeOf k.terms)) (slotE k.terms s) y.signers j
    let L' := inSix (weight pointP 0 y.signers j); let r := masksAt aes k x y.signers j
    sheetOn k.terms j (some k) (bothRows
      ((all.flatMap (y.products aes k bits)).map fun a => (a.2.1 * L a.1, a.2.2), r.1 + ((all.map (y.linear aes k)).map fun a => a.2 * L a.1).sum)
      ((all.flatMap (y.gaps aes k v)).map fun a => (a.1 * L', a.2), r.2 + (all.map (y.rest aes k v)).sum * L') (0 < n.2))

/-! ## The other kinds -/
/-- The source at the start of some bytes, whose preparers hold all provers, and the bytes after it. -/
def sourceFor (b : Bytes) (provers : List ℕ) : Except Abort (items.Source × Bytes) := do
  let x ← cutOff 171 b
  let s ← sourceIn sh.group x.1
  need (Within (crew s) provers) .Order
  pure (s, x.2)
/-- The points of s₁ in lane l. -/
def keyLane (l : ℕ) : Vec 5 Fq := asVec (nats (sh.lanes.val[l]!).val)
/-- Kind 2. -/
def lanesSheets (b : Bytes) (provers : List ℕ) : Calling (List Sheet) := do
  let p := sh.group.profile
  let head ← plainly (cutOff 146 b)
  let (s, more) ← plainly (sourceFor sh head.2 provers)
  test (more = []) .Malformed
  let y := (head.1.getD 0 0).val
  test (y < s.order.attempts.val) .Order
  let z := placeOf (lanes p) (keyLane sh) (fun i => muLane (ofBatch aes k (bytes s.rid.val)) p y i) (ballOf ((head.1.drop 2).take 48))
  let χ ← rich (chi p ((head.1.drop 50).take 64) (head.1.getD 1 0).val (head.1.drop 114))
  sheetsOn k provers [[.plain .F (lanes p) (dataF (laneSums p χ (asList z)))]]
/-- The descriptions beside a case. A preparer gets none, and takes them from memory. -/
def textsFor (s : items.Source) (l : List ℕ) (more : Bytes) (A : Option Ahead) : Bytes :=
  (A.filter fun a => more = [] ∧ a.source.rid = s.rid).elim more (describedIn · l)
/-- The points of these values of the batch s. -/
def pointsOf (s : items.Source) (l : List Wish) : List K := l.map fun w => (ofBatch aes k (bytes s.rid.val)).pointK w.1 w.2.1 w.2.2
/-- Kind 3. -/
def auditSheets (b more : Bytes) (A : Option Ahead) (provers : List ℕ) : Calling (List Sheet) := do
  let p := sh.group.profile
  let (s, u) ← plainly (sourceFor sh b provers)
  let head ← plainly (cutOff 160 u)
  let set ← plainly (orElse .Malformed (setIn s.order.attempts.val head.2))
  let texts := textsFor s set more A
  test (head.1.drop 96 = besideOf texts) .Malformed
  let x ← nonceParts sh k s set texts A
  let rows ← (set.zip x).mapM fun a => do
    let w ← rich (blend p (head.1.take 64) a.1 ((head.1.drop 64).take 32))
    let t := w.sums (deg p) a.2 (residues 1280 (muAt (ofBatch aes k (bytes s.rid.val)) p a.1)) (pointsOf aes k s (siteOf p s a.1).keys)
    pure (auditRows t.first t.second t.mu t.keys)
  sheetsOn k provers rows
/-- Kind 4. -/
def keySheets (b : Bytes) (provers : List ℕ) : Calling (List Sheet) := do
  let (s, u) ← plainly (sourceFor sh b provers)
  let set ← plainly (orElse .Malformed (setIn s.order.attempts.val u))
  let points := pointsOf aes k s (keysOf sh.group.profile s set)
  sheetsOn k provers [[.plain .K points.length (dataK points)]]
/-- Minus the planes of r of attempt y, and the planes of the key in a slot. -/
def minusR (s : items.Source) (y : ℕ) : List ℕ := negWide (planes 256 (rAt (ofBatch aes k (bytes s.rid.val)) (slotOf s y) y))
def keyPlanes (slot : ℕ) : List ℕ := nats (sh.ring.val[slot]!).val
/-- Kind 5. g₀ must be the name of this run. The planes are cut to the bits in which the plan holds them. -/
def checkRows (b more : Bytes) (A : Option Ahead) (provers : List ℕ) : Calling case.Rows := do
  let (s, u) ← plainly (sourceFor sh b provers)
  let head ← plainly (cutOff 128 u)
  let log ← plainly (orElse .Malformed (logOf head.2))
  let (O, G) ← call (batch.Opening.new k.terms s)
  let all := List.range s.order.attempts.val; let texts := textsFor s all more A
  test (log.2 = head.2.length ∧ head.1.drop 64 = besideOf texts) .Malformed
  let tally ← ask (seed_engine.firm.lanes.Plan.last_tally G)
  test (log.1.done = tally.1.val) .Malformed
  test (log.1.views[0]! = runName sh.group s (head.1.take 64)) .Order
  let x ← nonceParts sh k s all texts A
  let M ← ask (Mirror.holder G)
  let held ← ask (seed_engine.program.Plan.held M.plan 17#usize)
  demand (Lays s M.plan O ∧ held.val < 64)
  let cut (l : List ℕ) := l.map (· % 2 ^ held.val)
  let M ← giveRows Mirror.give_wide s (degreeOf k.terms) O (cut x[·]!) (cut <| minusR aes k s ·) (keyPlanes sh) M
  let M ← ask (Mirror.serve M (Script.set (setOf provers)))
  let r ← rich (if h : ∃ r : Record, logIn r = log.1 then some h.choose else none)
  pure ⟨k.terms, M, r, s.rid, O.check⟩
/-- Kind 6. A lane must come with the origin that the own program gives its wire, and is drawn again. A carried value is ϱ of its kit, and a
word has no part. -/
def deadSheets (b : Bytes) (provers : List ℕ) : Calling (List Sheet) := do
  let (s, u) ← plainly (sourceFor sh b provers)
  let (_, G) ← call (batch.Layout.new sh.group.profile k.terms s)
  let row ← rowIn s G u
  let len := if ∃ r, row = .Word r then 64 else 0; let own := originOf G row
  test (9 + len + own.length ≤ u.length) .Malformed
  test ((∀ w i, row = .Lane w i → own ≠ []) ∧ (u.drop (9 + len)).take own.length = own) .Order
  test (u.length = 9 + len + own.length) .Malformed
  let x ← match row with
    | .Lane w i => (·.head?) <$> runsOf k s G [(w.val, i.val, 1)]
    | .Carried _ n => pure (some (.Wide (wordsOf (coordsG _ 32 (turnOf (ofBatch aes k (bytes s.rid.val)) (slotOf s n.val) n.val)))))
    | _ => pure none
  let all ← provers.mapM fun j => ask (Sheet.new k.terms (word j) (some k))
  all.mapM (basicRow (some k) s G (digestOf (if len = 0 then zeros 64 else u.drop 9)) row x)
/-- The sheets on these provers. Those on a run for u are formed one at a time. -/
def heldSheets (b more : Bytes) (provers : List ℕ) (A : Option Ahead) : Calling case.Sheets := do
  test (∀ j ∈ provers, j < k.terms.n.val) .Order
  let made (x : Calling (List Sheet)) : Calling case.Sheets := (.Made ∘ vec) <$> x
  match b.head?.map Fin.val with
  | some 1 => made (disputeSheets aes sh k b.tail provers)
  | some 2 => made (lanesSheets aes sh k b.tail provers)
  | some 3 => made (auditSheets aes sh k b.tail more A provers)
  | some 4 => made (keySheets aes sh k b.tail provers)
  | some 5 => .Due <$> checkRows aes sh k b.tail more A provers
  | some 6 => made (deadSheets aes sh k b.tail provers)
  | _ => plainly (.error .Malformed)
/-- The last sheet that was not taken, which is that on prover j. -/
def lastSheet (S : case.Sheets) (j : Usize) : Result (Res Sheet × case.Sheets) := match S with
  | .Made all => .ok (all.val.getLast?.elim (.Err .Order) .Ok, .Made (vec all.val.dropLast))
  | .Due R => (fun x => (x.1, .Due x.2)) <$> rowsSheet seed_engine.firm.account.record.Unread.Insts.Seed_engineFirmAccountRecordSent R j (some k) ()
/-- The own account on a case, and the signer after it. -/
def ownAccount (h : holder.Holder) (b more : Bytes) (shadow : Sheet) (A : Option Ahead) : Result (Except Abort Bytes × holder.Holder) := do
  let x ← (heldSheets aes h.share h.keys b more [h.keys.me.val] A >>= fun S => call (Prod.fst <$> lastSheet h.keys S h.keys.me)).run
  match x with
  | .error e => pure (.error e, h)
  | .ok own =>
    let y ← seed_engine.firm.account.prover.prove h.signer h.keys h.share.group.kid (sliceOf (bytesOf b)) own shadow
    pure ((toExcept y.1).map (bytes ·.val), { h with signer := y.2 })

/-- **A holder returns on all cases** where the engine returns, for up to 32 provers. -/
def Holding : Prop := ∀ aes, Sound aes → ∀ (b more : Slice U8) A,
  (∀ sh k (provers : Slice Usize), Holds sh k → Recalls (degreeOf k.terms) A → provers.val.length ≤ 32 →
    Runs (· = ·) (case.held (sh, k) (b, more) provers A) (heldSheets aes sh k (bytes b.val) (bytes more.val) (nats provers.val) A)) ∧
  (∀ k S j, case.Sheets.last S j k = lastSheet k S j) ∧
  ∀ (h : holder.Holder) shadow x, Holds h.share h.keys → Recalls (degreeOf h.keys.terms) A →
    ownAccount aes h (bytes b.val) (bytes more.val) shadow A = .ok x → case.prove h (b, more) shadow A ⦃ r h' => Matches (bytes ·.val = ·) r x.1 ∧ h' = x.2 ⦄

end Refine.FrazilRobust
