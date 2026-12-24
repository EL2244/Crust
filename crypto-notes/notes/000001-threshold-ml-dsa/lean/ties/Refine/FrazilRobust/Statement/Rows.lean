import Refine.FrazilRobust.Statement.Rebuild
import Refine.SeedEngineFirm.Statement.Record
import Refine.SeedEngineFirm.Statement.Origin
import Rust.FrazilRobust.Funs.Case
/-! # Cases and the public parts of their rows

Section 7 of specs/frazil-robust.md, at a shadow: the case, and the calls on the sheet of the prover j. -/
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
open seed_engine.program (Plan)
open seed_engine.firm.account.sheet (Sheet)
open seed_engine.firm.account.record (Record Sent)
open seed_engine.firm.mirror (Mirror)
open seed_engine.firm.dispute (Basic)
open Refine.SeedEngineFirm (birthBytes logIn)
open Refine.Frazil.Script (word vec)

/-- The first byte of a case with its source, and the digest of what goes beside it. -/
def headOf (kind : ℕ) (s : items.Source) : Bytes := le 1 kind ++ birthBytes s.birth
def besideOf (b : Bytes) : Bytes := digest "frazil-robust/beside" b
/-- A case with its sheet. -/
def IsCase (a : alloc.vec.Vec U8 × Sheet) (y : Bytes × Sheet) : Prop := bytes a.1.val = y.1 ∧ a.2 = y.2

/-! ## A dispute -/
/-- Each group of open elements with its weights. -/
def weighed (z : List Sheaf) (w : Both) : List (Sheaf × Both) := z.mapIdx fun i b => let n := countsOf (z.take i)
  (b, if OverP b.kind then ⟨[], (w.p.drop n.2).take b.count⟩ else ⟨(w.k.drop n.1).take b.count, []⟩)
/-- The row in K, and that modulo P if it has an open element. -/
def bothRows (k : List (K × K) × K) (p : List (Six × Six) × Six) (wide : Prop) : List Entry :=
  .row .K (dataK (k.1.map (·.1))) (dataK (k.1.map (·.2))) (dataK [k.2]) ::
    if wide then [.row .Large6 (dataSix (p.1.map (·.1))) (dataSix (p.1.map (·.2))) (dataSix [p.2])] else []
namespace Tale
variable (p : Profile) (y : Tale)
/-- The positions under the terms for keepers, the cell that body i reads, and the public part of number i. -/
def guarded (b : Sheaf) : List ℕ := if b.kind = 2 then List.range' b.position (b.stop - b.position) else []
def cell (i : ℕ) : ℕ := firstCell p y.numbers[i]!
def told (i : ℕ) : Fp := numberTold y.hashes[i]! y.seats[i]!.shown y.seats[i]!.told.1
/-- The public right factors in K: κ*, and the reply under the mask of the verdict bit. -/
def rightsTold (b : Sheaf) : List K :=
  if b.kind = 1 then [kOf (y.shown.take 32), kOf (y.shown.drop 32)]
  else if b.kind = 3 then [(y.seats[b.position]!.told.2.testBit (y.cell p b.position)).toNat] else []
/-- The view holds the public terms of all masked positions. -/
structure Public (g : Group) (h : ℕ) : Prop extends y.Told g h where
  shown : 0 < y.released → y.shown.length = 64
  terms : ∀ s ∈ y.seats, Bounded 256 (2 ^ 17) s.shown ∧ s.told.1 < 2 ^ 22
end Tale
/-- The public parts of the rows of j, from its open elements and its sketches. -/
def disputeShadow (g : Group) (t : Terms) (j : ℕ) (y : Tale) (x : Feud) (sent ψ : Both) : Calling (Bytes × Sheet) := do
  let z := y.sheaves g.profile x.height; let n := countsOf z; let others := (rising y.signers).erase j
  test ((sent.k.length, sent.p.length) = n ∧ ψ.k.length = others.length ∧ ψ.p.length = (if 0 < n.2 then others.length else 0) ∧
    y.signers.testBit j) .Order
  let w ← rich (x.weights n)
  let L := weight pointP 0 y.signers j
  let masks := ((weighed z w).filter (·.1.kind = 4)).map fun b => b.2.p.getD 0 0 * inSix (L * y.told b.1.position)
  let k := ((z.flatMap (y.rightsTold g.profile)).map (0, ·), (sent.under w).1 + ψ.k.sum)
  let p := ((z.flatMap Tale.guarded).map fun i => (0, inSix (y.told i - y.numbers[i]!)),
    masks.sum - (sent.under w).2 + ((others.zip ψ.p).map fun a => if j < a.1 then a.2 else -a.2).sum)
  let s ← sheetOn t j none (bothRows k p (0 < n.2))
  pure (le 1 1 ++ y.bytes x, s)

/-! ## (Z1), (A2) and single keys -/
def lanesShadow (g : Group) (t : Terms) (j : ℕ) (y : Tale) (i : ℕ) (v : Bytes) (sums : List F) : Calling (Bytes × Sheet) := do
  let d ← plainly (orElse .Order (y.sentUnder i))
  test (v.length = 32 ∧ sums.length = lanes g.profile) .Order
  let s ← sheetOn t j none [.plain .F sums.length (dataF (sums.map (-·)))]
  let a := y.seats[i]!.attempt
  pure (le 1 2 ++ le 1 a.2 ++ le 1 i ++ y.hashes[i]! ++ d ++ v ++ y.sources[a.1]?.elim [] (birthBytes ·.birth), s)
/-- The rows of (A2) for one attempt. -/
def auditRows (first second : List ℕ) (mu : F) (keys : K) : List Entry :=
  [.lowered 17 17 64 first, .lowered 17 17 64 second, .plain .F 1 (dataF [mu]), .plain .K 1 (dataK [keys])]
def sumsShadow (g : Group) (t : Terms) (j : ℕ) (s : items.Source) (last v : Bytes) (K : List ℕ) (texts : Bytes) (sent : List Totals) :
    Calling (Bytes × Sheet) := do
  let m := degreeOf t
  test (sent.length = K.length ∧ texts.length = 30752 * K.length ∧ v.length = 32) .Order
  let rows ← (K.zip sent).zipIdx.mapM fun a => do
    let w ← rich (blend g.profile last a.1.1 v)
    let x := w.sums m (nonceTold m (textAt texts a.2)) [] []
    pure (auditRows (lessWide x.first a.1.2.first) (lessWide x.second a.1.2.second) (-a.1.2.mu) a.1.2.keys)
  let sheet ← sheetOn t j none rows.flatten
  pure (headOf 3 s ++ last ++ v ++ besideOf texts ++ setBytes s.order.attempts.val K, sheet)
/-- All keys of these attempts. -/
def keysOf (p : Profile) (s : items.Source) (K : List ℕ) : List Wish := K.flatMap fun y => (siteOf p s y).keys
def keysShadow (g : Group) (t : Terms) (j : ℕ) (s : items.Source) (set : List ℕ) (sent : List K) : Calling (Bytes × Sheet) := do
  test (sent.length = (keysOf g.profile s set).length) .Order
  let sheet ← sheetOn t j none [.plain .K sent.length (dataK sent)]
  pure (headOf 4 s ++ setBytes s.order.attempts.val set, sheet)

variable [X : Ext]
/-! ## The run for u -/
/-- The m planes of count vectors of len places in a slot, from the planes f of each attempt. -/
def laid (κ slot m count len : ℕ) (f : ℕ → List ℕ) : List ℕ :=
  (List.range m).flatMap fun c => (List.range count).flatMap fun a => ((f (κ * a + slot)).drop (len * c)).take len
/-- The plan has the given wire for minus r of each slot, with its count. -/
def Lays (s : items.Source) (G : Plan) (O : batch.Opening) : Prop := ∀ r ∈ O.rows.val.zipIdx,
  r.1.minus.val < G.nodes.val.length ∧ (SeedEngine.Batch.node G r.1.minus.val).count.val = 256 * inSlotOf s.order.attempts.val s.slots.val r.2
/-- Gives X, minus r and the key in each slot. -/
def giveRows {σ : Type} (give : σ → seed_engine.program.Wire → alloc.vec.Vec U64 → Result σ) (s : items.Source) (m : ℕ) (O : batch.Opening)
    (x minus key : ℕ → List ℕ) (M : σ) : Calling σ := O.rows.val.zipIdx.foldlM (init := M) fun M r => do
  let count := inSlotOf s.order.attempts.val s.slots.val r.2
  let M ← ask (give M r.1.x (wordsOf (laid s.slots.val r.2 m count 2816 x)))
  let M ← ask (give M r.1.minus (wordsOf (laid s.slots.val r.2 m count 256 minus)))
  ask (give M r.1.key (wordsOf (key r.2)))
/-- What the engine keeps when wires are given: the plan stays. -/
def Steady : Prop := ∀ (M : Mirror) w x M', Mirror.give_wide M w x = .ok M' → M'.plan = M.plan
def checkShadow {S : Type} (I : Sent S) (t : Terms) (s : items.Source) (last texts : Bytes) (sent : S) : Calling (Bytes × case.Rows) := do
  let m := degreeOf t
  let (O, G) ← call (batch.Opening.new t s)
  let tally ← ask (seed_engine.firm.lanes.Plan.last_tally G)
  let (M, r) ← call (I.shadow sent tally.1)
  test (texts.length = 30752 * s.order.attempts.val) .Order
  demand (Lays s M.plan O ∧ r.views.val.length < 2 ^ 32 ∧ r.opened.val.length < 2 ^ 48)
  let M ← giveRows Mirror.give_wide s m O (fun a => nonceTold m (textAt texts a)) (fun _ => List.replicate (m * 256) 0)
    (fun _ => List.replicate (m * 2816) 0) M
  pure (headOf 5 s ++ last ++ besideOf texts ++ (logIn r).bytes, ⟨t, M, r, s.rid, O.check⟩)
/-- The sheet on prover j. The mirror keeps what it has formed. -/
def rowsSheet {S : Type} (I : Sent S) (R : case.Rows) (j : Usize) (k : Option Keys) (sent : S) : Result (Res Sheet × case.Rows) := do
  let s ← Sheet.new R.terms j k
  let x ← Sheet.check I s k R.mirror (sliceOf (vec [R.rid]), R.record) sent R.check
  pure (match x.1 with | .Ok _ => .Ok x.2.1 | .Err e => .Err e, { R with mirror := x.2.2 })

/-! ## A dead batch -/
/-- The nine bytes that name a basic row. -/
def askBytes : Basic → Bytes
  | .Join => le 1 0 ++ le 4 0 ++ le 4 0
  | .Word ring => le 1 1 ++ le 4 (if ring = .K then 0 else 1) ++ le 4 0
  | .Lane w i => le 1 2 ++ le 4 w.val ++ le 4 i.val
  | .Carried _ n => le 1 3 ++ le 4 n.val ++ le 4 0
/-- The origin of the wire of a lane. Other rows have none. -/
def originOf (G : Plan) : Basic → Bytes
  | .Lane w _ => SeedEngineFirm.origin G w.val
  | _ => []
/-- The row that nine bytes name. Carried value n is ϱ of kit n. -/
def rowIn (s : items.Source) (G : Plan) (b : Bytes) : Calling Basic := do
  test (9 ≤ b.length) .Malformed
  let kind := (b.getD 0 0).val; let u := number ((b.drop 1).take 4); let v := number ((b.drop 5).take 4)
  let tally ← ask (seed_engine.firm.lanes.Plan.last_tally G)
  if kind = 0 ∧ u + v = 0 then pure .Join
  else if kind = 1 ∧ u < tally.2.val.length ∧ v = 0 then pure (.Word tally.2.val[u]!)
  else if kind = 2 then do
    let x ← ask (seed_engine.firm.lanes.Plan.basic G (word u) (word v))
    plainly (orElse .Order ((x.filter (·.2.2 = none)).map fun a => .Lane a.1 (word v)))
  else if kind = 3 ∧ u < s.order.kits.val ∧ v = 0 then pure (.Carried (.Z 22#usize) (word u)) else plainly (.error .Order)
/-- The row on one value of a ring. Modulo 2^n it is lowered from the held bits to the last ring of the tally. -/
def valueRow (G : Plan) (ring : Batch.Ring) (x : Option Data) (sheet : Sheet) : Calling Sheet := do
  let x ← plainly (orElse .Order x)
  match ring with
  | .Z n =>
    let tally ← ask (seed_engine.firm.lanes.Plan.last_tally G)
    match tally.2.val.getLast? with
    | some (.L bits) =>
      let held ← ask (Plan.held G n)
      Entry.on sheet (.lowered held.val bits.val 1 (nats (wideIn x)))
    | _ => Entry.on sheet (.plain (.Z n) 1 x)
  | ring => Entry.on sheet (.plain ring 1 x)
def basicRow (k : Option Keys) (s : items.Source) (G : Plan) (last : Digest) (row : Basic) (x : Option Data) (sheet : Sheet) : Calling Sheet := do
  let tally ← ask (seed_engine.firm.lanes.Plan.last_tally G)
  match row with
  | .Join => changed (Sheet.word sheet k (s.rid, 0#usize, s.rid) (s.birth.preparers, sliceOf (vec [.K]), .K) x)
  | .Word ring => changed (Sheet.word sheet k (s.rid, tally.1, last) (s.birth.preparers, sliceOf tally.2, ring) x)
  | .Lane w i =>
    let found ← ask (seed_engine.firm.lanes.Plan.basic G w i)
    let a ← plainly (orElse .Order found)
    valueRow G a.2.1 x sheet
  | .Carried ring _ => valueRow G ring x sheet
/-- Minus a claim modulo a power of two. Other claims stay. -/
def negated : Data → Calling Data
  | .Wide x => pure (.Wide (wordsOf (negWide (nats x.val))))
  | .L l => if l.val = [] then pure (.Wide (vec [])) else
      (.L ∘ vec) <$> l.val.mapM fun y => ask (seed_engine.lam.Lam.minus seed_engine.lam.Lam.ZERO y 32#usize)
  | d => pure d
def basicShadow (t : Terms) (j : ℕ) (s : items.Source) (G : Plan) (last : Digest) (row : Basic) (claim : Data) : Calling (Bytes × Sheet) := do
  let sheet ← ask (Sheet.new t (word j) none)
  let x ← if ∃ r, row = .Word r then pure claim else negated claim
  let sheet ← basicRow none s G last row (some x) sheet
  pure (headOf 6 s ++ askBytes row ++ (if ∃ r, row = .Word r then bytes last.val else []) ++ originOf G row, sheet)
/-- The digest before the commit of the last tally, or zeros before this round. -/
def beforeCommit (G : Plan) (views : List Digest) : Calling Bytes := do
  let tally ← ask (seed_engine.firm.lanes.Plan.last_tally G)
  demand (0 < tally.1.val)
  pure (views[tally.1.val - 1]?.elim (zeros 64) (bytes ·.val))

/-! ## Claims -/
/-- **The cases after the message.** -/
def LateCases : Prop := ∀ aes, Sound aes → ∀ g t (j : Usize) s, FirmGroup g → Valid t → Serves t g.profile → j.val < 32 → let y := tale s
  (∀ x sent ψ a b, y.Public g x.height.val → IsBoth sent a → IsBoth ψ b →
    Runs IsCase (case.dispute (g, t, j) (s, x) sent ψ) (disputeShadow g t j.val y (feud x) a b)) ∧
  ∀ (i : Usize) (v : Slice U8) (sums : Slice seed_engine.fq.F), y.Told g 0 → RedF sums.val →
    Runs IsCase (case.lanes (g, t, j) s (i, v) sums) (lanesShadow g t j.val y i.val (bytes v.val) (elsF sums.val))

/-- **The cases on an audit and on the run for u.** -/
def EarlyCases : Prop := ∀ aes, Sound aes → ∀ g t (j : Usize) s (last : Digest) (texts : Slice U8), FirmGroup g → Valid t → Serves t g.profile → IsSource g s →
  (∀ K : Slice Usize, K.val.length ≤ 8 → (∀ y ∈ K.val, y.val < s.order.attempts.val) →
    (∀ (v : Slice U8) (sent : Slice audit.Sums) z, List.Forall₂ IsTotals sent.val z → (∀ x ∈ z, x.Fits (deg g.profile)) →
      Runs IsCase (case.sums (g, t, j) (s, last, v) (K, texts) sent) (sumsShadow g t j.val s (bytes last.val) (bytes v.val) (nats K.val) (bytes texts.val) z)) ∧
    ∀ sent : Slice seed_engine.k.K, Runs IsCase (case.keys (g, t, j) s K sent) (keysShadow g t j.val s (nats K.val) (elsK sent.val))) ∧
  Steady ∧ ∀ (S : Type) (I : Sent S) sent, Runs (fun a y => (bytes a.1.val, a.2) = y) (case.check I t (s, last) texts sent)
      (checkShadow I t s (bytes last.val) (bytes texts.val) sent) ∧
    ∀ R k, case.Rows.sheet I R j k sent = rowsSheet I R j k sent

/-- **The case on a claim in a dead batch.** A reader moves nine bytes on. -/
def DeadCases : Prop := Words64 → (∀ row, case.ask row ⦃ r => bytes r.val = askBytes row ⦄) ∧ ∀ s G,
  (∀ (b : Slice U8) (r : letter.Reader) x, r.val ≤ b.val.length → (rowIn s G ((bytes b.val).drop r.val)).run = .ok x →
    case.row s G b r ⦃ y r' => Matches (· = ·) y x ∧ (r.val + 9 ≤ b.val.length → r'.val = r.val + 9) ⦄) ∧
  (∀ (views : Slice Digest) x, (beforeCommit G views.val).run = .ok (.ok x) → case.last G views ⦃ r => bytes r.val = x ⦄) ∧
  ∀ t (j : Usize) last row claim, s.birth.body.val.length = 39 →
    Runs IsCase (case.basic (t, j) (s, G, last) row claim) (basicShadow t j.val s G last row claim)

end Refine.FrazilRobust
