import Refine.FrazilRobust.Statement.Draw
import Refine.Frazil.Statement.Batch
import Rust.FrazilRobust.Funs.Dead
/-! # The programs of a batch and of the run for u, descriptions, and the given wires of a dead batch

Sections 4 and 5 of specs/frazil-robust.md. The programs are scripts of calls of the engine and of the builder of Frazil, which are
taken as they return. -/
noncomputable section
namespace Refine.FrazilRobust
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group Share)
open seed_engine (Abort)
open seed_engine.keys (Keys Terms)
open Common (Bytes Vec)
open Refine.SeedEngine.Large (P)
open frazil.batch (Lift Kits Builder)
open frazil_robust.batch (Layout Opening Row Replies)
open seed_engine.program (Plan Program Wire Public)
open seed_engine.firm.dispute (Read)
open Refine.Frazil.Script

abbrev Res (α : Type) := core.result.Result α Abort
/-- The items of slot s among count on κ slots. -/
def inSlotOf (count κ s : ℕ) : ℕ := (count + κ - 1 - s) / κ

/-! ## The programs -/
/-- Slot k lists the lifts of its nonces and then its kits. -/
def slotCalls (p : Profile) (s : items.Source) (senders k : ℕ) : StateT Builder Result (List (Array (alloc.vec.Vec Lift) 2#usize) × List Kits) := do
  let o := s.order
  (fun c => (fun x => ((), { c with program := x })) <$> Program.turn_to c.program (word k) : StateT Builder Result Unit)
  let a ← if k < o.attempts.val then ([·]) <$> (fun c => Builder.lifted c p o.short (word (inSlotOf o.attempts.val s.slots.val k)) :
    StateT Builder Result _) else pure []
  let b ← if k < o.kits.val then ([·]) <$> (fun c => Builder.kits c p (word (inSlotOf o.kits.val s.slots.val k)) (set senders) :
    StateT Builder Result _) else pure []
  pure (a, b)
/-- A firm batch with a check ring of 22 bits. e_o opens from all, or from the first f + 1 preparers on one slot. -/
def laidOut (p : Profile) (t : Terms) (s : items.Source) : Result (Res (Layout × Plan)) := do
  let c ← seed_engine.program.firm.Program.firm t (set (crew s))
  let c ← Program.check_ring c 22#usize
  let senders := if 1 < s.slots.val then crew s else setOf ((rising (crew s)).take (p.f.val + 1))
  let x ← (List.range s.slots.val).mapM (slotCalls p s senders) ⟨c, set (crew s), false, vec []⟩
  let kits := x.1.flatMap (·.2)
  let z ← Program.finish x.2.program
  match z with
  | .Err e => pure (.Err e)
  | .Ok G =>
    let kept ← kits.mapM fun l => l.verdicts.val.mapM (seed_engine.firm.lanes.Plan.reply G)
    pure ((kept.mapM fun l : List (Option Public) => l.mapM id).elim (.Err .Order) fun u => .Ok (⟨vec (x.1.flatMap (·.1)), vec kits, vec (u.map vec)⟩, G))
/-- Slot k of the run has three given wires and one open place. -/
def rowCalls (s : items.Source) (k : ℕ) : Calls Row := do
  let here := inSlotOf s.order.attempts.val s.slots.val k
  turnTo k
  let x ← given (.Z 17#usize) (2816 * here) 0
  let key ← given (.Z 17#usize) 2816 0
  let minus ← given (.Z 17#usize) (256 * here) 0
  (⟨x, key, minus, ·⟩) <$> opens (star x key minus) (crew s)
/-- A firm run with a check ring of 17 bits, one name, packed places, the bytes of the audited set in round 1, and one tally. -/
def openedOut (t : Terms) (s : items.Source) : Result (Res (Opening × Plan)) := do
  let c ← seed_engine.program.firm.Program.firm_run t (set (crew s))
  let c ← Program.check_ring c 17#usize
  let c ← seed_engine.program.runs.Program.named c 0#usize 0#usize
  let c ← Program.pack c true
  let x ← (List.range (min s.slots.val s.order.attempts.val)).mapM (rowCalls s) c
  let c ← seed_engine.program.firm.Program.append x.2 1#usize (word ((s.order.attempts.val + 7) / 8))
  let y ← seed_engine.program.runs.Program.tally c 1#usize 1#usize
  let z ← seed_engine.program.runs.Program.grow y.2
  match z.1 with
  | .Err e => pure (.Err e)
  | .Ok G => pure (.Ok (⟨vec x.1, y.1⟩, G))
/-- g₀ of the run, from the last digest of its batch. -/
def runName (g : Group) (s : items.Source) (last : Bytes) : Bytes :=
  digest "seed-engine/run" (bytes g.kid.val ++ bytes g.setup.val ++ le 4 (crew s) ++ last)
/-- The lifts of part a in slot k. The last one is the sign, which is kept under no place. -/
def liftsOf (L : Layout) (k a : ℕ) : List Lift := L.nonces.val[k]?.elim [] fun x => (x.val[a]!).val
structure Shaped (s : items.Source) (L : Layout) : Prop where
  slots : L.nonces.val.length = min s.slots.val s.order.attempts.val ∧ L.kits.val.length = min s.slots.val s.order.kits.val
  nonces : ∀ k < L.nonces.val.length, ∀ a < 2, (liftsOf L k a).length = 5 + a ∧
    ∀ l ∈ (liftsOf L k a).zipIdx, l.1.square.isSome ∧ (l.1.kept.isSome ↔ l.2 < 4 + a)
  kits : ∀ l ∈ L.kits.val, l.circle.val.length = 22 ∧ l.low.val.length = 15 ∧ l.verdicts.val.length = 128
  kept : L.kept.val.map (·.val.length) = L.kits.val.map fun _ => 128

/-! ## Replies -/
/-- The numbers and the words of bits of each public vector. -/
structure Heard where (wide bits : ℕ → List U64)
def heardIn (v : alloc.vec.Vec seed_engine.store.Data) : Heard := ⟨fun i => Batch.numbers v (word i), fun i => Batch.packedBits v (word i)⟩
/-- x gives these replies for the first n public vectors. -/
def Hears {R : Type} (I : Replies R) (x : R) (n : ℕ) (h : Heard) : Prop :=
  ∀ u : Public, u.val < n → I.wide x u ⦃ r => r.val = h.wide u.val ⦄ ∧ I.bits x u ⦃ r => r.val = h.bits u.val ⦄
/-- The square and the kept reply of a lift are among them, on count lanes. -/
def Lifted (n : ℕ) (h : Heard) (count : ℕ) (l : Lift) : Prop :=
  (∀ u ∈ l.square, u.val < n ∧ (h.wide u.val).length = count) ∧ ∀ u ∈ l.kept, u.val < n ∧ count ≤ 64 * (h.bits u.val).length
/-- All replies that descriptions, kits and a dead batch read are in. -/
structure Replied (s : items.Source) (L : Layout) (n : ℕ) (h : Heard) : Prop where
  nonces : ∀ k < L.nonces.val.length, ∀ a < 2, ∀ l ∈ liftsOf L k a, Lifted n h (places a * inSlotOf s.order.attempts.val s.slots.val k) l
  kits : ∀ l ∈ L.kits.val.zipIdx, let count := inSlotOf s.order.kits.val s.slots.val l.2
    (l.1.shown.val < n ∧ (h.wide l.1.shown.val).length = count) ∧ (∀ a ∈ l.1.circle.val ++ l.1.low.val, Lifted n h count a) ∧
    ∀ u ∈ (L.kept.val[l.2]!).val, u.val < n ∧ count ≤ 64 * (h.bits u.val).length

/-! ## Descriptions and nonces -/
/-- The bits of the ring of lift i of a part. -/
def liftBits (a i : ℕ) : ℕ := 17 - a - if i < 4 + a then i else 0
/-- The squares of lift i of a part, and the replies of the places that it keeps, for nonce number n of its slot. -/
def toldLift (h : Heard) (a n : ℕ) (l : Lift × ℕ) : Bytes := let len := places a; let b := liftBits a l.2
  (l.1.square.elim [] fun u => pack b ((nats (((h.wide u.val).drop (len * n)).take len)).map (· % 2 ^ b))) ++
    l.1.kept.elim [] fun u => le (len / 8) (wide (((h.bits u.val).drop (len / 64 * n)).take (len / 64)))
def description (h : Heard) (s : items.Source) (L : Layout) (y : ℕ) : Bytes :=
  (List.range 2).flatMap fun a => (liftsOf L (slotOf s y) a).zipIdx.flatMap (toldLift h a (y / s.slots.val))
/-- The drawn wires that a nonce reads, with the first lane and the count. -/
def drawnFor (s : items.Source) (L : Layout) (y : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range 2).flatMap fun a => (liftsOf L (slotOf s y) a).map fun l => (l.drawn.val, places a * (y / s.slots.val), places a)
/-- The lifted bit at place k, from a description and the m planes ρ of the drawn lanes. An odd square counts as the even number below it. -/
def liftAt (m : ℕ) (b : Bytes) (ρ : List U64) (a i k : ℕ) : GR m 17 :=
  let len := places a; let n := liftBits a i
  let x := b.drop (13280 * a + ∑ e ∈ Finset.range i, len / 8 * (liftBits a e + 1))
  let θ := (split n len (number (x.take (len / 8 * n))))[k]!
  liftedG (laneG m 17 len ρ k) ((θ - θ % 2 : ℕ) : Zn 17) (i < 4 + a ∧ (number ((x.drop (len / 8 * n)).take (len / 8))).testBit k)
/-- Place k of X = (x₁, 2 x₂): the bits below the sign, and the sign, which counts -(2^w - 1). -/
def nonceAt (m : ℕ) (b : Bytes) (ρ : List (List U64)) (k : ℕ) : GR m 17 :=
  let a := if k < 1280 then 0 else 1; let w := 4 + a; let l (i : ℕ) := liftAt m b ρ[5 * a + i]! a i (k - 1280 * a)
  2 ^ a * (∑ i ∈ Finset.range w, 2 ^ i * l i - (2 ^ w - 1) * l w)
/-- e_o and the replies under the masks of the verdict bits of kit y, and e_u of attempt y. -/
def toldIn (t : items.Told) : ℕ × ℕ := (t.shown.val, t.kept.val)
def toldOf (h : Heard) (s : items.Source) (L : Layout) (y : ℕ) : ℕ × ℕ := let k := slotOf s y; let n := y / s.slots.val
  (L.kits.val[k]?.elim 0 fun l => (nats (h.wide l.shown.val))[n]! % 2 ^ 32,
    ((L.kept.val[k]!).val.mapIdx fun j u => (bit (h.bits u.val) n).toNat * 2 ^ j).sum)
def openedU (h : Heard) (s : items.Source) (O : Opening) (y : ℕ) : List ℕ := O.rows.val[slotOf s y]?.elim [] fun r =>
  (List.range 256).map fun i => (nats (h.wide r.shown.val))[256 * (y / s.slots.val) + i]! % 2 ^ 32

/-! ## A dead batch -/
/-- The lifts under o - E_lo with their weights modulo 2^64. -/
def weighedLifts (l : Kits) : List (Lift × Zn 64) := l.circle.val.mapIdx (fun i a => (a, 2 ^ i)) ++ l.low.val.mapIdx fun i a => (a, -2 ^ i)
/-- The factor a = w (1 - 2e) / (-1 - 2x) and the term w e - a x of a lift in lane k, for the even root x of its square. -/
def lineAt (h : Heard) (l : Lift × Zn 64) (k : ℕ) : Zn 64 × Zn 64 := l.1.square.elim (l.2, 0) fun u =>
  let θ := (nats (h.wide u.val))[k]!; let x := evenRoot 64 ((θ - θ % 2 : ℕ) : Zn 64)
  let e : Zn 64 := (l.1.kept.any fun v => bit (h.bits v.val) k).toNat
  let a := Ring.inverse (-1 - 2 * x) * (1 - 2 * e) * l.2
  (a, e * l.2 - a * x)
def IsAid (h : Heard) (s : items.Source) (L : Layout) (A : dead.Aid) : Prop := A.slots = s.slots ∧
  A.covered.val.map (fun x => (x.1, x.2.val.map fun y => (y.1, y.2.val.map fun z => ((z.1.val : Zn 64), (z.2.val : Zn 64))))) =
    L.kits.val.map fun l => (l.covered, (weighedLifts l).map fun a => (a.1.drawn, (List.range (h.wide l.shown.val).length).map (lineAt h a)))
/-- What lane i of the given wire w is cut into: lanes of drawn wires and the carried ϱ, with factors and a term modulo 2^32. -/
def cutOf (A : dead.Aid) (w : Wire) (i : Usize) : List (Read × ℕ) × ℕ :=
  let here := A.covered.val.zipIdx.filter fun x => x.1.1 = w ∧ x.1.2.val ≠ []
  let lane (y : Wire × alloc.vec.Vec (U64 × U64)) := y.2.val[i.val]!
  (here.flatMap fun x => x.1.2.val.map (fun y => (.Lane y.1 i, (lane y).1.val % 2 ^ 32)) ++ [(.Carried (word (A.slots.val * i.val + x.2)), 2 ^ 32 - 1)],
    (here.flatMap fun x => x.1.2.val.map fun y => (lane y).2.val).sum % 2 ^ 32)

/-! ## Claims -/
variable [X : Ext]
/-- **The programs are these scripts,** and a layout has the numbers of lifts, verdict bits and replies that the other claims ask for. -/
def Programs : Prop := Words64 → ∀ (g : Group) t s, let p := g.profile; Robust p → IsSource g s →
  Layout.new p t s = laidOut p t s ∧ Opening.new t s = openedOut t s ∧ (∀ L G, Layout.new p t s = .ok (.Ok (L, G)) → Shaped s L) ∧
  (∀ O G, Opening.new t s = .ok (.Ok (O, G)) → O.rows.val.length = min s.slots.val s.order.attempts.val) ∧
  ∀ last : Digest, batch.name g s last ⦃ r => bytes r.val = runName g s (bytes last.val) ⦄

omit X in
/-- **A run and a relay give the replies that they hold.** -/
def Hearing : Prop :=
  (∀ r, Hears seed_engine.run.Run.Insts.Frazil_robustBatchReplies r r.store.publics.val.length (heardIn r.store.publics)) ∧
  ∀ c, Hears seed_engine.relay.Relay.Insts.Frazil_robustBatchReplies c c.publics.val.length (heardIn c.publics)

omit X in
/-- **Descriptions, drawn wires and public terms.** -/
def Describes : Prop := Words64 → ∀ (R : Type) (I : Replies R) x n h g s, Hears I x n h → Robust g.profile → IsSource g s → ∀ y : Usize,
  (∀ L, Shaped s L → (y.val < s.order.attempts.val →
      Layout.reads L s y ⦃ r => r.val.map (fun a => (a.1.val, a.2.1.val, a.2.2.val)) = drawnFor s L y.val ⦄ ∧
      (Replied s L n h → Layout.describe I L s x y ⦃ r => bytes r.val = description h s L y.val ∧ r.val.length = 30752 ⦄)) ∧
    (y.val < s.order.kits.val → Replied s L n h → Layout.told I L s x y ⦃ r => toldIn r = toldOf h s L y.val ⦄) ∧
    (Replied s L n h → dead.Aid.new I L s.slots x ⦃ IsAid h s L ⦄)) ∧
  ∀ O : Opening, y.val < s.order.attempts.val → (∃ r ∈ O.rows.val[slotOf s y.val]?, r.shown.val < n ∧
    (h.wide r.shown.val).length = 256 * inSlotOf s.order.attempts.val s.slots.val (slotOf s y.val)) →
    Opening.shown I O s x y ⦃ r => nats r.val = openedU h s O y.val ⦄

omit X in
/-- **The points of a nonce,** on all descriptions and on eleven runs of m planes. -/
def Nonces : Prop := Words64 → batch.DESCRIBED ⦃ r => r.val = 30752 ⦄ ∧ ∀ (m : Usize) (b : Slice U8) (ρ : Slice (alloc.vec.Vec U64)), Degree m.val →
  (∀ v ∈ ρ.val.zipIdx, v.1.val.length = m.val * if v.2 < 5 then 1280 else 1536) → batch.nonce m b ρ ⦃ r =>
    if b.val.length = 30752 ∧ ρ.val.length = 11 then ∃ x, r = .Ok x ∧ nats x.val.val = planes 2816 (nonceAt m.val (bytes b.val) (ρ.val.map (·.val)))
    else r = .Err .Malformed ⦄

omit X in
/-- **What the search reads of given wires,** on lanes that the lines have, and the carried points of a preparer modulo 2^22. -/
def Cuts : Prop := Words64 → ∀ (A : dead.Aid) w (i : Usize), A.slots.val < 2 ^ 16 → i.val < 2 ^ 32 → A.covered.val.length < 2 ^ 16 →
  (∀ x ∈ A.covered.val, x.2.val.length < 2 ^ 16 ∧ (x.1 = w → ∀ y ∈ x.2.val, i.val < y.2.val.length)) →
  let Is (r : alloc.vec.Vec (Read × U32)) (t : U32) := (r.val.map fun a => (a.1, a.2.val), t.val) = cutOf A w i
  dead.Aid.Insts.Seed_engineFirmDisputeOuter.reads A w i ⦃ r t => Is r t ⦄ ∧ ∀ kits, let O : dead.Own := ⟨A, kits⟩
    dead.Own.Insts.Seed_engineFirmDisputeOuter.reads O w i ⦃ r t => Is r t ⦄ ∧ dead.Own.Insts.Seed_engineFirmDisputeHeld.carried O i ⦃ r => r = none ⦄ ∧
    dead.Own.Insts.Seed_engineFirmDisputeHeld.carried_wide O i ⦃ r =>
      r.map (nats ·.val) = kits.val.val[i.val]?.map fun k => (nats k.scaled.val).map (· % 2 ^ 22) ⦄

end Refine.FrazilRobust
