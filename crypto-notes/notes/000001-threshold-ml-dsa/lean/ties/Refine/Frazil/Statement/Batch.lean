import MoulinTables.Statement.Engine.Gates
import Refine.Frazil.Statement.Draw
import Refine.Frazil.Statement.Keys
import Refine.Frazil.Statement.Script
import Refine.SeedEngine.Statement.Gr
import Rust.FrazilRun.Funs.Batch
/-! # A party in a batch

Section 4 of specs/frazil.md, with nonces in its section 12: what a party gives between the rounds, and what it holds at the pass. The calls start, take,
send and finish of the engine are taken as they return. Laid, Took and Passed name what the claims ask of their results. -/
noncomputable section
namespace Refine.Frazil.Batch
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil Refine.SeedEngine Classical
open frazil.profile (Profile)
open frazil.items (Order Made)
open frazil.key (Share)
open frazil.batch (Lift Nonces Kits Layout)
open seed_engine.program (Plan Wire Public)
open seed_engine.run (Run)
open seed_engine.store (Data)
open Refine.Frazil.Script (vec word)
open Refine.SeedEngine.Large (P)
open _root_.MoulinTables.Two (near)

/-! ## The vectors of a run -/
deriving instance Inhabited for seed_engine.program.Ring, seed_engine.program.Op, seed_engine.program.Node
/-- What a plan says of wire w. -/
def node (G : Plan) (w : ℕ) : seed_engine.program.Node := G.nodes.val[w]!
/-- The numbers, or the words of bits, at place i of a list of vectors. -/
def numbers (v : alloc.vec.Vec Data) (i : Usize) : List U64 := match v.val[i.val]? with | some (.Wide x) => x.val | _ => []
def packedBits (v : alloc.vec.Vec Data) (i : Usize) : List U64 := match v.val[i.val]? with | some (.Words x) => x.val | _ => []
/-- Numbers as words. -/
def words (l : List ℕ) : alloc.vec.Vec U64 := vec (l.map fun x => ⟨.ofNat 64 x⟩)
/-- The run after the caller has given the points of a wire. -/
def give (r : Run) (g : Wire × List ℕ) : Run := { r with store.points := vec (r.store.points.val.set g.1.val (.Wide (words g.2))) }
/-- A run that is stopped holds no points, values, private vectors, claims or own lists. -/
def stopped (r : Run) : Run :=
  let nothing (n : ℕ) : alloc.vec.Vec Data := vec (List.replicate n .None)
  { r with stage := .Stopped, link := none, claims := vec [], kept := vec [], lists := vec [], active := vec []
           store := ⟨nothing r.plan.nodes.val.length, nothing r.plan.nodes.val.length, r.store.publics,
             nothing r.plan.steps.val.length, vec []⟩ }

/-! ## Lifted bits, in lane i among count lanes of m planes, modulo 2^n -/
section
variable (r : Run) (m n count : ℕ)
/-- The bit under a drawn value, or the bit that was kept under it. A value modulo 2 is its own lift. -/
def lifted (l : Lift) (i : ℕ) : GR m n :=
  let ρ := laneG m n count (numbers r.store.points l.drawn) i
  match l.square with
  | none => ρ
  | some s => liftedG ρ ((nats (numbers r.store.publics s))[i]! : ℕ) (l.kept.any fun e => bit (packedBits r.store.publics e) i)
/-- The number with these bits, lowest first. -/
def binary (bits : List Lift) (i : ℕ) : GR m n := (bits.mapIdx fun k l => 2 ^ k * lifted r m n count l i).sum
/-- A place of a nonce: the w bits m_k ⊕ s, and then the sign s, which counts -(2^w - 1). -/
def signed (lifts : List Lift) (i : ℕ) : GR m n :=
  binary r m n count lifts.dropLast i - (2 ^ (lifts.length - 1) - 1) * (lifts.getLast?.map (lifted r m n count · i)).getD 0
/-- One of the opened squares is odd. -/
def OddIn (lifts : List Lift) : Prop := ∃ l ∈ lifts, ∃ s ∈ l.square, ∃ θ ∈ nats (numbers r.store.publics s), Odd θ
/-- The run holds the points, the square and the reply of a lift. -/
def Holds (l : Lift) : Prop := (numbers r.store.points l.drawn).length = m * count ∧
  (∀ s ∈ l.square, (numbers r.store.publics s).length = count) ∧ ∀ e ∈ l.kept, count ≤ 64 * (packedBits r.store.publics e).length
end
def ofNonces (l : Nonces) (a : ℕ) : List Lift := (l.lifts.val[a]!).val
/-- The pieces and the opened bits of adders. -/
def piecesOf (l : Nonces) (a : ℕ) : List Wire := (l.added.val[a]?.map (·.pieces.val)).getD []
def shownOf (l : Nonces) (a : ℕ) : List Public := (l.added.val[a]?.map (·.shown.val)).getD []
def ofKits (l : Kits) : List Lift := l.circle.val ++ l.low.val
def allLifts (L : Layout) : List Lift := (L.nonces.val.flatMap fun l => ofNonces l 0 ++ ofNonces l 1) ++ L.kits.val.flatMap ofKits

/-! ## The work between two rounds -/
section
variable (p : Profile) (o : Order)
/-- The bits in which points modulo 2^n are held: those of the check ring if the check folds. -/
def heldAt (n : ℕ) : ℕ := if Folds p then max n (if 0 < madeKits p o then 22 else ringBits p 0) else n
/-- The attempts and the kits of slot s. -/
def tries (s : ℕ) : ℕ := inSlot p o.attempts.val s
def kitsIn (s : ℕ) : ℕ := inSlot p (madeKits p o) s
variable (sh : Share) (L : Layout) (d : draw.Drawn) (r : Run)
/-- After Join: g₀ Γ - γ for each attempt in two rounds, and -r and the key in each slot. -/
def afterJoin : List (Wire × List ℕ) :=
  let h := heldAt p o (ringBits p 0)
  (L.gammas.val.mapIdx fun y g => (g.1, residues 128 fun i =>
    ((nats sh.gamma.val)[i]! - ((d.attempts.val.map fun x => nats x.gamma.val)[y]!)[i]! : ZMod P))) ++
  L.nonces.val.zipIdx.flatMap fun x =>
    [(x.1.minus, planes (256 * tries p o x.2) fun i => -laneG (deg p) h (256 * tries p o x.2) (d.r.val[x.2]!).val i),
      (x.1.key, planes 2816 (laneG (deg p) h 2816 (sh.ring.val[x.2]!).val))]
/-- Bit i of a vector in words, as a point. -/
def bitIn (m n : ℕ) (v : alloc.vec.Vec Data) (u : Usize) (i : ℕ) : GR m n := ((bit (packedBits v u) i).toNat : ℕ)
/-- The value y of adders in lane i: the opened number with the top step above it, less the forms of all pieces that the holder knows, less 2^w. -/
def addedAt (n : ℕ) (x : Nonces × ℕ) (a i : ℕ) : GR (deg p) n :=
  let m := deg p
  ((shownOf x.1 a).mapIdx fun c e => 2 ^ c * bitIn m n r.store.publics e i).sum + 2 ^ (shownOf x.1 a).length *
    ((ofNonces x.1 a).mapIdx fun c l => 2 ^ min c 1 * lifted r m n (places a * tries p o x.2) l i).sum -
  ((piecesOf x.1 a).mapIdx fun c u => if c % p.n.val = r.me.val then 0 else 2 ^ (c / p.n.val) *
    phi (pointG m n) (inG m n (slotAt p x.2)) (2 ^ (c % p.n.val)) r.me.val * bitIn m n r.store.values u i).sum - 2 ^ (4 + a)
/-- With (D) or (A), lane i of part a: on squares the signed magnitude, or under (H) twice this number plus or less one, and on adders y or 2y + 1. -/
def levered (n : ℕ) (x : Nonces × ℕ) (a i : ℕ) : GR (deg p) n :=
  let count := places a * tries p o x.2
  let h : GR (deg p) n := (half p : ℕ)
  if shownOf x.1 a = [] then 2 ^ half p * binary r (deg p) n count ((ofNonces x.1 a).take (4 + a)) i +
    (1 - h - 2 ^ (half p + (4 + a))) * binary r (deg p) n count ((ofNonces x.1 a).drop (4 + a)) i + h
  else 2 ^ half p * addedAt p o r n x a i + h
/-- With (D) in a deep batch, lane γ i + g gives place 64 g + i. -/
def laneOf (count i : ℕ) : ℕ := if Pulls p 0 ∧ ¬ o.short then count / 64 * (i % 64) + i / 64 else i
/-- Part a of the nonces of a slot, modulo 2^n. -/
def nonce (n : ℕ) (x : Nonces × ℕ) (a i : ℕ) : GR (deg p) n :=
  if Redraws p then levered p o r n x a (laneOf p o (places a * tries p o x.2) i)
  else signed r (deg p) n (places a * tries p o x.2) (ofNonces x.1 a) i
/-- x₁ and 2 x₂, attempt by attempt. -/
def both (x : Nonces × ℕ) : Wire × List ℕ := (x.1.x, planes (2816 * tries p o x.2) fun k =>
  let n := heldAt p o (ringBits p 0)
  if k % 2816 < 1280 then nonce p o r n x 0 (1280 * (k / 2816) + k % 2816)
  else 2 * nonce p o r n x 1 (1536 * (k / 2816) + (k % 2816 - 1280)))
/-- o - E_lo - ϱ for the kits of a slot. -/
def covered (x : Kits × ℕ) : Wire × List ℕ := (x.1.covered, planes (kitsIn p o x.2) fun i =>
  binary r (deg p) 22 (kitsIn p o x.2) x.1.circle.val i - binary r (deg p) 22 (kitsIn p o x.2) x.1.low.val i -
    laneG (deg p) 22 (kitsIn p o x.2) (d.scaled.val[x.2]!).val i)
/-- The slots whose nonces, or kits, are due in the round that was taken last. -/
def dueNonces : List (Nonces × ℕ) := L.nonces.val.zipIdx.filter fun x => (node r.plan x.1.x.val).ready = r.done
def dueKits : List (Kits × ℕ) := L.kits.val.zipIdx.filter fun x => (node r.plan x.1.covered.val).ready = r.done
def gifts : List (Wire × List ℕ) :=
  (if r.done.val = 0 then afterJoin p o sh L d else []) ++ (dueNonces L r).map (both p o r) ++ (dueKits L r).map (covered p o d r)
/-- An odd square ends the batch: in round 1, and where it would be read. -/
def Refuses : Prop := r.done.val = 1 ∧ OddIn r (allLifts L) ∨ (∃ x ∈ dueNonces L r, OddIn r (ofNonces x.1 0 ++ ofNonces x.1 1)) ∨
  ∃ x ∈ dueKits L r, OddIn r (ofKits x.1)
/-- The points of both parts that the party keeps for Commit, modulo 2^64. -/
def formed : List (Array (alloc.vec.Vec U64) 2#usize) :=
  ((dueNonces L r).takeWhile fun x => ¬ OddIn r (ofNonces x.1 0 ++ ofNonces x.1 1)).map fun x =>
    let part (a : ℕ) := words (planes (places a * tries p o x.2) (nonce p o r 64 x a))
    .make 2#usize [part 0, part 1]
end
/-- The batch after its work on the run r with the sources d. -/
def worked (sh : Share) (B : batch.Batch) (d : draw.Drawn) (r : Run) : batch.Batch :=
  let p := sh.group.profile
  { B with drawn := d, x := ⟨vec (B.x.val.val ++ formed p B.order B.layout r)⟩
           run := if Refuses B.layout r then stopped r else (gifts p B.order sh B.layout d r).foldl give r }

/-! ## What the claims ask of the layout, the plan and the run -/
/-- The numbers of slots, lifts and verdict bits. Statement.Layout shows them. -/
structure Shaped (p : Profile) (o : Order) (L : Layout) : Prop where
  slots : L.nonces.val.length = min p.slots.val o.attempts.val ∧ L.kits.val.length = min p.slots.val (madeKits p o) ∧
    L.gammas.val.length = ifTwo p o.attempts.val
  nonces : ∀ l ∈ L.nonces.val, ¬ (Pulls p 2 ∧ ¬ o.short) → (ofNonces l 0).length = 5 ∧ (ofNonces l 1).length = 6
  added : ∀ l ∈ L.nonces.val, ∀ a < 2, if Pulls p 2 ∧ ¬ o.short then (shownOf l a).length = 5 + a ∧ (piecesOf l a).length = (5 + a) * p.n.val
    else shownOf l a = [] ∧ piecesOf l a = []
  kits : ∀ l ∈ L.kits.val, l.circle.val.length = 22 ∧ l.low.val.length ≤ 22 ∧ l.verdicts.val.length = cells p
/-- The caller gives this wire. -/
def Given (G : Plan) (w : Wire) (ring : seed_engine.program.Ring) (count : ℕ) : Prop :=
  ∃ x ∈ G.nodes.val[w.val]?, x.ring = ring ∧ x.op = .Given ∧ x.count.val = count
/-- The plan holds the given wires, the lifts and the opened bits of adders that the layout names. The nonces of all slots are due in one round. -/
structure Laid (p : Profile) (o : Order) (L : Layout) (G : Plan) : Prop where
  shaped : Shaped p o L
  nonces : ∀ x ∈ L.nonces.val.zipIdx, let ring := .Z (word (ringBits p 0))
    Given G x.1.x ring (2816 * tries p o x.2) ∧ Given G x.1.key ring 2816 ∧ Given G x.1.minus ring (256 * tries p o x.2)
  kits : ∀ x ∈ L.kits.val.zipIdx, Given G x.1.covered (.Z 22#usize) (kitsIn p o x.2)
  gammas : ∀ g ∈ L.gammas.val, Given G g.1 .Large 128
  lifts : ∀ l ∈ allLifts L, (∃ x ∈ G.nodes.val[l.drawn.val]?, x.op ≠ .Given) ∧
    ∀ u ∈ l.square.toList ++ l.kept.toList, u.val < G.publics.val.length
  added : ∀ l ∈ L.nonces.val, ∀ a < 2, ∀ u ∈ shownOf l a, u.val < G.publics.val.length
  level : ∀ l ∈ L.nonces.val, ∀ l' ∈ L.nonces.val, (node G l.x.val).ready = (node G l'.x.val).ready
  held : ∀ n : Usize, Plan.held G n ⦃ h => h.val = heldAt p o n.val ⦄
/-- The run is not firm, has taken a reply, and holds what is due. -/
structure Took (p : Profile) (o : Order) (L : Layout) (r : Run) : Prop where
  ready : r.stage = .Ready ∧ r.small.m.val = deg p
  loose : r.firm = none
  room : r.store.points.val.length = r.plan.nodes.val.length ∧ r.store.publics.val.length = r.plan.publics.val.length
  nonces : ∀ x ∈ dueNonces L r, ∀ a < 2, ∀ l ∈ ofNonces x.1 a, Holds r (deg p) (places a * tries p o x.2) l
  kits : ∀ x ∈ dueKits L r, ∀ l ∈ ofKits x.1, Holds r (deg p) (kitsIn p o x.2) l
  added : ∀ x ∈ dueNonces L r, ∀ a < 2, (∀ e ∈ shownOf x.1 a, places a * tries p o x.2 ≤ 64 * (packedBits r.store.publics e).length) ∧
    ∀ u ∈ (piecesOf x.1 a).zipIdx, u.2 % p.n.val ≠ r.me.val → places a * tries p o x.2 ≤ 64 * (packedBits r.store.values u.1).length
/-- The run holds the replies and the verdict bits that finish reads after a pass. No field names its stage. -/
structure Passed (p : Profile) (o : Order) (L : Layout) (r : Run) : Prop where
  nonces : ∀ x ∈ L.nonces.val.zipIdx, Sized (256 * tries p o x.2) (2 ^ ringBits p 0) (numbers r.store.publics x.1.shown)
  gammas : ∀ g ∈ L.gammas.val, Sized 128 P (numbers r.store.publics g.2)
  kits : ∀ x ∈ L.kits.val.zipIdx, Sized (kitsIn p o x.2) (2 ^ 22) (numbers r.store.publics x.1.shown) ∧
    ∀ w ∈ x.1.verdicts.val, (packedBits r.store.points w).length = deg p * ((kitsIn p o x.2 + 63) / 64)
/-- Holder j has drawn its sources, and has formed the points of all nonces. -/
def Drawn (p : Profile) (j : ℕ) (B : batch.Batch) : Prop := ∃ σ : Source, σ.deg = deg p ∧ σ.me = j ∧ σ.Drew p B.order B.drawn
def Formed (p : Profile) (B : batch.Batch) : Prop := B.x.val.val.length = B.layout.nonces.val.length ∧
  ∀ x ∈ B.x.val.val.zipIdx, ∀ a < 2, (x.1.val[a]!).val.length = deg p * (places a * tries p B.order x.2)

/-! ## What a batch has made -/
section
variable (p : Profile) (B : batch.Batch) (r : Run)
/-- Points a plus public values e modulo b, scaled to the modulus m. -/
def plusScaled (m b n : ℕ) (a : List U64) (e : List U64) : List ℕ :=
  residues n fun i => (((nats a)[i]! + near m ((nats e)[i]! : ZMod b) : ℕ) : ZMod m)
/-- Attempt y is number y / κ of slot y mod κ. -/
structure MadeAttempt (y : ℕ) (d : draw.OfAttempt) (x : items.Nonce) (z : items.Attempt) : Prop where
  slot : x.slot.val = y % p.slots.val
  points : ∀ a < 2, ∀ v ∈ B.x.val.val[y % p.slots.val]?, nats (x.x.val[a]!).val = planes (places a) fun i =>
    laneG (deg p) (ringBits p a) (places a * tries p B.order (y % p.slots.val)) (v.val[a]!).val (places a * (y / p.slots.val) + i)
  moved : x.mask = d.mask ∧ x.own = d.own ∧ z.packed = d.packed ∧ z.labels = d.labels ∧ x.seed = none
  u : ∀ l ∈ B.layout.nonces.val[y % p.slots.val]?, nats z.u.val =
    plusScaled (m₀ p) (2 ^ ringBits p 0) 256 d.u.val ((numbers r.store.publics l.shown).drop (256 * (y / p.slots.val)))
  gamma : nats z.gamma.val = B.layout.gammas.val[y]?.elim [] fun g => plusScaled (M₀ p) P 128 d.scaled.val (numbers r.store.publics g.2)
structure MadeKit (y : ℕ) (l : Kits) (x : items.Kit) : Prop where
  slot : x.slot.val = y % p.slots.val
  mask : [x.mask.val] = plusScaled (m₀ p) (2 ^ 22) 1 (B.drawn.masks.val.drop y) ((numbers r.store.publics l.shown).drop (y / p.slots.val))
  bits : List.Forall₂ (fun b w => IsE (deg p) b (lane (deg p) ((kitsIn p B.order (y % p.slots.val) + 63) / 64)
    (packedBits r.store.points w) (y / p.slots.val))) x.bits.val l.verdicts.val
structure IsMade (g : Digest) (m : Made) : Prop where
  names : m.order = B.order ∧ m.rid = r.rid ∧ m.digest = g ∧ m.steps = B.drawn.steps ∧ m.own_step = B.drawn.own_step
  counts : m.nonces.val.length = B.order.attempts.val ∧ m.attempts.val.length = B.order.attempts.val ∧
    m.kits.val.length = madeKits p B.order
  attempts : ∀ y, ∀ d ∈ B.drawn.attempts.val[y]?, ∀ x ∈ m.nonces.val[y]?, ∀ z ∈ m.attempts.val[y]?, MadeAttempt p B r y d x z
  kits : ∀ y, ∀ x ∈ m.kits.val[y]?, ∀ l ∈ B.layout.kits.val[y % p.slots.val]?, MadeKit p B r y l x
end

/-! ## Claims -/
variable [X : Ext]
/-- **Start** reads the signers that the body names, lays out the batch, tests the key, the holder and the body, and joins the run on the
bytes held. -/
def Starts : Prop := Words64 → ∀ (sh : Share) k salt (q : seed_engine.name.Request) (held : Slice U8) (o : Order) (without : U64 × U64),
  Tabled sh.group.profile → batch.Batch.start sh k salt (q, held) o without = match asked sh.group.profile (bytes q.body.val) with
  | .error e => .ok (.Err e)
  | .ok (p, body) => Layout.new p k.terms o without.1 >>= fun
    | .Err e => .ok (.Err e)
    | .Ok (L, G) =>
      if q.kid = sh.group.kid ∧ k.me = sh.me ∧ body = orderBytes o then Run.start k salt q held G >>= fun
        | .Err e => .ok (.Err e)
        | .Ok (r, out) => .ok (.Ok (⟨r, L, o, ⟨vec [], vec [], vec [], vec [], vec [], vec []⟩, ⟨vec []⟩, ⟨vec []⟩, without.1⟩, out))
      else .ok (.Err .Order)

/-- **A step** on one set of keys, under a row on which any T holders sign, where the run returns. A refusal of the run is handed on. Else the party draws its sources after Join, does its work, and ends
the batch on an odd square or sends the next message. -/
def Steps : Prop := ∀ aes, Real X aes → ∀ sh k (B : batch.Batch) (reply : Slice U8) a r, let p := sh.group.profile
  ShareOn Loose sh → Seeded k → Serves k.terms p → Admits p B.order → Run.take B.run k reply = .ok (a, r) → (Redraws p → r.me = sh.me) →
  match a with
  | .Err e => batch.Batch.step B sh (k, k) reply = .ok (.Err e, { B with run := r })
  | .Ok _ => Laid p B.order B.layout r.plan → Took p B.order B.layout r → (r.done.val ≠ 0 → Drawn p k.me.val B) →
      B.x.val.val.length < 2 ^ 30 →
      ∃ d, (if r.done.val = 0 then (ofBatch aes k (bytes r.rid.val)).Drew p B.order d else d = B.drawn) ∧
        let W := worked sh B d r
        Drawn p k.me.val W ∧ batch.Batch.step B sh (k, k) reply =
          if Refuses B.layout r then .ok (.Err .Test, W) else (fun x => (x.1, { W with run := x.2 })) <$> Run.send W.run k

/-- **The points of the nonces are formed** in the round in which they are due, unless the batch ends there. -/
def Forms : Prop := ∀ sh (B : batch.Batch) d r, let p := sh.group.profile
  Loose p → Admits p B.order → Laid p B.order B.layout r.plan →
  if dueNonces B.layout r = [] then (worked sh B d r).x = B.x else B.x.val.val = [] → ¬ Refuses B.layout r → Formed p (worked sh B d r)

/-- **Finish,** where the run returns, hands on a refusal of the run, or gives what the batch has made. -/
def Finishes : Prop := Words64 → ∀ sh (B : batch.Batch) (reply : Slice U8) a r, let p := sh.group.profile
  batch.Batch.waits_for_verdict B = .ok (decide (B.run.stage = .Verdict)) ∧
  (Loose p → Admits p B.order → Run.finish B.run reply = .ok (a, r) → match a with
  | .Err e => batch.Batch.finish B sh reply = .ok (.Err e)
  | .Ok g => ∀ j, Shaped p B.order B.layout → Passed p B.order B.layout r → Drawn p j B → Formed p B →
      batch.Batch.finish B sh reply ⦃ x => ∃ m, x = .Ok m ∧ IsMade p B r g m ∧ FitMade p j m ⦄)

/-- **Lifts give bits, and places the values of the model.** A lift of x with the weight 2^k needs its square modulo 2^(n - k) alone, and
gives the low bit of x plus the reply e. In a run in the clear, which holds values in place of points, a place whose lifts hold the
bits of a circuit of the model holds its value. -/
def Values : Prop := ∀ m n, (∀ (k x θ : ℕ) (e : Bool), k < n → θ ≡ x ^ 2 + x [MOD 2 ^ (n - k)] →
    2 ^ k * liftedG (x : GR m n) (θ : Zn n) e = 2 ^ k * ((x + e.toNat) % 2 : ℕ)) ∧
  ∀ r count i w (c : MoulinTables.Run.PlaceCircuit w) b (bits : Fin w → Lift) (sign : Lift),
    (∀ k, 2 ^ k.val * lifted r m n count (bits k) i = 2 ^ k.val * (((c.out k).value () (c.gates.wires () b)).val : ℕ)) →
    lifted r m n count sign i = ((b none).val : ℕ) → signed r m n count (List.ofFn bits ++ [sign]) i = (c.value b : ℤ)

end Refine.Frazil.Batch
