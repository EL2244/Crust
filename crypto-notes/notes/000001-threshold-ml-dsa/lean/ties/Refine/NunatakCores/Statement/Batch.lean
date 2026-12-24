import Rust.NunatakCores.Funs.Batch
import Refine.NunatakCores.Statement.Forms
import Refine.NunatakCores.Statement.Layout
import Refine.NunatakCores.Statement.Sign
import Refine.NunatakCores.Statement.Items
import Refine.SeedEngine.Statement.Run
import Refine.SeedEngine.Statement.Relay
import Refine.SeedEngine.Statement.Roots
/-! # A preparer in a batch

Algorithms 2 and 3 of specs/nunatak-cores.md, as a machine over the engine's state of a target. Between two rounds a preparer reads
vectors of the engine, computes, and gives vectors back. The machine halts where a stream holds too few good strings, or where the
preparer would read what is not there or give out of turn. The claims on the calls hold wherever it does not halt. -/
noncomputable section
namespace Refine.NunatakCores.Prep
open Aeneas Aeneas.Std Aeneas.Std.WP Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Batch Classical
open seed_engine (Abort keys.Keys name.Salt name.Request)
open seed_engine.program (Plan)
open nunatak_cores.profile (Profile)
open nunatak_cores.layout (Layout Slot Fresh Origin Piece)
open Common (Bytes)
open Fips204 (ntt modpm)

/-! ## Reads and gifts -/
/-- Steps 0 to n - 1 in turn. -/
def each {σ : Type} (n : ℕ) (x : σ) (f : σ → ℕ → Halts σ) : Halts σ := (List.range n).foldlM f x
/-- The points of residues and of bits, and the values of bits that the party knows. -/
def points (x : Party) (w count : ℕ) : Halts (List Fq) := do
  need (IsWire x.plan w .Residue count ∧ (x.mem.points w).There); pure (x.mem.points w).qs
def planes (x : Party) (w count : ℕ) : Halts (List K) := do
  need (IsWire x.plan w .Bit count ∧ (x.mem.points w).There); pure (x.mem.points w).ks
def known (x : Party) (w count : ℕ) : Halts (List ℕ) := do
  need (IsWire x.plan w .Bit count ∧ (x.mem.values w).There); pure (digitsOf (x.mem.values w))
/-- Public bits and residues, from the public vectors y of a plan. -/
def shownBits (P : Plan) (y : ℕ → Vec) (u count : ℕ) : Halts (List ℕ) := do
  need (IsShown P u .Bit count ∧ (y u).There); pure (digitsOf (y u))
def shownQ (P : Plan) (y : ℕ → Vec) (u count : ℕ) : Halts (List Fq) := do
  need (IsShown P u .Residue count ∧ (y u).There); pure (y u).qs
/-- Enters or shows bit b of each number. -/
def enter (x : Party) (w b : ℕ) (l : List ℕ) : Halts Party := do
  need (x.MayEnter w .Bit l.length); pure (x.enter w (bitVec b l))
def reveal (x : Party) (u b : ℕ) (l : List ℕ) : Halts Party := do
  need (x.MayShow u l.length); pure (x.show u (bitVec b l))
def give (x : Party) (w : ℕ) (ring : Batch.Ring) (count : ℕ) (v : Vec) : Halts Party := do
  need (x.MayGive w ring count); pure (x.give w v)
def hand (x : Party) (place : ℕ) (ring : Batch.Ring) (count : ℕ) (v : Vec) : Halts Party := do
  need (x.MayHand place ring count); pure (x.hand place v)

/-! ## The state -/
deriving instance Inhabited for Slot, Piece
/-- The order and the layout; the engine's state; the number among the signers; the points of ξ and ξ'; the points of the carried bits
by slot and side, until they are given; g and u_j; m_j, and V'_j or m'_j until the term is formed; the points of m₀, and of P until the
side of the ties is given; D or J. -/
structure State where
  order : items.Order
  layout : Layout
  x : Party
  rank : Option ℕ
  (nonce core : List Fq)
  carried : ℕ × ℕ → List (List K)
  (g own mask low : List ℕ)
  (joint shared : List Fq)
  difference : List ℕ
/-- A step may refuse, and it may halt. -/
abbrev Work := ExceptT Abort Halts
def slot (l : Layout) (s : ℕ) : Slot := l.slots.val[s]!
/-- The new nonces (side 0) or blocks (side 1) of a slot, and the given wires for the carried ones. -/
def fresh (L : Slot) (side : ℕ) : Option Fresh := if side = 0 then L.nonces else L.blocks
def givenIn (L : Slot) (side : ℕ) : List ℕ := nats (lists L.carried.val)[side]!
def sideOf (o : items.Order) (side : ℕ) : List Origin := originsOf (origins o) side
/-- g of all attempts, once the digits of the new nonces are open. -/
def rounded (p : Profile) (o : items.Order) (l : Layout) (P : Plan) (y : ℕ → Vec) (g : List ℕ) : Halts (List ℕ) := do
  let new ← each p.slots.val (List.replicate (tally o 0 false * 1280) 0) fun all s => match (slot l s).nonces with
    | none => pure all
    | some F => do
      let n := tally o 0 false * placesIn p 0 s
      let digits ← (nats F.g.val).mapM (shownBits P y · n)
      pure (fromSlot p 1280 s (weighed 1 digits (List.replicate n 0)) all)
  pure (placed (sideOf o 0) 1280 new g)

section
variable (sh : key.Share) (p : Profile) (A : Mat) (b : State)

/-! ## After Join -/
/-- Step 2 of Algorithm 2: a party enters the bits of each summand that it knows. -/
def deal (F : Fresh) (x : Party) : Halts Party := each F.xi.val.length x fun x i =>
  let words := (x.mem.values (nats F.xi.val)[i]!).qs.map word
  if words = [] then pure x
  else if i < F.inputs.val.length then
    each (22 + F.top.val) x fun x e => enter x (nats (lists F.inputs.val)[i]!)[e]! (if 22 < e then e + 1 else e) words
  else each (F.digits.val + F.top.val) x fun x d => enter x (nats F.set.val)[d]! (23 - F.digits.val + d) words
/-- Deals the new items of a side and gives the carried bits, slot by slot. It gives the points of the new items. -/
def newItems (side : ℕ) : Halts (State × List Fq) :=
  let n := tally b.order side false
  each p.slots.val (b, List.replicate (n * size p side) 0) fun a s => do
    let L := slot b.layout s
    let c ← match fresh L side with
      | none => pure (a.1.x, a.2)
      | some F => do
        let x ← deal F a.1.x
        let ξ ← (nats F.xi.val).mapM (points x · (n * groupsIn p side s))
        pure (x, fromSlot p (size p side) s (lineSums p (runs p (size p side) s) n (groupsIn p side s) ξ) a.2)
    let held := a.1.carried (s, side)
    let x ← each (givenIn L side).length c.1 fun x i => give x (givenIn L side)[i]! .Bit held[i]!.length (.k held[i]!)
    pure ({ a.1 with x, carried := Function.update a.1.carried (s, side) (held.map fun _ => []) }, c.2)
/-- Signer number j enters its u_j of carried nonces (exact form), and reads those of new ones. -/
def dithers (j : ℕ) : Halts State := do
  let old := (b.own.zipIdx.filter fun a => !IsNew (sideOf b.order 0)[a.2 / 1280]!).map (·.1)
  let x ← each p.slots.val b.x fun x s =>
    let given := givenIn (slot b.layout s) 0
    each (if given = [] then 0 else 3) x fun x e => enter x given[3 * j + e]! e (toSlot p 1280 s old)
  need (x.stage = .Ready)
  let new ← each p.slots.val (List.replicate (tally b.order 0 false * 1280) 0) fun all s => match (slot b.layout s).nonces with
    | none => pure all
    | some F => do
      let n := tally b.order 0 false * placesIn p 0 s
      let u ← (List.range 3).mapM fun e => known x.form (nats F.kept.val)[3 * j + e]! n
      pure (fromSlot p 1280 s (weighed 1 u (List.replicate n 0)) all)
  pure { b with x := x.form, own := placed (sideOf b.order 0) 1280 new b.own }
/-- Step 2 of Algorithm 3: signer number j draws and enters v, and adds W₁ v'. It gives its piece. -/
def piece (j side : ℕ) (x : Party) : Halts (Party × List ℕ) := do
  let odd := width p (2 * side) / 2 ^ twos (width p (2 * side))
  let v ← Batch.draws (drawPiece sh x.rid (attempts b.order) side odd)
  each p.slots.val (x, v) fun a s => match (slot b.layout s).masks with
    | none => pure a
    | some M => do
      let y := if side = 0 then M.pieces.val[j]!.1 else M.pieces.val[j]!.2
      let x ← each y.inputs.val.length a.1 fun x i => enter x (nats y.inputs.val)[i]! i (toSlot p (size p side) s (v.map (entered odd)))
      let v' ← (nats y.random.val).mapM (known x · (lanes p b.order side s))
      pure (x, fromSlot p (size p side) s (weighed odd v' (toSlot p (size p side) s a.2)) a.2)
/-- The party hands in one form for each signer whose panel holds it. -/
def tagged (ring : Batch.Ring) (place : layout.Tags → ℕ) (form : ℕ → Vec) : Halts Party := each (T p) b.x fun x v =>
  if (tagPanel p b.layout.roles v).testBit sh.me.val then hand x (place b.layout.tags.val[v]!) ring (attempts b.order) (form v) else pure x
/-- Step 8, over F. -/
def residueTags : Halts State := do
  let x ← tagged sh p b .F (·.residues.1.val) fun v => .f ((List.range (attempts b.order)).map fun k =>
    dot (elsF ((sh.tags.val.drop (256 * signer b.layout.roles v)).take 256))
      ((List.range 256).map (slotF ((polysAt 5 b.nonce k).map ntt) ((polysAt 6 b.core k).map ntt))))
  pure { b with x }
def joined : Halts State := do
  let a ← newItems p b 0
  let a' ← newItems p { a.1 with nonce := placed (sideOf b.order 0) 1280 a.2 b.nonce } 1
  let b := { a'.1 with core := placed (sideOf b.order 1) (block p) a'.2 b.core }
  let b ← b.rank.elim (pure b) (dithers p b)
  let b ← match b.rank, p.form with
    | some j, .Exact => do
      need (b.mask = [] ∧ b.low = [])
      let m ← piece sh p b j 0 b.x
      let m' ← piece sh p b j 1 m.1
      pure { b with x := m'.1, mask := m.2, low := m'.2 }
    | _, _ => pure b
  residueTags sh p b

/-! ## The difference -/
/-- Adds A (ξ / 8 - m₀) - ξ' / 16 to the shared part. -/
def sharePart : State :=
  let v := scaled eighth b.nonce
  { b with shared := plus (minus b.shared (scaled sixteenth b.core)) (times A (if b.joint = [] then v else minus v b.joint)) }
/-- The term of signer number j: u'_j / 16 plus low, L_j times the shared part, and minus A (u_j / 8 + m_j). -/
def terms (j : ℕ) : Halts (List Fq) := do
  need (b.mask.length = b.nonce.length ∧ b.low.length = b.core.length)
  let u' ← each p.slots.val (List.replicate b.core.length 0) fun all s => do
    let n := lanes p b.order 1 s
    let bits ← (List.range 4).mapM fun e => known b.x (nats (slot b.layout s).dithers.val)[4 * j + e]! n
    pure (fromSlot p (block p) s (weighed 1 bits (List.replicate n 0)) all)
  let L := SeedEngine.weight pointQ 0 b.order.signers.val sh.me.val
  pure (plus (plus (plus (scaled sixteenth (asQ u')) (asQ b.low)) (scaled L b.shared))
    (times A (minus (scaled (-eighth) (asQ b.own)) (asQ b.mask))))
def handTerms (v : List Fq) : Halts State := do
  pure { b with x := ← hand b.x b.layout.difference.1.val .Residue v.length (.q v), low := [] }
/-- Step 3: the points of m₀ and m'₀ in slot s, from the shared bits. -/
def jointPart (s : ℕ) (a : List Fq × List Fq) : Work (List Fq × List Fq) :=
  match (slot b.layout s).masks.bind (·.joint) with
  | none => pure a
  | some y => do
    let (n, n') := (lanes p b.order 0 s, lanes p b.order 1 s)
    let all := jointBits p n n'
    let ξ ← points b.x y.1.val (all + 8)
    let squares ← shownQ b.x.plan b.x.mem.publics y.2.val (all + 8)
    let digits ← ExceptT.mk (pure (bits (ξ.map ZMod.val) (squares.map ZMod.val) all))
    let cut := Nat.log 2 (width p 1) * n
    pure (fromSlot p 1280 s (weighedQ (width p 0) n (digits.take cut)) a.1,
      fromSlot p (block p) s (weighedQ (width p 2) n' (digits.drop cut)) a.2)
/-- Step 4, up to the term. -/
def exactTerms : Work State := do
  need (1 < width p 1 ∨ b.joint = [])
  let start := (if 1 < width p 1 then List.replicate b.nonce.length 0 else [], List.replicate b.core.length 0)
  let a ← (List.range p.slots.val).foldlM (fun a s => jointPart p b s a) start
  let b := sharePart A { b with joint := a.1, shared := a.2 }
  match b.rank with
  | none => pure b
  | some j => do handTerms b (← terms sh p A b j)
/-- Step 5. The first signer adds A (g / 8 - G) and the lean of the rounding. -/
def coarseTerms : Halts State := match b.rank with
  | none => pure b
  | some j => do
    need (b.joint = [])
    let b := sharePart A { b with shared := List.replicate b.core.length 0 }
    let v ← terms sh p A b j
    handTerms { b with shared := [] } (if j = 0 then (plus v (rounding A b.g fun _ => -G)).map (· + (lean p : ℤ)) else v)
def round : Halts State := do pure { b with g := ← rounded p b.order b.layout b.x.plan b.x.mem.publics b.g }
def reply : Halts (List Fq) := shownQ b.x.plan b.x.mem.publics b.layout.difference.2.val (attempts b.order * 1536)
/-- The sides R - P of the ties. -/
def sides : Halts State := do
  need (b.shared.length = b.core.length)
  let side := minus (← reply b) b.shared
  let x ← each p.slots.val b.x fun x s => match (slot b.layout s).ties with
    | none => pure x
    | some t => give x t.side.val .Residue (lanes p b.order 1 s) (.q (toSlot p (block p) s side))
  pure { b with x, shared := [] }
/-- The factors -Aᵀ λ_t / 8 of the numbers V_j, for the nine sums. -/
def factors : Halts State := do
  let all ← (List.range 9).mapM fun t => do
    let w ← each p.slots.val (List.replicate b.core.length 0) fun all s => match (slot b.layout s).ties with
      | none => pure all
      | some y => do
        let l := b.x.link.elim [] (·.weights.getD y.tie.val [])
        need (l.length = 9 ∧ l[t]!.length = lanes p b.order 1 s ∧ ∀ a ∈ l[t]!, a < q)
        pure (fromSlot p (block p) s l[t]! all)
    pure ((transposed A (asQ w)).map ZMod.val)
  let x ← each p.slots.val b.x fun x s => match (slot b.layout s).ties.map (·.factors) with
    | some (seed_engine.program.Factors.Given i) => do
      need (x.MayWeigh i.val (all.map (toSlot p 1280 s))); pure (x.giveFactors i.val (all.map (toSlot p 1280 s)))
    | _ => pure x
  pure { b with x }
/-- D or J, and the low bits of J'. -/
def cells : Halts State := do
  let r ← reply b
  let difference := differences p A r b.g
  let index := if p.form = .Exact then difference.map (nearest · p.middle.val) else r.map ZMod.val
  let x ← each p.slots.val b.x fun x s => each p.middle.val x fun x i =>
    reveal x (nats (slot b.layout s).j.val)[i]! i (toSlot p (block p) s index)
  pure { b with x, difference }
/-- Step 8, over K. The part of a slot takes the factor of this slot. -/
def bitTags : Halts State := do
  let W ← (List.range p.slots.val).mapM fun s => (nats (slot b.layout s).w.val).mapM (planes b.x · (lanes p b.order 1 s))
  let x ← tagged sh p b .K (·.bits.1.val) fun v => .k ((List.range (attempts b.order)).map fun k => ∑ s ∈ Finset.range p.slots.val,
    let n := p.stages.val * placesIn p 1 s
    let digits := W[s]!.flatMap fun d => (d.drop (k * n)).take n
    let panel := tagPanel p b.layout.roles v
    dot ((elsK sh.bit_tags.val).drop (words p p.slots.val * signer b.layout.roles v + words p s)) (bar (List.range (4 * n)) (digits[·]!)) *
      (weightE b.x.plan.terms panel b.x.me s * Ring.inverse (weightE b.x.plan.terms panel b.x.me 0)))
  pure { b with x }

/-- The terms of the difference, in the round before its place. -/
def beforeSum : Work State :=
  if b.x.done + 1 ≠ sumsAt b.x.plan b.layout then pure b
  else if p.form = .Coarse then do coarseTerms sh p A (← round p b) else exactTerms sh p A b
/-- The sides and the factors of the ties, and the digits of J'. -/
def afterSum : Halts State := do
  let (P, l, done) := (b.x.plan, b.layout, b.x.done)
  let b ← (if p.form = .Exact ∧ done = sumsAt P l then sides p b else pure b)
  let b ← (if p.form = .Exact ∧ AtLink P 1 done then factors p A b else pure b)
  if done = knownAt P l then do cells p A (← round p b) else pure b
/-- The tags over K, in the round before their places. -/
def lastly : Halts State := if b.x.done + 1 ≠ tagsAt b.x.plan b.layout then pure b else do
  need (b.x.stage = .Ready)
  bitTags sh p { b with x := b.x.form }
/-- What the next round needs. -/
def work : Work State := do
  let b ← (if b.x.done = 0 then joined sh p b else pure b : Halts State)
  let b ← beforeSum sh p A b
  lastly sh p (← afterSum p A b)
/-- A turn of the engine, whose refusal ends the batch. -/
def turn {α : Type} (t : Halts (Move α)) : Work (α × Party) := ExceptT.mk (t.map fun a => a.1.map (·, a.2))
/-- Takes a reply, and gives the next message. -/
def step (aes : Cipher) (k : keys.Keys) (reply : Bytes) : Work (Bytes × State) := do
  let a ← turn (b.x.take aes k reply)
  let b ← work sh p A { b with x := a.2 }
  let c ← turn (b.x.send aes k)
  pure (c.1, { b with x := c.2 })

/-! ## Pass -/
/-- An item: rid, the sets, the part, the points of the residue and of the kept bits by place, g and the own u_j. -/
structure Item where
  rid : Bytes
  (signers preparers part : ℕ)
  points : List Fq
  bits : List (List K)
  (g own : List ℕ)
/-- An attempt at a signer. -/
structure Attempt where
  void : Prop
  difference : List ℕ
  w : List (List K)
  zeta : List F
  bitZeta : List K
  shown : F × K
  mask : List ℤ
  joint : List Fq
/-- The points of count items of a side by place, from those of a wire in each slot, from item number x on. -/
def byPlaces (side count x : ℕ) (total : ℕ → ℕ) (wire : ℕ → ℕ) : Halts (List K) :=
  each p.slots.val (List.replicate (count * size p side) 0) fun all s => do
    pure (fromSlot p (size p side) s ((← planes b.x (wire s) (total s)).drop (x * placesIn p side s)) all)
/-- New item number x of its side, which is part i of attempt k. -/
def item (k i x : ℕ) : Halts Item := do
  let side := min i 1
  let bits ← (List.range (if 0 < i then keeps p else if p.form = .Exact then 3 * T p else 0)).mapM fun e =>
    byPlaces p b side 1 x (tally b.order side false * placesIn p side ·) fun s => ((fresh (slot b.layout s) side).elim [] (nats ·.kept.val))[e]!
  let (S, all) := (b.order.signers.val, b.layout.roles.preparers.val)
  pure (if 0 < i then ⟨b.x.rid, S, all, i, chunk b.core (block p) (p.stages.val * k + (i - 1)), bits, [], []⟩
    else ⟨b.x.rid, S, all, 0, chunk b.nonce 1280 k, bits, chunk b.g 1280 k, if b.rank.isSome then chunk b.own 1280 k else []⟩)
/-- The bits for void attempts, or none in the exact form. -/
def voids (p : Profile) (o : items.Order) (l : Layout) (P : Plan) (y : ℕ → Vec) : Halts (List ℕ) :=
  l.voids.elim (pure []) fun u => shownBits P y u.val (attempts o * T p)
/-- Attempt k at signer number j. -/
def attempt (j k : ℕ) : Halts Attempt := do
  let (n, tags, m) := (attempts b.order, b.layout.tags.val, b.x.mem)
  let w ← (List.range 4).mapM fun e =>
    byPlaces p b 1 p.stages.val (k * p.stages.val) (lanes p b.order 1) fun s => (nats (slot b.layout s).w.val)[e]!
  let (f, y) := (m.handed tags[j]!.residues.1.val, m.handed tags[j]!.bits.1.val)
  need ((∀ t ∈ tags, (m.points t.residues.2.val).There ∧ (m.points t.bits.2.val).There) ∧ f.There ∧ y.There ∧
    tagsAt b.x.plan b.layout ≤ b.x.done ∧ b.mask.length = n * 1280 ∧ b.difference.length = n * 1536 ∧
    b.joint.length = if 1 < width p 1 then n * 1280 else 0)
  let listed ← voids p b.order b.layout b.x.plan m.publics
  pure ⟨Void listed (T p) n k, chunk b.difference 1536 k, w, tags.map fun t => (m.points t.residues.2.val).fs[k]!,
    tags.map fun t => (m.points t.bits.2.val).ks[k]!, (f.fs[k]!, y.ks[k]!), (chunk b.mask 1280 k).map fun a : ℕ => modpm a q,
    chunk b.joint 1280 k⟩
/-- The indexes of the new items, with their numbers among the new items of their side. -/
def news (o : items.Order) : List (ℕ × ℕ) := (origins o).flatten.zipIdx.filterMap fun a => match a.1 with
  | .New x => some (a.2, x.val)
  | .Carried _ _ => none
/-- Takes the reply to Verdict: the last digest, the new items with their indexes and, at a signer, the attempts. -/
def finish (reply : Bytes) : Work (Bytes × List (ℕ × Item) × List Attempt) := do
  let a ← turn (pure (b.x.finish reply))
  let b := { b with x := a.2 }
  let parts := 1 + p.stages.val
  let made ← ((news b.order).mapM fun i => (i.1, ·) <$> item p b (i.1 / parts) (i.1 % parts) i.2 : Halts _)
  let ready ← (b.rank.elim (pure []) fun j => (List.range (attempts b.order)).mapM (attempt p b j) : Halts _)
  pure (a.1, made, ready)
end

/-! ## Join -/
/-- The points in n lanes of the m planes of each vector. -/
def planesOf (m n : ℕ) (l : List (alloc.vec.Vec U64)) : List (List K) := l.map fun v => lanesOf m m n v.val
/-- An item has the form of part i, with this many vectors of bits. -/
def Shaped (p : Profile) (signs : Bool) (i vectors : ℕ) (x : items.Item) : Prop :=
  let n := size p (min i 1)
  x.part.val = i ∧ x.points.val.length = n ∧ x.bits.val.length = vectors ∧ (∀ v ∈ x.bits.val, v.val.length = deg p * n / 64) ∧
    (i = 0 → x.g.val.length = 1280 ∧ x.own.val.length = if signs then 1280 else 0)
/-- The item that serves part i of attempt k, from the list of the carried items. -/
def served (o : items.Order) (held : List items.Item) (k i : ℕ) : Option items.Item := match ((origins o)[k]!)[i]! with
  | .New _ => none
  | .Carried _ all => held[all.val]?
/-- The state at Join, from the carried items in the order of the request. Places of new items hold zeros. -/
def atJoin (p : Profile) (o : items.Order) (l : Layout) (held : List items.Item) (x : Party) (masks : List ℕ × List ℕ) : State :=
  let nonces {α : Type} (zero : α) (f : items.Item → List α) := (List.range (attempts o)).flatMap fun k =>
    ((served o held k 0).elim [] f ++ List.replicate 1280 zero).take 1280
  { order := o, layout := l, x, rank := rankOf o.signers.val x.me
    nonce := nonces 0 (·.points.val.map res)
    core := (List.range (attempts o)).flatMap fun k => (List.range p.stages.val).flatMap fun i =>
      (served o held k (1 + i)).elim (List.replicate (block p) 0) (·.points.val.map res)
    carried := fun a => (List.range (givenIn (slot l a.1) a.2).length).map fun e =>
      (held.filter fun y => min y.part.val 1 = a.2).flatMap fun y =>
        toSlot p (size p a.2) a.1 (planesOf (deg p) (size p a.2) y.bits.val)[e]!
    g := nonces 0 (nats ·.g.val), own := nonces 0 (nats ·.own.val), mask := masks.1, low := masks.2
    joint := [], shared := [], difference := [] }
/-- The rid of each listed batch: that of the last carried item that names it. -/
def rids (o : items.Order) (held : List items.Item) : List Bytes := (batchesOf o).map fun d =>
  (((carried o).zip held).reverse.find? (·.1.1 = d)).elim (List.replicate 64 0) (bytes ·.2.rid.val)
/-- The names of the listed batches, then g of each carried nonce in three bits a place. -/
def heldBytes (names : List Bytes) (g : List (List ℕ)) : Bytes := names.flatten ++ g.flatMap (pack 3)
/-- Builds on the layout and the plan r, names the batch and gives the message of Join. -/
def start (sh : key.Share) (k : keys.Keys) (salt : name.Salt) (request : name.Request) (o : items.Order) (held : List items.Item)
    (fresh : Bytes) : core.result.Result (Layout × Plan) Abort → Except Abort (State × Bytes)
  | .Err e => .error e
  | .Ok (l, P) =>
    let (p, signs) := (sh.group.profile, o.signers.val.testBit sh.me.val)
    if ∃ a < attempts o, ∃ i ≤ p.stages.val, ¬ IsNew ((origins o)[a]!)[i]! ∧
      ¬ ∃ y ∈ served o held a i, Shaped p signs i (givenIn (slot l 0) (min i 1)).length y then .error .Used
    else if tally o 0 true + tally o 1 true ≠ held.length ∨ request.kid ≠ sh.group.kid ∨ k.me ≠ sh.me then .error .Order
    else do
      let a ← Batch.start k salt request (heldBytes (rids o held) ((held.filter (·.part.val = 0)).map (nats ·.g.val))) P
      let masks ← orElse .Test (if signs ∧ p.form = .Coarse then coarseMasks sh a.1.rid fresh (attempts o) else some ([], []))
      pure (atJoin p o l held a.1 masks, a.2)

/-! ## The coordinator -/
/-- Its order, layout and plan, the engine's state, rid, g of the carried nonces at their attempts, and whether it has refused. -/
structure Watching where
  order : items.Order
  layout : Layout
  plan : Plan
  x : Coordinator
  rid : Bytes
  g : List ℕ
  refused : Bool
def watch (request : name.Request) (o : items.Order) (names : List Bytes) (g : List (List ℕ)) :
    core.result.Result (Layout × Plan) Abort → Except Abort Watching
  | .Err e => .error e
  | .Ok (l, P) =>
    if tally o 0 true ≤ g.length ∧ ∀ y ∈ g.take (tally o 0 true), y.length = 1280 then
      let id := rid request (heldBytes names g)
      .ok ⟨o, l, P, ⟨id, some 0, fun _ => .none⟩, id, (sideOf o 0).flatMap fun
        | .New _ => List.replicate 1280 0
        | .Carried x _ => g[x.val]!, false⟩
    else .error .Used
def Watching.round (w : Watching) (m : List Bytes) : Except Abort (List Bytes) × Watching :=
  let a := coordinate w.plan w.x m
  (a.1, { w with x := a.2, refused := w.refused || !a.1.isOk })
/-- After the replies to Verdict: the last digest, g of each new nonce with its index, and for each attempt whether it is void, with D
or J. -/
def Watching.seen (p : Profile) (A : Mat) (w : Watching) : Halts (Option (Bytes × List (ℕ × List ℕ) × List (Prop × List ℕ))) :=
  if w.refused ∨ w.x.next ≠ some (rounds w.plan + 2) then pure none else do
    let n := attempts w.order
    let g ← rounded p w.order w.layout w.plan w.x.publics w.g
    let all := differences p A (← shownQ w.plan w.x.publics w.layout.difference.2.val (n * 1536)) g
    let listed ← voids p w.order w.layout w.plan w.x.publics
    pure (some (w.x.g, ((List.range n).filter fun k => IsNew (sideOf w.order 0)[k]!).map fun k => (k * (1 + p.stages.val), chunk g 1280 k),
      (List.range n).map fun k => (Void listed (T p) n k, chunk all 1536 k)))

/-! ## Readings -/
/-- The state of the code holds y. -/
structure Prepares (sh : key.Share) (b : batch.Batch) (y : State) : Prop where
  run : Runs b.run y.x ∧ RunOk y.x.plan ∧ y.x.me = sh.me.val
  layout : b.layout = y.layout ∧ Lays sh.group.profile y.order y.layout.roles.preparers y.layout y.x.plan
  rank : b.rank.map (·.val) = y.rank ∧ y.rank = rankOf y.order.signers.val sh.me.val
  nonce : HoldsQ b.nonce.val.val y.nonce ∧ y.nonce.length = attempts y.order * 1280
  core : HoldsQ b.core.val.val y.core ∧ y.core.length = attempts y.order * 1536
  carried : b.carried.val.length = sh.group.profile.slots.val ∧ ∀ s (h : s < b.carried.val.length) side, ∀ z ∈ b.carried.val[s].val[side]?,
    HoldPlanes (deg sh.group.profile) z.val.val (y.carried (s, side)) ∧ (y.carried (s, side)).length = (givenIn (slot y.layout s) side).length
  g : nats b.g.val = y.g ∧ y.g.length = attempts y.order * 1280 ∧ ∀ a ∈ y.g, a < 8
  own : nats b.own.val.val = y.own ∧ y.own.length = attempts y.order * 1280
  masks : HoldsN b.mask.val.val y.mask ∧ HoldsN b.low.val.val y.low ∧ (sh.group.profile.form = .Exact → ∀ a ∈ y.mask, a < 2 ^ 16)
  joint : HoldsQ b.joint.val.val y.joint ∧ HoldsQ b.shared.val.val y.shared ∧ (y.joint = [] ∨ y.joint.length = y.nonce.length)
  difference : nats b.difference.val = y.difference
def IsItem (m : ℕ) (x : items.Item) (y : Item) : Prop :=
  bytes x.rid.val = y.rid ∧ x.signers.val = y.signers ∧ x.preparers.val = y.preparers ∧ x.part.val = y.part ∧
    HoldsQ x.points.val y.points ∧ HoldPlanes m x.bits.val y.bits ∧ nats x.g.val = y.g ∧ nats x.own.val = y.own
def IsAttempt (m : ℕ) (x : items.Attempt) (y : Attempt) : Prop :=
  (x.void = true ↔ y.void) ∧ nats x.difference.val = y.difference ∧ HoldPlanes m x.w.val y.w ∧
    (RedF x.zeta.val ∧ elsF x.zeta.val = y.zeta) ∧ elsK x.bit_zeta.val = y.bitZeta ∧ IsPair x.shown y.shown ∧
    x.mask.val.map (·.val) = y.mask ∧ HoldsQ x.joint.val y.joint
def IsMade (m : ℕ) (x : items.Made) (y : Bytes × List (ℕ × Item) × List Attempt) : Prop :=
  bytes x.digest.val = y.1 ∧ List.Forall₂ (fun a c => a.1.val = c.1 ∧ IsItem m a.2 c.2) x.items.val y.2.1 ∧
    List.Forall₂ (IsAttempt m) x.attempts.val y.2.2
structure Watches (p : Profile) (w : batch.Watch) (y : Watching) : Prop where
  relay : Coordinates y.plan w.relay y.x ∧ RunOk y.plan
  layout : w.layout = y.layout ∧ Lays p y.order y.layout.roles.preparers y.layout y.plan
  rest : bytes w.rid.val = y.rid ∧ w.refused = y.refused ∧ nats w.g.val = y.g ∧ y.g.length = attempts y.order * 1280
def IsSeen (x : items.Seen) (y : Bytes × List (ℕ × List ℕ) × List (Prop × List ℕ)) : Prop :=
  bytes x.digest.val = y.1 ∧ x.g.val.map (fun a => (a.1.val, nats a.2.val)) = y.2.1 ∧
    List.Forall₂ (fun a c => (a.1 = true ↔ c.1) ∧ nats a.2.val = c.2) x.attempts.val y.2.2

/-! ## Claims -/
variable [X : nunatak_cores.Ext]
/-- **Join.** start returns on all requests and orders of at most 64 attempts, if each place names a held item whose points lie under q
and whose g lies under 8. -/
def Starts : Prop := Words64 → ∀ sh k salt request o (held : Slice pool.Held) (places : Slice Usize) (fresh : Array U8 48#usize),
  let carried := places.val.filterMap fun i => held.val[i.val]?.map (·.item)
  Either k → request.body.val.length < 2 ^ 32 → attempts o ≤ 64 → (∀ i ∈ places.val, i.val < held.val.length) →
  (∀ y ∈ carried, Red y.points.val ∧ ∀ a ∈ y.g.val, a.val < 8) →
  batch.Batch.start sh k salt request o held places fresh ⦃ r =>
    ∃ l, layout.Layout.new sh.group.profile k.terms request.preparers o = .ok l ∧
      Matches (fun a c => Prepares sh a.1 c.1 ∧ Same a.2 c.2) r (start sh k salt request o carried (bytes fresh.val) l) ⦄

/-- **Steps and Pass.** They read all bytes as the machine does. After a refusal the caller drops the batch, so its state stays open. -/
def Steps : Prop := Words64 → ∀ aes, Aes X.toExt aes → Aligns X.toExt → ∀ sh b y (reply : Slice U8), FitShare sh → Prepares sh b y →
  let (p, A) := (sh.group.profile, matrix sh.group)
  batch.Batch.waits_for_verdict b ⦃ r => (r = true ↔ y.x.stage = .Verdict) ⦄ ∧
  (∀ k e, Either k → step sh p A y aes k (bytes reply.val) = .ok e →
    batch.Batch.step b sh k reply ⦃ r b' => Matches (fun a c => Same a c.1 ∧ Prepares sh b' c.2) r e ⦄) ∧
  ∀ e, finish p y (bytes reply.val) = .ok e → batch.Batch.finish b sh reply ⦃ r => Matches (IsMade (deg p)) r e ⦄

/-- **The coordinator's part.** -/
def OnWatch : Prop := Words64 → ∀ group : key.Group, FitGroup group →
  (∀ terms request o (names : Slice (Array U8 64#usize)) (g : Slice (alloc.vec.Vec U8)), attempts o ≤ 64 →
    request.body.val.length < 2 ^ 32 → request.salts.val.length < 2 ^ 32 → names.val.length < 2 ^ 16 → g.val.length < 2 ^ 16 →
    (∀ v ∈ g.val, v.val.length < 2 ^ 16 ∧ ∀ a ∈ v.val, a.val < 8) →
    batch.Watch.new group terms request o names g ⦃ r => ∃ l, layout.Layout.new group.profile terms request.preparers o = .ok l ∧
      Matches (Watches group.profile) r (watch request o (names.val.map (bytes ·.val)) (g.val.map (nats ·.val)) l) ⦄) ∧
  ∀ w y, Watches group.profile w y → batch.Watch.impl.rid w ⦃ r => bytes r.val = y.rid ⦄ ∧
    (∀ m : Slice (alloc.vec.Vec U8), batch.Watch.round w m ⦃ r w' =>
      Matches (fun a c => owned a.val = c) r (y.round (owned m.val)).1 ∧ Watches group.profile w' (y.round (owned m.val)).2 ⦄) ∧
    ∀ e, y.seen group.profile (matrix group) = .ok e → batch.Watch.seen w group ⦃ r => Option.Rel IsSeen r e ⦄

end Refine.NunatakCores.Prep
