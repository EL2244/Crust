import Refine.Serac.Statement.Programs
import Refine.Serac.Statement.Noise
import Refine.NunatakCores.Statement.Forms
import Refine.NunatakCores.Statement.Parts
import Rust.Serac.Funs.Attempts
/-! # A batch of attempts

Algorithm 6 of specs/serac.md. Blocks, chains and the top are those of Refine.NunatakCores on the field c = cores of the profile. -/
noncomputable section
namespace Refine.Serac.Attempts
open Aeneas Aeneas.Std Aeneas.Std.WP Rust serac Refine.SeedEngine Classical
open seed_engine (Abort keys.Terms keys.Keys name.Salt name.Request run.Run relay.Relay store.Data)
open seed_engine.program (Plan Program Wire Public Place)
open Refine.SeedEngine.Batch (Ring listed lanesOf)
open Refine.SeedEngine.Batch.Build (word vec)
open Refine.NunatakCores (Build Build.turn Build.fresh Build.top Build.times Build.given Build.source Build.call Build.act Build.after
  Gate.ready Prep.word gates item lists own signer keeps bare runs placesIn groupsIn block chain lines deg word32 setOf' panelIn Serves slotF)
open Refine.NunatakCores.Prep (Mat times plus minus scaled asQ sixteenth toSlot fromSlot placed weighed lineSums Void HoldsQ HoldsN HoldPlanes chunk
  rankOf polysAt)
open nunatak_cores.layout (Origin Fresh Slot)
open nunatak_cores.profile (Roles)
open serac.attempts (Layout)
open Common (Bytes)
open Fips204 (ntt)
open Turn

/-! ## The program -/
/-- For the stages of all attempts in order, whether the blocks are carried, and where they come from. -/
def carries (names : List (List (Option order.Name))) : List Bool := names.flatMap fun a => a.tail.map (·.isSome)
def origins (l : List Bool) : List Origin := l.mapIdx fun i b =>
  let x := word ((l.take i).count b)
  if b then .Carried x x else .New x
/-- For each attempt the origin of its nonce, and those of its blocks. -/
abbrev parts (p : profile.Profile) (count : ℕ) (l : List Bool) : List (List Origin) :=
  (List.range count).map fun k => .Carried (word k) (word k) :: chunk (origins l) (stages p) k
section
variable (c : nunatak_cores.profile.Profile) (r : Roles) (l : List Bool)
/-- The lanes of all blocks in slot s. -/
def lanes (s : ℕ) : ℕ := l.length * placesIn c 1 s
/-- Step 1 in slot s. -/
def lower (s : ℕ) : Build Slot := do
  Build.turn s
  let blocks ← (if 0 < l.count false then some <$> Build.fresh c r (l.count false) 1 s else pure none)
  let old ← Build.times (if 0 < l.count true then keeps c else 0) (Build.given .Bit (l.count true * placesIn c 1 s) 0 0)
  let dithers ← (List.range (4 * (c.f.val + 1))).mapM fun i => Build.source (own (signer r (i / 4))) .Bit (lanes c l s)
  pure { bare c s with blocks, carried := .make 2#usize [vec [], vec old], dithers := vec dithers }
/-- Step 4 in slot s, after J' stands. It gives the round after W stands. -/
def upper (all : List (List Origin)) (known s : ℕ) (x : Slot) : Build (Slot × ℕ) := do
  Build.turn s
  let x ← Build.top c all known x
  let ready ← (List.range 4).mapM fun e => do
    let y ← item x.w.val e
    Build.act (Program.output · y)
    Build.after (← Gate.ready gates y)
  pure (x, ready.foldr max 0)
end
/-- **Algorithm 6.** The cut place lies in round 2, or in round 1 if no block is new. The tags come from the wide panel. -/
def calls (p : profile.Profile) (r : Roles) (count : ℕ) (l : List Bool) : Build Layout := do
  let c := p.cores
  let low ← (List.range (slots p)).mapM (lower c r l)
  let round := if 0 < l.count false then 2 else 1
  let cut := ⟨1536#usize, c.cell_bits, word (Serac.kept p), word32 (2 ^ (c.cell_bits.val - 5) + T p / 2)⟩
  let difference ← Build.call (Program.cut · r.signers (word (count * 1536)) cut (word round))
  let high ← low.zipIdx.mapM fun x => upper c (parts p count l) round x.2 x.1
  Build.turn 0
  let all := (← get).wide
  let tags ← (if p.kind = .First then listed r.signers.val else []).mapM fun v => do
    let loose (ring : Ring) := Build.call (Program.loose · ring (word count) (word v) all (word ((high.map (·.2)).foldr max (round + 1))))
    pure (⟨← loose .F, ← loose .K⟩ : nunatak_cores.layout.Tags)
  pure ⟨r.signers, vec ((parts p count l).map vec), word (l.count false), vec (high.map (·.1)), difference, vec tags⟩
/-- The layout and the plan, or the refusal. In the plain form the narrow panel holds the first f + 1 of the helpers and then the signers
of the order from number f on. -/
def program (p : profile.Profile) (t : keys.Terms) (S A : U32) (τ : ℕ) (names : List (List (Option order.Name))) :
    Result (Answer (Layout × Plan)) :=
  if Chosen p S.val ∧ A.val = everyone p ∧ τ < T p ∧ Serves t p.cores ∧ names ≠ [] then do
    let all := Serac.order p S.val τ
    let start ← blank p t A (word32 (setOf' (panelIn all (T p) (f p + 1) (f p)))) S
    let (L, c) ← calls p ⟨S, A, vec (all.map word)⟩ names.length (carries names) ⟨start, A⟩
    let a ← Program.finish c.program
    match a with
    | .Ok P => .ok (.Ok (L, P))
    | .Err e => .ok (.Err e)
  else .ok (.Err .Order)

/-! ## The state -/
/-- The carried flags; the points of ξ'; the points of the carried bits by slot, until they are given; y_j; and y'_j until the term is formed. -/
structure State where
  carried : List Bool
  core : List Fq
  bits : List (List (List K))
  (y low : List ℕ)
def State.count (p : profile.Profile) (b : State) : ℕ := b.carried.length / stages p
deriving instance Inhabited for Slot
/-- A block: the signers, the stage, and the points of ξ' and of the kept bits by place. -/
structure Block where
  (signers stage : ℕ)
  points : List Fq
  bits : List (List K)
def IsBlock (m : ℕ) (x : attempts.Block) (y : Block) : Prop :=
  x.signers.val = y.signers ∧ x.stage.val = y.stage ∧ HoldsQ x.points.val y.points ∧ HoldPlanes m x.bits.val y.bits
/-- A block has the points of one stage and all kept vectors. -/
def Whole (p : profile.Profile) (y : Block) : Prop :=
  y.points.length = block p.cores ∧ y.bits.length = keeps p.cores ∧ ∀ v ∈ y.bits, v.length = block p.cores

/-- The seed of the noise for attempt a. The sealed form reads no fresh bytes. -/
def noiseSeed (sh : key.Share) (fresh rid : Bytes) (a : ℕ) : Bytes := match sealedKid sh.group with
  | none => digest "serac/noise" (fresh ++ bytes sh.own.val ++ le 1 sh.me.val ++ rid ++ le 1 a)
  | some kid => Mldsa.read (prf (bytes sh.own.val) "serac/seed" (kid ++ rid ++ le 1 sh.me.val ++ le 1 a)) 0 64
section
variable [X : serac.Ext] (sh : key.Share) (L : Layout)
/-- The state at Join, from the carried blocks and, at a signer, the shares of the nonces, in the order of the request. -/
def atJoin (d : MoulinCores.Chains) (fresh rid : Bytes) (l : List Bool) (blocks : List Block) (shares : List (List ℕ)) : State :=
  let c := sh.group.profile.cores
  let seeds := shares.mapIdx fun a _ => noiseSeed sh fresh rid a
  { carried := l
    core := (origins l).flatMap fun
      | .New _ => List.replicate (block c) 0
      | .Carried x _ => (blocks.map (·.points))[x.val]!
    bits := (List.range c.slots.val).map fun s => (List.range (if blocks = [] then 0 else keeps c)).map fun e =>
      blocks.flatMap fun y => toSlot c (block c) s y.bits[e]!
    y := (List.zipWith (noiseY d) seeds shares).flatten, low := seeds.flatMap (noiseLow d) }
end

/-! ## The turns -/
section
variable (sh : key.Share) (L : Layout) (b : State)
/-- A party enters the bits of each summand that it knows. -/
def deal (F : Fresh) : Turn Unit := F.xi.val.zipIdx.forM fun x => do
  let known ← value x.1
  if ∃ v, known.1 = .Residues v then
    let words := (← residues known).map Prep.word
    need (words ≠ [])
    if x.2 < F.inputs.val.length then
      (lists F.inputs.val)[x.2]!.zipIdx.forM fun w => enter w.1 (words.map (·.testBit (if 22 < w.2 then w.2 + 1 else w.2)))
    else F.set.val.zipIdx.forM fun w => enter w.1 (words.map (·.testBit (23 - F.digits.val + w.2)))
/-- Deals the new blocks and gives the carried bits, slot by slot. It gives the points of ξ' for all blocks. -/
def newBlocks : Turn (List Fq) := do
  let c := sh.group.profile.cores
  let n := b.carried.count false
  let new ← L.slots.val.zipIdx.foldlM (init := List.replicate (n * block c) 0) fun all x => do
    let all ← (match x.1.blocks with
      | none => pure all
      | some F => do
        deal F
        let ξ ← F.xi.val.mapM fun w => do residues (← point w)
        need (∀ v ∈ ξ, v.length = n * groupsIn c 1 x.2)
        pure (fromSlot c (block c) x.2 (lineSums c (runs c (block c) x.2) n (groupsIn c 1 x.2) ξ) all))
    ((lists x.1.carried.val)[1]!.zip b.bits[x.2]!).forM fun y => giveBits (deg c) y.1 y.2
    pure all
  pure (placed (origins b.carried) (block c) new b.core)
/-- Step 3 at signer number j: A y_j + y'_j + (u'_j - L_j ξ') / 16, and the lean of the rounding at the first signer. -/
def terms (j : ℕ) : Turn (List Fq) := do
  let p := sh.group.profile
  let c := p.cores
  need (b.y.length = b.count p * 1280 ∧ b.low.length = b.core.length)
  let u ← (if j ≤ f p then L.slots.val else []).zipIdx.foldlM (init := List.replicate b.core.length 0) fun all x => do
    let digits ← (List.range 4).mapM fun e => do (·.map Bool.toNat) <$> clear (← value x.1.dithers.val[4 * j + e]!)
    need (∀ v ∈ digits, v.length = lanes c b.carried x.2)
    need ((← value x.1.dithers.val[0]!).2 = lanes c b.carried x.2)
    pure (fromSlot c (block c) x.2 (weighed 1 digits (List.replicate (lanes c b.carried x.2) 0)) all)
  let lean : ℤ := if j = 0 then ((T p % 2 : ℕ) - if Serac.kept p < c.cell_bits.val then 1 else 0) * ((q - 1) / 2 ^ (c.cell_bits.val + 1) : ℕ) else 0
  let weight := SeedEngine.weight pointQ 0 L.signers.val sh.me.val
  pure ((plus (plus (times (Serac.matrix sh.group) (asQ b.y)) (asQ b.low))
    (scaled sixteenth (minus (asQ u) (scaled weight b.core)))).map (· + lean))
/-- One form for each signer v, with its number i. -/
def tagged (ring : Ring) (count : ℕ) (place : nunatak_cores.layout.Tags → Place) (form : ℕ → store.Data) : Turn Unit :=
  (L.tags.val.zip (listed L.signers.val)).forM fun x => hand (place x.1) ring count (form x.2)
def joined : Turn State := do
  let n := b.count sh.group.profile
  let b := { b with core := ← newBlocks sh L b, bits := b.bits.map (·.map fun _ => []) }
  let b ← (match rankOf L.signers.val sh.me.val with
    | none => pure b
    | some j => do
      let v ← terms sh L b j
      hand L.difference.1 .Residue v.length (dataQ v)
      pure { b with low := [] })
  tagged L .F n (·.residues.1) fun v => dataF ((List.range n).map fun k => dot (elsF (chunk sh.tags.1.val 256 v))
    ((List.range 256).map (slotF (polysAt 5 [] 0) ((polysAt 6 b.core k).map ntt))))
  pure b
def reply (count : ℕ) : Turn (List ℕ) := do
  let J ← residues (← told L.difference.2.1)
  need (J.length = count * 1536 ∧ ∀ x ∈ J, x.val < 2 ^ Serac.kept sh.group.profile)
  pure (J.map ZMod.val)
/-- The low bits of J'. -/
def digits : Turn Unit := do
  let c := sh.group.profile.cores
  let J ← reply sh L (b.count sh.group.profile)
  L.slots.val.zipIdx.forM fun x => x.1.j.val.zipIdx.forM fun u => reveal u.1 ((toSlot c (block c) x.2 J).map (·.testBit u.2))
/-- The tags over K, on one slot. The 6,144 bits of W fill 24 elements, digit by digit. -/
def bitTags : Turn Unit := do
  let (m, n) := (deg sh.group.profile.cores, b.count sh.group.profile)
  let W ← L.slots.val[0]!.w.val.mapM fun w => do planes m (← point w)
  need (∀ v ∈ W, v.length = n * 1536)
  tagged L .K n (·.bits.1) fun v => dataK ((List.range n).map fun k => dot (elsK (chunk sh.tags.2.val 24 v))
    ((List.range 24).map fun i => ∑ a ∈ Finset.range 256, gen ^ a * (W.flatMap (chunk · 1536 k))[256 * i + a]!))
/-- What the next round needs. -/
def work : Turn State := do
  let (r, P) := (← done, ← plan)
  let roundOf (x : Place) := (Batch.step P x.val).round.val
  need (r < 2 ^ 32 ∧ ∀ x ∈ L.difference.1 :: L.tags.val.map (·.bits.1), x.val < P.steps.val.length)
  let b ← (if r = 0 then joined sh L b else pure b)
  if r = roundOf L.difference.1 then digits sh L b
  if L.tags.val ≠ [] ∧ r + 1 = roundOf L.tags.val[0]!.bits.1 then do settle; bitTags sh L b
  pure b
/-- take, the turn, and send. After a refusal the caller drops the batch, so its state stays open. -/
def round [seed_engine.Ext] (r : run.Run) (k : keys.Keys) (bytes : Slice U8) :
    Result (Option (Except Abort (alloc.vec.Vec U8 × run.Run × State))) := do
  let a ← run.Run.take r k bytes
  match a with
  | (.Err e, _) => pure (some (.error e))
  | (.Ok _, r) => match work sh L b r with
    | none => pure none
    | some (.error e, _) => pure (some (.error e))
    | some (.ok b, r) => do
      let a ← run.Run.send r k
      match a with
      | (.Err e, _) => pure (some (.error e))
      | (.Ok out, r) => pure (some (.ok (out, r, b)))

/-! ## Pass -/
/-- An attempt at a signer. -/
structure Attempt where
  void : Prop
  difference : List ℕ
  w : List (List K)
  y : List ℕ
  zeta : List (F × K)
  shown : F × K
/-- The points of count blocks by place, from those of a wire in each slot, from block number x on among total. -/
def byPlaces (count x total : ℕ) (wire : Slot → Wire) : Turn (List K) :=
  let c := sh.group.profile.cores
  L.slots.val.zipIdx.foldlM (init := List.replicate (count * block c) 0) fun all s => do
    let v ← planes (deg c) (← point (wire s.1))
    need (v.length = total * placesIn c 1 s.2)
    pure (fromSlot c (block c) s.2 (v.drop (x * placesIn c 1 s.2)) all)
/-- The values of a pair of vectors over F and K. -/
def both (count : ℕ) (x y : store.Data × ℕ) : Turn (List (F × K)) := do
  let (u, v) := (← overF x, ← overK y)
  need (u.length = count ∧ v.length = count)
  pure (u.zip v)
/-- The new blocks with their indexes and, at a signer, the attempts. -/
def made : Turn (List (ℕ × Block) × List Attempt) := do
  let p := sh.group.profile
  let n := b.count p
  let blocks ← (b.carried.zipIdx.filter (!·.1)).zipIdx.mapM fun x => do
    let bits ← (List.range (keeps p.cores)).mapM fun e => byPlaces sh L 1 x.2 (b.carried.count false) fun s => (s.blocks.elim [] (·.kept.val))[e]!
    pure (x.1.2, (⟨L.signers.val, x.1.2 % stages p, chunk b.core (block p.cores) x.1.2, bits⟩ : Block))
  let ready ← (rankOf L.signers.val sh.me.val).toList.mapM fun j => (List.range n).mapM fun k => do
    let w ← (List.range 4).mapM fun e => byPlaces sh L (stages p) (k * stages p) b.carried.length (·.w.val[e]!)
    let (listed, J) := (← clear (← told L.difference.2.2), ← reply sh L n)
    let masks ← L.tags.val.mapM fun t => do both n (← point t.residues.2) (← point t.bits.2)
    let own ← L.tags.val[j]?.toList.mapM fun t => do both n (← replied t.residues.1) (← replied t.bits.1)
    need (listed.length = n * T p ∧ b.y.length = n * 1280)
    pure (⟨Void (listed.map Bool.toNat) (T p) n k, chunk J 1536 k, w, chunk b.y 1280 k, masks.map (·[k]!), own.flatten[k]?.getD 0⟩ : Attempt)
  pure (blocks, ready.flatten)
end

/-! ## Readings -/
/-- The new blocks of slot s have the shape that the script gives. -/
structure Makes (c : nunatak_cores.profile.Profile) (s : ℕ) (x : Fresh) : Prop where
  sizes : x.places.val = placesIn c 1 s ∧ x.groups.val = groupsIn c 1 s ∧ x.digits.val = c.block_digits.val ∧ x.top.val = 4
  lengths : x.xi.val.length = (chain c).D ∧ x.inputs.val.length = NunatakCores.dealers c ∧ (∀ v ∈ x.inputs.val, v.val.length = 26) ∧
    x.set.val.length = (if lines c = 1 then c.block_digits.val + 4 else 0) ∧ x.kept.val.length = keeps c
/-- The layout has the shape that the script gives. -/
structure Shaped (p : profile.Profile) (l : List Bool) (L : Layout) : Prop where
  order : Chosen p L.signers.val ∧ L.new.val = l.count false ∧ ∃ n, 1 ≤ n ∧ n ≤ 128 ∧ l.length = n * stages p ∧ lists L.from.val = parts p n l
  slots : L.slots.val.length = slots p ∧ ∀ s (h : s < L.slots.val.length), let x := L.slots.val[s]
    x.runs.val[1]!.val.map (fun y => (y.1.val, y.2.val)) = runs p.cores (block p.cores) s ∧ (nats x.counts.val)[1]! = placesIn p.cores 1 s ∧
    (x.blocks.isSome ↔ 0 < l.count false) ∧ (∀ y ∈ x.blocks, Makes p.cores s y) ∧
    (lists x.carried.val)[1]!.length = (if 0 < l.count true then keeps p.cores else 0) ∧
    x.dithers.val.length = 4 * (f p + 1) ∧ x.j.val.length = p.cores.middle.val ∧ x.w.val.length = 4
  tags : L.tags.val.length = if p.kind = .First then T p else 0
/-- The state of the code holds y. -/
structure Prepares (sh : key.Share) (b : attempts.Batch) (y : State) : Prop where
  layout : Shaped sh.group.profile y.carried b.layout ∧ b.rank.map (·.val) = rankOf b.layout.signers.val sh.me.val
  core : HoldsQ b.core.val.val y.core ∧ y.core.length = y.count sh.group.profile * 1536
  bits : List.Forall₂ (fun a v => HoldPlanes (deg sh.group.profile.cores) a.val.val v) b.carried.val y.bits ∧
    y.bits.map List.length = b.layout.slots.val.map fun x => (lists x.carried.val)[1]!.length
  noise : HoldsN b.y.val.val y.y ∧ HoldsN b.low.val.val y.low
def IsTag (x : seed_engine.fq.F × seed_engine.k.K) (y : F × K) : Prop := IsF x.1 y.1 ∧ elK x.2 = y.2
def IsAttempt (m : ℕ) (x : attempts.Attempt) (y : Attempt) : Prop :=
  (x.void = true ↔ y.void) ∧ nats x.difference.val = y.difference ∧ HoldPlanes m x.w.val y.w ∧ HoldsN x.y.val y.y ∧
    List.Forall₂ IsTag x.zeta.val y.zeta ∧ IsTag x.shown y.shown
/-- The blocks and the nonces among some items. -/
def blocksIn (l : List pool.Item) : List attempts.Block := l.filterMap fun | .Block x => some x | _ => none
def sharesIn (l : List pool.Item) : List (List ℕ) := l.filterMap fun | .Nonce x _ => some (nats x.share.val) | _ => none

/-! ## Claims -/
variable [X : serac.Ext]
/-- At most 128 attempts, each with a nonce and one part for each stage. -/
def Sized (p : profile.Profile) (names : Slice (alloc.vec.Vec (Option order.Name))) : Prop :=
  names.val.length ≤ 128 ∧ ∀ a ∈ names.val, a.val.length = 1 + stages p

/-- **The program.** new refuses what is not admitted, and else runs the script. -/
def LaysOut : Prop := Words64 → ∀ p t (S A : U32) (τ : Usize) names r, Row p → Valid t → Sized p names →
  program p t S A τ.val (lists names.val) = .ok r →
  Layout.impl.new p t (S, A, τ) names ⦃ x => x = r ∧ ∀ a, x = .Ok a → Shaped p (carries (lists names.val)) a.1 ⦄

/-- **Join.** The places name one whole block for each carried part and, at a signer, one nonce for each attempt. -/
def Starts : Prop := Words64 → ∀ sh k noise limits salt q (S : U32) (τ : Usize) names (held : Slice pool.Held) (places : Slice Usize)
    (fresh : Array U8 48#usize) blocks l,
  let (p, items) := (sh.group.profile, places.val.filterMap fun i => held.val[i.val]?.map (·.item))
  let shares := if S.val.testBit sh.me.val then sharesIn items else []
  FitShare sh → Valid k.terms → IsNoise noise p → Sized p names → (∀ i ∈ places.val, i.val < held.val.length) → places.val.length < 2 ^ 16 →
  List.Forall₂ (IsBlock (deg p.cores)) (blocksIn items) blocks → (∀ y ∈ blocks, Whole p y) → blocks.length = (carries (lists names.val)).count true →
  (S.val.testBit sh.me.val → shares.length = names.val.length) → (∀ a ∈ shares, a.length = 1280 ∧ ∀ x ∈ a, x < 2 ^ 17) →
  program p k.terms S q.preparers τ.val (lists names.val) = .ok l →
  let call := attempts.Batch.start sh k noise limits salt q S τ names held places fresh
  match l with
  | .Err e => call ⦃ r => r = .Err e ⦄
  | .Ok (L, P) => (∀ x ∈ L.slots.val.zipIdx, ∀ w ∈ (lists x.1.carried.val)[1]!, Batch.IsWire P w.val .Bit (blocks.length * placesIn p.cores 1 x.2)) →
    ∀ a, run.Run.start k salt q nothing P = .ok a → call ⦃ r => match a, r with
      | .Ok a, .Ok b => b.2 = a.2 ∧ b.1.run = a.1 ∧ b.1.layout = L ∧
          Prepares sh b.1 (atJoin sh (chains noise) (bytes fresh.val) (bytes a.1.rid.val) (carries (lists names.val)) blocks shares)
      | .Err e, .Err e' => e = e'
      | _, _ => False ⦄

/-- **Steps and Pass.** They read all bytes as the machine does. -/
def Steps : Prop := Words64 → ∀ sh b y (reply : Slice U8), FitShare sh → Prepares sh b y →
  attempts.Batch.waits_for_verdict b ⦃ r => (r = true ↔ b.run.stage = .Verdict) ⦄ ∧
  (∀ k a, round sh b.layout y b.run k reply = .ok (some a) → attempts.Batch.step b sh k reply ⦃ r b' =>
    Matches (fun u v => u = v.1 ∧ b'.run = v.2.1 ∧ b'.layout = b.layout ∧ Prepares sh b' v.2.2) r a ⦄) ∧
  ∀ a, pass (made sh b.layout y) b.run reply = .ok (some a) → attempts.Batch.finish b sh reply ⦃ r => Matches (fun u v =>
    let m := deg sh.group.profile.cores
    u.digest = v.1 ∧ List.Forall₂ (fun x z => x.1.val = z.1 ∧ IsBlock m x.2 z.2) u.blocks.val v.2.1 ∧
      List.Forall₂ (IsAttempt m) u.attempts.val v.2.2 ∧ (∀ x ∈ u.blocks.val, FitBlock sh.group.profile x.2) ∧
      ∀ x ∈ u.attempts.val, FitAttempt sh.group.profile x) r a ⦄

/-- **What the coordinator reads:** for each attempt whether a signer has listed it as void, and J'. -/
def Sees : Prop := Words64 → ∀ p l L (x : relay.Relay) (J : Slice U32) (listed : Slice U64), Row p → Shaped p l L →
  let n := l.length / stages p
  relay.Relay.public_residues x L.difference.2.1 = .ok J → relay.Relay.public_bits x L.difference.2.2 = .ok listed →
  J.val.length = n * 1536 → listed.val.length = (n * T p + 63) / 64 → attempts.seen p L x ⦃ r => r.val.length = n ∧ ∀ k (h : k < r.val.length),
    (r.val[k].1 = true ↔ ∃ s < T p, bit listed.val (s * n + k)) ∧ r.val[k].2.val = chunk J.val 1536 k ⦄

end Refine.Serac.Attempts
