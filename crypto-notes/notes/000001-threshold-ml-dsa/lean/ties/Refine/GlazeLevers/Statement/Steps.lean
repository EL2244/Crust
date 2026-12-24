import Refine.GlazeLevers.Statement.Plan
import Refine.GlazeLevers.Statement.Matrix
import Refine.GlazeSamples.Statement.Steps
import Refine.GlazeLasting.Statement.Weights
/-! # The text of a session: Upload, Project, the early test and Multiply (section 4 of specs/glaze-lasting-levers.md)

A step gives a refusal, or what it sends and the next state. It has no value if a draw does not end. Digests, tosses and sids are the caller's:
pool, channel and signer tie them, and nothing here bars two uploads on one sid. Project, the reply to Project and the reply to Multiply test no load. Store, samples, tags and keys have the words of
Refine.GlazeSamples, and the ring those of Refine.GlazeLasting. -/
noncomputable section
namespace Refine.GlazeLevers
open Rust Classical Finset
open glaze_lasting (error.Abort)
open Common (Bytes)
open Moulin (Fp)
open Glaze (cshake draws two)
open GlazeJoined (cut zeros)
open MoulinUnaided.Wire (Landed pack unpack)
open GlazeLasting (ZQ Pairs Write Go due need lagrange packZ unpackZ drawQ drawsQ)
open GlazeLasting.Ring (each forward backward slotsOf text)
open GlazeLasting.Draws (chain near)
open GlazeLasting.Check (joined)
open GlazeSamples (Loaded Macs blank dot hashed onQ)
open GlazeSamples.Session (committed context packed)

/-- The weights of the early test: for three lanes chi, G^T chi and the weights on the share, then beta, and two lanes of the column test. -/
structure Early where
  (chi back lasting : List (List ZQ))
  beta : List ZQ
  lanes : List (List ZQ)
/-- A session at a party. The verdicts off (K4) and failed (a digit test) wait for the write of marks. -/
structure Sess where
  pairs : Pairs
  plan : Plan
  (sid weighed : Bytes)
  (load stage spent : ℕ)
  draws : Option Bytes
  a : List (List ZQ)
  (weights keyed rest ct pads : List ZQ)
  (phase y z : List ℤ)
  (slots products : List Fp)
  matrix : Option (List (List ℤ))
  early : Option Early
  held : List (List ZQ)
  (tags keys : List Macs)
  (off failed : Bool)
abbrev Step (α : Type) := Go (α × Sess)

namespace Sess
variable (σ : Sess)
def size : ℕ := σ.pairs.set.length
def kind : Kind := GlazeLevers.kind σ.plan.cls
/-- The places of the other members, and their numbers. -/
def others : List ℕ := (List.range σ.size).erase σ.pairs.place
def partners : List ℕ := σ.others.map (σ.pairs.set[·]!)
/-- zeta and zeta' of a group toward a place. -/
def toward (place group : ℕ) : List ZQ := (σ.pads.drop (σ.plan.pads * place + 6 + 10 * group)).take 10
def turn (stage : ℕ) : Except error.Abort Unit := need (σ.stage = stage) .State
def admitted (l : Loaded) : Except error.Abort Unit := l.admits σ.load σ.pairs.set
/-- The verdict of digit tests opens only when no write is owed. -/
def passed (l : Loaded) (failed : Bool) : Except error.Abort Unit :=
  if failed ∧ (σ.admitted l = .ok () ∨ σ.admitted l = .error .Marked) then .error .Column else σ.admitted l
/-- The handed messages with count residues and a hash each: all tags, and then the ranges. Each gives its residues, their bytes and the hash. -/
def read (step : ℕ) (context x : Bytes) (count : ℕ) : Except error.Abort (List (List ZQ × Bytes × Bytes)) := do
  let bytes := (132 * count + 7) / 8
  need (x.length = (bytes + 96) * σ.others.length) .Form
  let parts := cut (bytes + 96) σ.others.length x
  need (∀ k < σ.others.length, (σ.pairs.handed σ.others[k]! step context parts[k]!).isSome) .Tag
  need (∀ m ∈ parts, (unpackZ count (m.take bytes)).isSome) .Form
  pure (parts.map fun m => ((unpackZ count (m.take bytes)).getD [], m.take bytes, (m.drop bytes).take 64))
/-- Values, joined tags and joined keys at the places from a to b are erased, and so are the pads from c to d toward each member. -/
def erase (a b c d : ℕ) : Sess :=
  let wipe (m : Macs) : Macs := { m with joined := blank a b m.joined }
  { σ with held := σ.held.map (blank a b), tags := σ.tags.map wipe, keys := σ.keys.map wipe
           pads := σ.pads.mapIdx fun i x => if c ≤ i % σ.plan.pads ∧ i % σ.plan.pads < d then 0 else x }
/-- The shares of products are erased. -/
def eraseProducts : Sess := { σ with products := .replicate σ.products.length 0 }
/-- The fields of the label of a prover's places, and the places of the slice number k with the listed ones. -/
def label (l : Loaded) (prover : ℕ) : List Bytes := [l.store.sid, σ.sid, le 1 prover ++ le 1 1, le 4 0]
def parts (k : ℕ) : List (ℕ × ℕ) := [(0, σ.plan.rows), (σ.plan.rows + k * σ.plan.handed, σ.plan.handed)]
/-- The elements that the coordinator hands to the own rank, among count, in so many bits and each below a bound. -/
def ownRank (count bits bound : ℕ) (x : Bytes) : Except error.Abort (List ℕ) := do
  let n := 256 * (ranked count σ.size σ.pairs.place).length
  need (x.length = n * bits / 8) .Form
  need (∀ v ∈ unpack bits n x, v < bound) .Form
  pure (unpack bits n x)
/-- Where place k of a list of count elements lies in the list for the own rank, if its element has this rank. -/
def Owns (count k : ℕ) : Prop := k / 256 < count ∧ k / 256 % σ.size = σ.pairs.place
def within (k : ℕ) : ℕ := 256 * (k / 256 / σ.size) + k % 256
end Sess

namespace Session
structure Fns where
  upload : Loaded → Pairs → Plan → Bytes → Bytes → Bytes → Step (Bytes × Bytes × Bytes)
  uploaded : Sess → Loaded → Bytes → Landed → ℕ → Bytes → Bytes → Bytes → Step Unit
  project : Sess → Bytes → Step (List Bytes)
  projected : Sess → Landed → ℕ → Step Unit
  early : Sess → Loaded → Bytes → Bytes → Step (List Bytes)
  testEarly : Sess → Loaded → Bytes → Landed → ℕ → Step (Write × Loaded)
  multiply : Sess → Loaded → Step Bytes
  multiplied : Sess → Bytes → Step Unit

variable [glaze_lasting_levers.Ext]
/-- The pads toward all members: zeta_e, zeta'_e, and those of the groups. -/
def pads (π : Pairs) (p : Plan) (sid : Bytes) : Option (List ZQ) := do
  let kind label count := π.padQ label [sid] (.replicate (π.set.length * count) 0)
  let a ← kind "glaze-levers/early-first" 3; let b ← kind "glaze-levers/early-second" 3; let c ← kind "glaze-levers/toward" (10 * p.groups)
  pure ((List.range π.set.length).flatMap fun r => (a.drop (3 * r)).take 3 ++ (b.drop (3 * r)).take 3 ++ (c.drop (10 * p.groups * r)).take (10 * p.groups))
/-- The values at the places toward a member: y, six pads, two masks, and for each group Y + zeta and zeta'. -/
def values (σ : Sess) (key : Bytes) (place : ℕ) : Option (List ZQ) := do
  let masks ← drawsQ (GlazeLasting.Draws.stream key "cm" σ.pairs.set[place]!) 2
  pure (σ.y.map Int.cast ++ (σ.pads.drop (σ.plan.pads * place)).take 6 ++ masks ++ (List.range σ.plan.groups).flatMap fun g =>
    (σ.toward place g).mapIdx fun l (x : ZQ) => if l < 5 then x + (near (chain key "g" g σ.kind.lane.1 σ.kind.lane.2 5)[l]! 0 : ℤ) else x)
/-- The tags toward partner number k, and the handed message after its length. -/
def hand (σ : Sess) (l : Loaded) (V : ℕ → List ℕ) (key cx : Bytes) (listed : List (ℤ × ℤ)) (k : ℕ) : Macs × Bytes :=
  let j := σ.partners[k]!; let h := σ.plan.handed
  let sent := committed l V key (1 + j) (σ.plan.rows + k * h) h (σ.held[k]!.drop σ.plan.rows)
  let n := σ.plan.rows + h; let y := GlazeSamples.Inner.dithered V 39 (σ.parts k) ((l.partner j).tags.long[·]!) key "dt" j; let rs i := (listed ++ sent)[i]!.2
  let m := σ.pairs.hand σ.others[k]! 1 cx (packed sent ++ GlazeSamples.Packed.counters (GlazeSamples.Tags.counters onQ n y rs))
  (.of n fun i => GlazeSamples.Tags.tag onQ (y i) (GlazeSamples.Tags.counter onQ n (fun v => y (i / n * n + v)) rs (i % n / 28)), Glaze.two m.length ++ m)
/-- Step 1, on the digest dg after the nonces and a key of draws. It gives the listed samples, the samples of the engine and the framed messages. -/
def upload (l : Loaded) (π : Pairs) (p : Plan) (sid dg key : Bytes) : Go ((Bytes × Bytes × Bytes) × Sess) := do
  let s := π.set.length; let c := kind p.cls
  (need (p.Fits ∧ l.store.T ≤ s ∧ s ≤ 32 ∧ π.party = l.store.party) .Task : Except _ _)
  (l.admits l.load π.set : Except _ _)
  let weights := (List.range s).map (lagrange π.set · 0)
  let pads ← (pads π p sid : Option _)
  let a ← (Ring.vectors l.store.name p.cls sid p.samples 32 : Option _)
  let begun : Sess :=
    { pairs := π, plan := p, sid, weighed := zeros 64, load := l.load, stage := 1, spent := 0, draws := some key, a, weights, keyed := [], rest := [], ct := []
      pads, phase := [], y := chain key "y" 0 c.projection.1 c.projection.2 c.rows, z := [], slots := [], products := [], matrix := none, early := none
      held := [], tags := [], keys := [], off := false, failed := false }
  let held ← (begun.others.mapM (values begun key) : Option _)
  let keyed := (backward (text.inner 32 a (l.hat.take 8192))).map (· * weights[π.place]!)
  let padded ← (π.padQ "glaze-lasting/sample" [sid] keyed : Option _)
  let nz j i := (chain key "nz" j c.noise.1 c.noise.2 256)[i]!
  let sa j i : ℕ := (padded[256 * j + i]! + ((nz j i : ℤ) : ZQ)).val
  let phase := each p.n fun j i => nz j i - (sa j i % 2 ^ c.cut - 2 ^ (c.cut - 1))
  let σ := { begun with held, keyed, phase, slots := slotsOf (phase.map Int.cast) }
  let V ← (GlazeSamples.Inner.public (σ.label l π.party) 39 [(0, p.rows + σ.others.length * p.handed)] : Option _)
  let listed := committed l V key 0 0 p.rows held[0]!
  let made := (List.range σ.others.length).map (hand σ l V key (context dg (packed listed)) listed)
  pure ((packed listed, pack p.sb (each p.n fun j i => sa j i / 2 ^ c.cut), made.flatMap (·.2)), { σ with tags := made.map (·.1) })
/-- The ranges of sums and quotients, the moved phase with its slots, and ct. -/
def takeSums (σ : Sess) (sums quotients : Bytes) : Except error.Abort Sess := do
  let p := σ.plan; let s := σ.size; let low := 32 * p.last * p.sb
  need (sums.length = p.summed s) .Form
  let su := unpack p.sb (256 * p.last) (sums.take low) ++ unpack (p.sb + qb s) (256 * (p.samples - p.last)) (sums.drop low)
  need (∀ x ∈ su, x < s * 2 ^ p.sb) .Form
  let qu ← σ.ownRank p.last (qb s) s quotients
  let phase := σ.phase.mapIdx fun k (x : ℤ) => if σ.Owns p.last k then x - 10239 * (qu[σ.within k]! : ℕ) else x
  let ct := su.map fun x => ((2 ^ σ.kind.cut * x + s * 2 ^ (σ.kind.cut - 1) : ℕ) : ZQ)
  pure { σ with phase, slots := slotsOf (phase.map Int.cast), ct, rest := ct.mapIdx fun k x => x - σ.keyed[k]! - (phase[k]! : ℤ) }
/-- The samples and counters in the listed bytes and in a handed message less its tag. -/
def opened (m h : ℕ) (listed x : Bytes) : Option (List ℕ × List ℕ) := do
  let bytes := (148 * h + 7) / 8
  pure ((← GlazeSamples.Packed.readSamples 148 m listed) ++ (← GlazeSamples.Packed.readSamples 148 h (x.take bytes)),
    ← GlazeSamples.Packed.readCounters (20 * ((m + h + 27) / 28)) (x.drop bytes))
/-- Frames and lengths, all tags, each on the listed entry of its sender, and then all ranges. -/
def received (σ : Sess) (dg : Bytes) (y : Landed) (i : ℕ) (beside : Bytes) : Except error.Abort (List (List ℕ × List ℕ)) := do
  let some m := GlazeJoined.Pool.framed σ.others.length beside | throw .Form
  need (∀ x ∈ m, (148 * σ.plan.handed + 7) / 8 + 32 ≤ x.length) .Form
  need (∀ k < σ.others.length, (σ.pairs.handed σ.others[k]! 1 (context dg (y.entry i σ.others[k]!)) m[k]!).isSome) .Tag
  let some all := (List.range σ.others.length).mapM fun k =>
    opened σ.plan.rows σ.plan.handed (y.entry i σ.others[k]!) (m[k]!.take (m[k]!.length - 32)) | throw .Form
  pure all
/-- The reply to step 1, with the listed samples in field i. A prover hands this party the slice of its rank among the prover's partners. -/
def uploaded (σ : Sess) (l : Loaded) (dg : Bytes) (y : Landed) (i : ℕ) (sums quotients beside : Bytes) : Go (Unit × Sess) := do
  (σ.turn 1 : Except _ _); (σ.admitted l : Except _ _)
  let τ ← (takeSums σ sums quotients : Except _ _)
  let m ← (received σ dg y i beside : Except _ _)
  let keys ← ((σ.others.zip m).mapM fun (place, samples, counters) => do
    let j := σ.pairs.set[place]!; let parts := σ.parts (if place < σ.pairs.place then σ.pairs.place - 1 else σ.pairs.place)
    let V ← GlazeSamples.Inner.public (σ.label l j) 39 parts
    let n := σ.plan.rows + σ.plan.handed; let p := l.partner j
    pure (Macs.of n fun i => GlazeSamples.Tags.key onQ p.digits[i / n]! samples[i % n]! (GlazeSamples.Inner.table V 39 parts (p.keys.long[·]!) i)
      counters[(n + 27) / 28 * (i / n) + i % n / 28]!) : Option _)
  pure ((), { τ with stage := 2, keys })
/-- Step 3, on a seed of 64 bytes: K2 and the own z. -/
def project (σ : Sess) (seed : Bytes) : Go (List Bytes × Sess) := do
  let G ← (Matrix.read (Matrix.sizes σ.plan.cls) seed σ.plan.n : Option _)
  (σ.turn 2 : Except _ _); (need (Matrix.Short (Matrix.sizes σ.plan.cls) G) .Matrix : Except _ _)
  let z := List.zipWith (· + ·) σ.y (GlazeLasting.Matrix.times G σ.phase); let half : ℤ := 2 ^ (σ.kind.zBits - 1)
  (need (∀ x ∈ z, -half ≤ x ∧ x < half) .OwnProjection : Except _ _)
  pure ([pack σ.kind.zBits (z.map fun x => (x + half).toNat)], { σ with stage := 3, z, y := [], matrix := some G })
/-- The reply to step 3: K3. The state keeps z less the own z. -/
def projected (σ : Sess) (y : Landed) (i : ℕ) : Go (Unit × Sess) := do
  (σ.turn 3 : Except _ _)
  let z := List.zipWith (fun (x : ℕ) (own : ℤ) => (x : ℤ) - σ.size * 2 ^ (σ.kind.zBits - 1) - own)
    (unpack (σ.kind.zBits + Nat.clog 2 σ.size) σ.plan.rows (y.common.getD i [])) σ.z
  (need ((z.map fun x : ℤ => x ^ 2).sum ≤ σ.kind.betaZ * (σ.size - 1)) .Projection : Except _ _)
  pure ((), { σ with stage := 4, z })
/-- chi and beta from the digest, and the lanes from toss 1. Lane l has 1 at place m + 6 + l and 0 at the other mask. -/
def weigh (σ : Sess) (toss dg : Bytes) : Go Early := do
  let G ← (due σ.matrix : Except _ _)
  let f := cshake "glaze-levers/early" dg; let m := σ.plan.rows
  let (chi, i) ← (draws (draws (drawQ f) m) 3 0 : Option _)
  let (beta, _) ← (draws (drawQ f) 3 i : Option _)
  let (u, _) ← (draws (draws (drawQ (cshake "glaze-levers/early-columns" toss)) (m + σ.plan.handed)) 2 0 : Option _)
  let back := chi.map (Matrix.back G σ.plan.n)
  pure ⟨chi, back, back.map fun b => (text.adjoint 32 σ.a b).map (-·), beta, u.mapIdx fun l v => (v.set (m + 6 + l) 1).set (m + 7 - l) 0⟩
/-- The 40 sums of a column test, by column and then by lane. -/
def columns (σ : Sess) (w : Early) (f : ℕ → ZQ) : List ZQ :=
  (List.range 40).map fun i => GlazeSamples.Tags.laneSum (σ.plan.rows + σ.plan.handed) ((w.lanes[i % 2]!)[·]!) f (i / 2)
/-- Lane l of chi y + zeta + beta zeta', on values, joined tags or joined keys, and with the part on the share under the weight c. -/
def fresh (w : Early) (l : ℕ) (v : List ZQ) : ZQ := dot w.chi[l]! v + joined w.beta (v.drop w.chi[l]!.length) l
def claimed (w : Early) (l : ℕ) (v : List ZQ) (c : ZQ) (lasting : List ZQ) : ZQ := fresh w l v + c * dot w.lasting[l]! lasting
/-- Step 5, on 64 bytes of toss 1 and the digest dg after step 3. -/
def early (σ : Sess) (l : Loaded) (toss dg : Bytes) : Go (List Bytes × Sess) := do
  (σ.turn 4 : Except _ _); (σ.admitted l : Except _ _)
  let w ← weigh σ toss dg
  let tables ← (σ.tags.mapM fun m => due m.columns : Except _ _)
  let sent := (List.range σ.others.length).flatMap fun k => let j := σ.partners[k]!; let v := σ.held[k]!
    let m := packZ (((List.range 3).map fun e => fresh w e v - dot w.back[e]! σ.keyed) ++ [dot w.lanes[0]! v, dot w.lanes[1]! v])
    σ.pairs.hand σ.others[k]! 5 dg (m ++ hashed dg σ.pairs.party j m (columns σ w tables[k]! ++
      (List.range 3).map fun e => claimed w e σ.tags[k]!.joined σ.weights[σ.pairs.place]! (l.partner j).tags.joined))
  pure ([sent], { σ with stage := 5, matrix := none, early := some w, weighed := dg, tags := σ.tags.map ({ · with columns := none }) })
/-- The reply to step 5: tags and ranges, then the digit test of each partner, the marks, and the verdict of K4 in each lane. -/
def testEarly (σ : Sess) (l : Loaded) (dg : Bytes) (y : Landed) (i : ℕ) : Go ((Write × Loaded) × Sess) := do
  (σ.turn 5 : Except _ _); (σ.admitted l : Except _ _)
  let m ← (σ.read 5 dg (y.own.getD i []) 5 : Except _ _)
  let w ← (due σ.early : Except _ _)
  let tables ← (σ.keys.mapM fun m => due m.columns : Except _ _)
  let failed := (List.range m.length).map fun k => let j := σ.partners[k]!; let p := l.partner j; let u := m[k]!.1
    decide (hashed dg j σ.pairs.party m[k]!.2.1 (((columns σ w tables[k]!).mapIdx fun x s => s - ((p.digits[x / 2]! : ℤ) : ZQ) * u[3 + x % 2]!) ++
      (List.range 3).map fun e => claimed w e σ.keys[k]!.joined σ.weights[σ.others[k]!]! p.keys.joined - p.digit * u[e]!) ≠ m[k]!.2.2)
  let off := ∃ e < 3, (m.map (·.1[e]!)).sum + joined w.beta (σ.pads.drop (σ.plan.pads * σ.pairs.place)) e ≠
    ∑ r ∈ range σ.plan.rows, (w.chi[e]!)[r]! * (σ.z[r]! : ℤ) - dot w.back[e]! σ.rest
  let τ := σ.erase 0 (σ.plan.first 0) 0 6
  pure (l.mark σ.partners failed,
    { τ with stage := 6, early := none, off := decide off, failed := true ∈ failed, keys := τ.keys.map ({ · with columns := none }) })
/-- For each product on samples (a, b), the values at the roots of lambda a_a^T t a_b - ct_a ax_b - ct_b ax_a - ph_a ph_b, with ct_a ct_b at rank 0. -/
def crossed (σ : Sess) (l : Loaded) : List ZQ :=
  let ct := forward σ.ct; let ax := forward σ.keyed; let ph := forward (σ.phase.map Int.cast)
  (Ring.bilinear 32 σ.a (l.hat.drop 8192) σ.plan.products).mapIdx fun k x =>
    let a := 256 * σ.plan.products[k / 256]!.1 + k % 256; let b := 256 * σ.plan.products[k / 256]!.2 + k % 256
    x * σ.weights[σ.pairs.place]! - ct[a]! * ax[b]! - ct[b]! * ax[a]! - ph[a]! * ph[b]! + if σ.pairs.place = 0 then ct[a]! * ct[b]! else 0
/-- Step 6, once the marks are written. -/
def multiply (σ : Sess) (l : Loaded) : Go (Bytes × Sess) := do
  (σ.turn 6 : Except _ _); (σ.passed l σ.failed : Except _ _); (need (σ.off = false) .Early : Except _ _)
  let key ← (due σ.draws : Except _ _)
  let x := backward (crossed σ l); let count := σ.plan.products.length
  let padded ← ((List.range count).mapM fun e => σ.pairs.padQ "glaze-levers/product" [two e, σ.weighed] ((x.drop (256 * e)).take 256) : Option _)
  let pm e i := (chain key "pm" e σ.kind.product.1 σ.kind.product.2 256)[i]!
  let whole e i : ZQ := (padded[e]!)[i]! + (pm e i : ℤ)
  let kept := slotsOf (each (256 * count) fun e i => (((whole e i).val - pm e i : ℤ) : Fp))
  pure (pack (cb σ.size) (each (256 * count) fun e i => Ring.top (whole e i) (cb σ.size)),
    { σ with stage := 7, draws := none, ct := [], phase := []
             products := each (256 * count) fun e i => kept[256 * e + i]! + σ.slots[256 * σ.plan.products[e]!.1 + i]! * σ.slots[256 * σ.plan.products[e]!.2 + i]! })
/-- The carries of the own rank, from the reply to step 6. -/
def multiplied (σ : Sess) (carries : Bytes) : Go (Unit × Sess) := do
  (σ.turn 7 : Except _ _)
  let cy ← (σ.ownRank σ.plan.products.length (yb σ.size) (σ.size + 1) carries : Except _ _)
  pure ((), { σ with stage := 8, products := σ.products.mapIdx fun k x => if σ.Owns σ.plan.products.length k then x - (Ring.carried cy)[σ.within k]! else x })
def text : Fns := ⟨upload, uploaded, project, projected, early, testEarly, multiply, multiplied⟩
end Session

end Refine.GlazeLevers
