import Refine.SeedEngine.Statement.Keyed
import Refine.SeedEngine.Proof.Rings.TermClaims
import Refine.SeedEngine.Statement.Replies
import Rust.SeedEngineRelay.Funs
/-! # Bundles of values modulo 2^n

The paragraph on bundles in section 1 of specs/serac.md. -/
noncomputable section
namespace Refine.SeedEngine.Batch.Words
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine Finset Classical
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.Mldsa (read)

/-- n for values modulo 2^n, and 0 for other rings. -/
def bitsIn : Ring → ℕ
  | .Z n => n.val
  | _ => 0
/-- The packed places modulo 2^n of a slot among some places, and their lanes. -/
def packedZ (P : Plan) (n slot : ℕ) (l : List ℕ) : List ℕ :=
  l.filter fun p => bitsIn (step P p).ring = n ∧ (step P p).packed.map (·.val) = some slot
def lanesZ (P : Plan) (n slot : ℕ) (l : List ℕ) : ℕ := ((packedZ P n slot l).map fun p => (step P p).count.val).sum
/-- The most lanes of a slot. -/
def mostZ (P : Plan) (r n : ℕ) : ℕ := (range P.terms.slots.val).sup fun s => lanesZ P n s (places P r)
/-- The bundles of round r, by falling n: n and the number of points. -/
def ringBundles (P : Plan) (r : ℕ) : List (ℕ × ℕ) :=
  ((List.range' 1 41).reverse.filter fun n => 0 < mostZ P r n).map fun n => (n, (mostZ P r n + degreeOf P.terms - 1) / degreeOf P.terms)
/-- The bytes of some bundles. -/
def ringLen (m : ℕ) (l : List (ℕ × ℕ)) : ℕ := (l.map fun b => (m * b.2 * b.1 + 7) / 8).sum
/-- Point i of m planes of count values. -/
def planesAt (m n count : ℕ) (l : List ℕ) (i : ℕ) : GR m n := along (genG m n) m fun c => l[c * count + i]!
/-- The m planes of coordinates of count points, in n bits each. -/
def ringPlanes (m n count : ℕ) (y : ℕ → GR m n) : Bytes :=
  pack n ((List.range m).flatMap fun c => (List.range count).map fun i => (coordsG m n (y i))[c]!)

/-- The lanes of slot s. Each holds the point of a form less its mask. -/
def slotRing (P : Plan) (l : List store.Data) (r n s : ℕ) : List (GR (degreeOf P.terms) n) := (packedZ P n s (places P r)).flatMap fun p =>
  (List.range (step P p).count.val).map (maskedAt (ringAt (degreeOf P.terms) n l) (polys (degreeOf P.terms) l) (step P p))
/-- The cover of the holder of k at point i of a bundle of count points, whose pads start at byte a of each stream. -/
def coverRing (t : keys.Terms) (k : keys.Keys) (r : ℕ) (g : Bytes) (a n count i : ℕ) : GR (degreeOf t) n :=
  let m := degreeOf t
  ∑ b ∈ range k.crews.val.length,
    planesAt m n count (split n (m * count) (number (read (coverTape k b "seed-engine/cover-ring" r g) a ((m * count * n + 7) / 8)))) i *
      coverWord t.n.val t.slots.val (pointG m n) (slotG t n) (nats k.crews.val)[b]! k.me.val
/-- Point i of this bundle before its cover, at holder j. -/
def barePoint (P : Plan) (l : List store.Data) (r j n count i : ℕ) : GR (degreeOf P.terms) n :=
  ∑ s ∈ range P.terms.slots.val, indicator P.terms.slots.val (slotG P.terms n) s (pointG (degreeOf P.terms) n j) *
    ∑ d ∈ range (degreeOf P.terms), genG (degreeOf P.terms) n ^ d * (slotRing P l r n s).getD (d * count + i) 0
/-- The bytes of all bundles of the holder of k in round r, after the digest g. -/
def ringBytesOf (k : keys.Keys) (P : Plan) (l : List store.Data) (r : ℕ) (g : Bytes) : Bytes :=
  let m := degreeOf P.terms
  (ringBundles P r).zipIdx.flatMap fun b => ringPlanes m b.1.1 b.1.2 fun i => barePoint P l r k.me.val b.1.1 b.1.2 i +
    coverRing P.terms k r g (ringLen m ((ringBundles P r).take b.2)) b.1.1 b.1.2 i
/-- The packed places modulo 2^n in the order of bundles, slots and places. -/
def sentZ (P : Plan) (r : ℕ) : List (ℕ × Step) := (ringBundles P r).flatMap fun b =>
  (List.range P.terms.slots.val).flatMap fun s => (packedZ P b.1 s (places P r)).map fun p => (b.1, step P p)

/-- The values of a bundle that starts at byte a of a message, unless a fill bit is set. -/
def ringValues (m a n count : ℕ) (b : Bytes) : Option (List ℕ) := unpack n (m * count) (piece b a ((m * count * n + 7) / 8))
/-- Point i of this bundle on slot s, by interpolation over all holders. -/
def onSlotG (P : Plan) (msg : List Bytes) (a n count s i : ℕ) : GR (degreeOf P.terms) n := ∑ j ∈ range P.terms.n.val,
  weight (pointG (degreeOf P.terms) n) (slotG P.terms n s) (preparers P) j *
    planesAt (degreeOf P.terms) n count ((ringValues (degreeOf P.terms) a n count msg[j]!).getD []) i
/-- Lane d count + e of this slot is coordinate d of point e. -/
def laneOn (P : Plan) (msg : List Bytes) (a n count s lane : ℕ) : ℕ :=
  (coordsG _ n (onSlotG P msg a n count s (lane % count)))[lane / count]!
/-- The reply to place number i of round r, where the bundles start at byte a. -/
def ringReply (P : Plan) (r : ℕ) (msg : List Bytes) (a i : ℕ) : Bytes :=
  let t := step P (places P r)[i]!
  (ringBundles P r).zipIdx.flatMap fun b => t.packed.elim [] fun s => if bitsIn t.ring = b.1.1 then
    pack b.1.1 ((List.range' (lanesZ P b.1.1 s.val ((places P r).take i)) t.count.val).map
      (laneOn P msg (a + ringLen (degreeOf P.terms) ((ringBundles P r).take b.2)) b.1.1 b.1.2 s.val)) else []
/-- All bundles of all holders are well formed. -/
def RingsFit (P : Plan) (r : ℕ) (msg : List Bytes) (a : ℕ) : Prop := ∀ b ∈ (ringBundles P r).zipIdx, ∀ j < P.terms.n.val,
  (ringValues (degreeOf P.terms) (a + ringLen (degreeOf P.terms) ((ringBundles P r).take b.2)) b.1.1 b.1.2 msg[j]!).isSome

/-- The rules on round r that Program keeps. -/
structure RoundOk (P : Plan) (r : ℕ) : Prop where
  terms : Valid P.terms
  parties : preparers P < 2 ^ P.terms.n.val
  round : 1 ≤ r ∧ r ≤ rounds P
  size : (places P r).length < cap ∧ ((places P r).map fun p => (step P p).count.val).sum < cap
  steps : ∀ p ∈ places P r, p < P.steps.val.length ∧ (∀ s ∈ (step P p).packed, s.val < P.terms.slots.val) ∧
    ∀ n, (step P p).ring = .Z n → 1 ≤ n.val ∧ n.val ≤ 41

/-- ring_bundles and ring_bundled give the bundles and their bytes. -/
def RingSizes : Prop := Words64 → ∀ P (r : Usize), RoundOk P r.val →
  Plan.ring_bundles P r ⦃ v => v.val.map (fun b => (b.1.val, b.2.val)) = ringBundles P r.val ⦄ ∧
  Plan.ring_bundled P r ⦃ v => v.val = ringLen (degreeOf P.terms) (ringBundles P r.val) ⦄

/-- send_rings appends the bundles, and keeps the points of stars. -/
def SendsRings : Prop := Words64 → ∀ P (k : keys.Keys) (s : store.Store) (r : Usize) (g : Array U8 64#usize) (out : alloc.vec.Vec U8),
  RoundOk P r.val → Keyed k → k.terms = P.terms → out.val.length < 2 ^ 58 → s.stars.val.length < 2 ^ 59 →
  (∀ a ∈ sentZ P r.val, RingThere (degreeOf P.terms) s.points.val a.2) →
    (ringBytesOf k P s.points.val r.val (bytes g.val)).length = ringLen (degreeOf P.terms) (ringBundles P r.val) ∧
    bundle.send_rings k P s r (some g) out ⦃ s' o => Starred (degreeOf P.terms) s s' (sentZ P r.val) ∧
      bytes o.val = bytes out.val ++ ringBytesOf k P s.points.val r.val (bytes g.val) ⦄

/-- open_rings appends the replies to the packed places modulo 2^n, on all messages that are long enough. After a refusal the caller
drops the replies. -/
def OpensRings : Prop := Words64 → ∀ P (r a : Usize) (msg out : Slice (alloc.vec.Vec U8)), RoundOk P r.val →
  out.val.length = (places P r.val).length → (∀ b ∈ out.val, b.val.length < 2 ^ 58) →
  (ringBundles P r.val ≠ [] → P.terms.n.val ≤ msg.val.length ∧ ∀ j < P.terms.n.val,
    a.val + ringLen (degreeOf P.terms) (ringBundles P r.val) ≤ (owned msg.val)[j]!.length) →
  bundle.open_rings P r msg a out ⦃ e out' => if RingsFit P r.val (owned msg.val) a.val then
    e = .Ok () ∧ owned out'.val = (owned out.val).mapIdx fun i b => b ++ ringReply P r.val (owned msg.val) a.val i
    else e = .Err .Malformed ⦄

end Refine.SeedEngine.Batch.Words
