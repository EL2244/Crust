import Refine.SeedEngine.Statement.Keyed
import Refine.SeedEngine.Statement.Terms
import Refine.SeedEngine.Statement.CoversShort
import Rust.SeedEngineRelay.Funs
/-! # The bundles that a holder sends

Section 9 of specs/seed-engine.md and the bundles of section 1 of specs/serac.md, for plain plans. -/
noncomputable section
namespace Refine.SeedEngine.Batch
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine Finset _root_.SeedEngine Classical
open seed_engine.program hiding Ring Unit
open Common (Bytes)

/-- The lanes of the packed places of round r in slot s, for bits and for residues. Each holds the point of a form less its mask. -/
def slotBits (P : Plan) (x : Mem) (r s : ℕ) : List K :=
  (packedIn P .Bit s (places P r)).flatMap fun p => (masked x.points (step P p) .none).ks
def slotResidues (P : Plan) (x : Mem) (r s : ℕ) : List Fq :=
  (packedIn P .Residue s (places P r)).flatMap fun p => (masked x.points (step P p) .none).qs
/-- Point i of the bundle of bits of the holder of k, in round r after the digest g. -/
def bitPoint (k : keys.Keys) (P : Plan) (x : Mem) (r : ℕ) (g : Bytes) (i : ℕ) : K :=
  let n := bundle P r .Bit
  (∑ s ∈ range P.terms.slots.val, indicator P.terms.slots.val (slotE P.terms) s (pointE (deg P) k.me.val) *
    ∑ b ∈ range (deg P), zeta (deg P) ^ b * (slotBits P x r s).getD (b * n + i) 0) + coverBits k r g n i
/-- Point i of the bundle of residues. -/
def residuePoint (k : keys.Keys) (P : Plan) (x : Mem) (r : ℕ) (g : Bytes) (i : ℕ) : Fq :=
  (∑ s ∈ range P.terms.slots.val, indicator P.terms.slots.val slotQ s (pointQ k.me.val) * (slotResidues P x r s).getD i 0) +
    coverResidues k r g (bundle P r .Residue) i
/-- The same modulo p. -/
def slotShorts (P : Plan) (x : Mem) (r s : ℕ) : List Fs :=
  (packedIn P .Short s (places P r)).flatMap fun p => (masked x.points (step P p) .none).ss
def shortPoint (k : keys.Keys) (P : Plan) (x : Mem) (r : ℕ) (g : Bytes) (i : ℕ) : Fs :=
  (∑ s ∈ range P.terms.slots.val, indicator P.terms.slots.val slotS s (pointS k.me.val) * (slotShorts P x r s).getD i 0) +
    coverShorts k r g (bundle P r .Short) i
/-- The bytes of these three bundles. -/
def bundles (k : keys.Keys) (P : Plan) (x : Mem) (r : ℕ) (g : Bytes) : Bytes :=
  planeBytes (deg P) ((List.range (bundle P r .Bit)).map (bitPoint k P x r g)) ++
    pack 23 ((List.range (bundle P r .Residue)).map fun i => (residuePoint k P x r g i).val) ++
    pack 10 ((List.range (bundle P r .Short)).map fun i => (shortPoint k P x r g i).val)
/-- The same modulo 2^n. Point i of bundle number b carries m lanes of each slot. -/
def slotNumbers (P : Plan) (x : Mem) (r n s : ℕ) : List (Lam n) :=
  (packedIn P (zRing n) s (places P r)).flatMap fun p => (masked x.points (step P p) .none).ls n
def ringPointAt (k : keys.Keys) (P : Plan) (x : Mem) (r : ℕ) (g : Bytes) (n c a i : ℕ) : Lam n :=
  (∑ s ∈ range P.terms.slots.val, indicator P.terms.slots.val (slotZ P.terms n) s (pointZ (deg P) n k.me.val) *
    ∑ d ∈ range (deg P), zetaL (deg P) n ^ d * (slotNumbers P x r n s).getD (d * c + i) 0) + coverRing k r g n c a i
/-- The bytes of all bundles modulo 2^n, and the stars that are kept on the way. -/
def ringBundleBytes (k : keys.Keys) (P : Plan) (x : Mem) (r : ℕ) (g : Bytes) : Bytes :=
  (ringBundles P r).zipIdx.flatMap fun ((n, c), i) =>
    ringPlanes (deg P) n ((List.range c).map (ringPointAt k P x r g n c (ringBundled P ((ringBundles P r).take i))))
def packedStars (P : Plan) (x : Mem) (r : ℕ) : List ((ℕ × ℕ) × Vec) :=
  (ringBundles P r).flatMap fun b => (List.range P.terms.slots.val).flatMap fun s =>
    (packedIn P (zRing b.1) s (places P r)).flatMap fun p => keptStar x.points (step P p)
/-- The holder has the points that the packed places of round r read. -/
def PackedThere (P : Plan) (x : Mem) (r : ℕ) : Prop := ∀ p ∈ places P r, (step P p).packed.isSome → Sendable x.points (step P p) .none

/-- **The covers are those of the model,** on keys with no seal (by ReadsBare bundles read none). Let v b be the value of the key for covers with number b, and w the values by sets. The sum
over the keys of a holder, as in coverBits and coverResidues, is Slots.cover over the sets that have keys. -/
def CoversJoined : Prop := ∀ k, Fit k → ∀ (R : Type) [CommRing R] (π : Points (Fin k.terms.n.val) R) (S : Slots π (Fin k.terms.slots.val))
  (x a v : ℕ → R) (w : Finset (Fin k.terms.n.val) → R) (j : Fin k.terms.n.val), (∀ j, π.x j = x j) → (∀ s, S.a s = a s) → j.val = k.me.val →
    (∀ b < k.crews.val.length, w (among _ (nats k.crews.val)[b]!) = v b) →
    ∑ b ∈ range k.crews.val.length, v b * coverWord k.terms.n.val k.terms.slots.val x a (nats k.crews.val)[b]! k.me.val =
      S.cover univ ((covers k.terms).map (among _)).toFinset w j

/-- send appends the bundles of bits and residues, and send_rings those modulo 2^n. They have the lengths that the plan states.
Both calls need keys that fit and the points of packed places, also in a round with no such bundle. -/
def SendsBundles : Prop := Words64 → ∀ (P : Plan) (k : keys.Keys) (s : store.Store) (x : Mem) (r : Usize) (g : Array U8 64#usize)
  (out : alloc.vec.Vec U8), Regular P → 1 ≤ r.val → r.val ≤ rounds P →
    (Keyed k → k.terms = P.terms → Stands P s x → PackedThere P x r.val → out.val.length < 2 ^ 58 → s.stars.val.length < 2 ^ 58 →
      bundle.send_rings k P s r (some g) out ⦃ s' o => bytes o.val = bytes out.val ++ ringBundleBytes k P x r.val (bytes g.val) ∧
        Stands P s' { x with stars := x.stars ++ packedStars P x r.val } ⦄) ∧
    ((bundles k P x r.val (bytes g.val)).length = bundledFirst P r.val ∧
      (ringBundleBytes k P x r.val (bytes g.val)).length = ringBundled P (ringBundles P r.val)) ∧
    (Keyed k → k.terms = P.terms → Stands P s x → PackedThere P x r.val → CoversDraw k r.val (bytes g.val) (bundle P r.val .Residue) →
      CoversDrawS k r.val (bytes g.val) (bundle P r.val .Short) → out.val.length < 2 ^ 58 → bundle.send k P s r (some g) out ⦃ o => bytes o.val = bytes out.val ++ bundles k P x r.val (bytes g.val) ⦄)

end Refine.SeedEngine.Batch
