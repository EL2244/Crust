import Refine.FrazilRobust.Statement.Commit
import Refine.SeedEngineFirm.Statement.Fit
import Rust.FrazilRobust.Funs.Audit
/-! # The audit: openings, sums and the tests of the coordinator

(A1), (A2) and the paragraph on the coordinator in section 5 of specs/frazil-robust.md. -/
noncomputable section
namespace Refine.FrazilRobust
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group Share)
open seed_engine (Abort)
open seed_engine.keys (Keys Terms)
open Common (Bytes Vec)
open Refine.SeedEngine.Large (P)
open Refine.Mldsa (read)
open Refine.SeedEngineFirm (Lie through)

/-! ## The audited set -/
def setBytes (count : ℕ) (K : List ℕ) : Bytes := le ((count + 7) / 8) (∑ a ∈ K.toFinset, 2 ^ a)
/-- The marked attempts, rising, unless a fill bit is set or more than eight are marked. -/
def setIn (count : ℕ) (b : Bytes) : Option (List ℕ) :=
  ((unpackBits count b).map fun n => (List.range count).filter n.testBit).filter (·.length ≤ 8)
/-- The elements of K in whole runs of 32 bytes. -/
def elementsIn (b : Bytes) : List K := (List.range (b.length / 32)).map fun i => kOf ((b.drop (32 * i)).take 32)

/-! ## Openings -/
/-- What a member opens: the salt, its keys, its centres and its points of μ at 0. -/
structure Shown where
  salt : Bytes
  keys : List K
  (first second mask : List ℕ)
deriving Inhabited
def shownIn (o : audit.Opening) : Shown := ⟨bytes o.salt.val, elsK o.keys.val, nats (o.centres.val[0]!).val, nats (o.centres.val[1]!).val, nats o.mask.val⟩
def Shown.bytes (o : Shown) : Bytes := o.salt ++ o.keys.flatMap kBytes ++ pack 17 o.first ++ pack 16 o.second ++ pack 23 o.mask
/-- All entries lie under m, and there are n. -/
def Bounded (n m : ℕ) (l : List ℕ) : Prop := l.length = n ∧ ∀ x ∈ l, x < m
structure Shown.Fits (p : Profile) (a : Site) (j : ℕ) (o : Shown) : Prop where
  keys : o.salt.length = 32 ∧ o.keys.length = p.t.val
  values : Bounded (a.sent 0 j) (2 ^ 17) o.first ∧ Bounded 1536 (2 ^ 16) o.second ∧ Bounded 1280 q o.mask
def openingSize (p : Profile) (a : Site) (j : ℕ) : ℕ := 32 * (1 + p.t.val) + (a.sent 0 j * 17 + 7) / 8 + 3072 + 3680
def shownOf (p : Profile) (a : Site) (j : ℕ) (b : Bytes) : Option Shown :=
  if h : ∃ o : Shown, o.Fits p a j ∧ o.bytes = b then some h.choose else none

/-! ## Weights and sums -/
/-- 64 rows of weights for each part, 117 elements of F and T (T + 1) / 2 of K. -/
structure Blend where
  (first second : List ℕ)
  mu : List F
  keys : List K
def blendIn (w : audit.Weights) : Blend := ⟨nats (w.x.val[0]!).val, nats (w.x.val[1]!).val, elsF w.mu.val, elsK w.keys.val⟩
/-- count elements of F from place i of a stream on, and the place after them. -/
def manyF (t : Tape) (count i : ℕ) : Option (List F × ℕ) :=
  (manyBelowQ t (11 * count) i).map fun x => ((List.range count).map fun n => fOf ((x.1.drop (11 * n)).take 11), x.2)
/-- The weights for attempt y, from g' and the bytes v. -/
def blend (p : Profile) (last : Bytes) (y : ℕ) (v : Bytes) : Option Blend :=
  let t := oracle "frazil-robust/sums" (le 1 0 ++ last ++ le 2 y ++ v)
  (manyF t 117 370688).map fun x => ⟨split 17 81920 (number (read t 0 174080)), split 16 98304 (number (read t 174080 196608)), x.1,
    elementsIn (read t x.2 (32 * (p.t.val * (p.t.val + 1) / 2)))⟩
/-- Points of the sums: planes of 64 points modulo 2^17 for each part, those of part 1 doubled, and the sums on μ and on keys. -/
structure Totals where
  (first second : List ℕ)
  mu : F
  keys : K
deriving Inhabited
def totalsIn (s : audit.Sums) : Totals := ⟨nats (s.x.val[0]!).val, nats (s.x.val[1]!).val, elF s.mu, elK s.keys⟩
def Totals.part (s : Totals) (a : ℕ) : List ℕ := if a = 0 then s.first else s.second
def Totals.bytes (s : Totals) : Bytes := pack 17 s.first ++ pack 16 (s.second.map (· / 2)) ++ fBytes s.mu ++ kBytes s.keys
def Totals.Fits (m : ℕ) (s : Totals) : Prop := Bounded (64 * m) (2 ^ 17) s.first ∧ Bounded (64 * m) (2 ^ 17) s.second
def totalsSize (p : Profile) : ℕ := 264 * deg p + 64
def totalsOf (m : ℕ) (b : Bytes) : Option Totals :=
  if h : ∃ s : Totals, s.Fits m ∧ (∀ x ∈ s.second, Even x) ∧ s.bytes = b then some h.choose else none
/-- The code holds these sums. -/
def IsTotals (s : audit.Sums) (y : Totals) : Prop := totalsIn s = y ∧ Red s.mu.val

namespace Blend
variable (w : Blend)
/-- The 64 sums on one row x of values of a part, modulo 2^n. -/
def on (n a : ℕ) (x : List ℕ) : List ℕ := (List.range 64).map fun t =>
  (∑ i ∈ Finset.range (places a), (if a = 0 then w.first else w.second)[places a * t + i]! * x[i]!) % 2 ^ n
/-- The sum on residues, eleven to an element, and that on keys. -/
def onMu (x : List ℕ) : F := dot w.mu ((List.range 117).map fun n => fOf ((x.drop (11 * n)).take 11))
def onKeys (x : List K) : K := dot w.keys x
/-- All sums, on m planes x of (x₁, 2 x₂), points of μ at 0 and points of all keys. -/
def sums (m : ℕ) (x μ : List ℕ) (keys : List K) : Totals :=
  let part (a : ℕ) := (List.range m).flatMap fun c => w.on 17 a (x.drop (2816 * c + 1280 * a))
  ⟨part 0, part 1, w.onMu μ, w.onKeys keys⟩
def Fits (p : Profile) : Prop := Bounded 81920 (2 ^ 17) w.first ∧ Bounded 98304 (2 ^ 16) w.second ∧ w.mu.length = 117 ∧
  w.keys.length = p.t.val * (p.t.val + 1) / 2
end Blend
def IsBlend (p : Profile) (w : audit.Weights) (y : Blend) : Prop := blendIn w = y ∧ RedF w.mu.val ∧ y.Fits p

/-! ## The tests -/
/-- count points modulo 2^17 from m planes of coordinates, in the Galois ring and in the check ring. -/
def pointIn (m count : ℕ) (l : List ℕ) (i : ℕ) : GR m 17 := along (genG m 17) m fun c => l[c * count + i]!
def pointsIn (m count : ℕ) (l : List ℕ) : Batch.Vec := .two 17 ((List.range count).map fun i => along (zetaL m 17) m fun c => l[c * count + i]!)
/-- The centres and points that member j has opened meet its points of the sums. -/
def Meets (p : Profile) (a : Site) (w : Blend) (j : ℕ) (o : Shown) (s : Totals) : Prop := w.onMu o.mask = s.mu ∧
  ∀ part < 2, (a.panel part).testBit j →
    w.on (17 - part) part (if part = 0 then o.first else o.second) = a.centres p part j 64 (pointIn (deg p) 64 (s.part part))
/-- The sum on all keys at 0, if the points of the senders S fit. -/
def fittedSum (t : Terms) (S : ℕ) (l : List Totals) : Option K :=
  let y (f : Totals → Batch.Vec) (j : ℕ) := f l[rankIn S j]!; let m := degreeOf t
  if Lie t (.Z 17#usize) 64 S (y (pointsIn m 64 ·.first)) ∧ Lie t (.Z 17#usize) 64 S (y (pointsIn m 64 ·.second)) ∧
    Lie t .F 1 S (y (.f [·.mu])) ∧ Lie t .K 1 S (y (.k [·.keys])) then
    some ((through t .K 1 S (y (.k [·.keys])) (SeedEngineFirm.slotAt t 0)).ks.getD 0 0) else none
/-- The claim of the member with rank r on its key with the member of rank l. -/
def claimOn (o : List Shown) (r l : ℕ) : K := o[r]!.keys[if l < r then l + 1 else l]!
/-- All keys by the claims of the members, unless two ends differ. -/
def claimedKeys (o : List Shown) : Option (List K) := let pairs := pairsOf (List.range o.length)
  if ∀ e ∈ pairs, claimOn o e.1 e.2 = claimOn o e.2 e.1 then some (o.map (·.keys[0]!) ++ pairs.map fun e => claimOn o e.1 e.2) else none
/-- The members whose claims differ from these keys. -/
def falseClaims (a : Site) (o : List Shown) (keys : List K) : ℕ := setOf (((rising a.members).zip o).filterMap fun x =>
  if x.2.keys = (a.keysOf x.1).map fun w => keys[a.keys.idxOf w]! then none else some x.1)

/-! ## Claims -/
/-- **The audited set.** take_set returns on all bytes. -/
def Sets : Prop := Words64 → audit.MOST.val = 8 ∧ ∀ count : Usize, count.val ≤ 128 → audit.set_bytes count ⦃ r => r.val = (count.val + 7) / 8 ⦄ ∧
  (∀ b : Slice U8, audit.take_set count b ⦃ r => Matches (nats ·.val = ·) r (orElse .Malformed (setIn count.val (bytes b.val))) ⦄ ∧
    audit.elements b ⦃ r => elsK r.val = elementsIn (bytes b.val) ⦄) ∧
  (∀ K : Slice Usize, (∀ y, audit.has K y ⦃ r => (r = true ↔ y ∈ K.val) ⦄) ∧
    ((∀ y ∈ K.val, y.val < count.val) → audit.put_set count K ⦃ r => bytes r.val = setBytes count.val (nats K.val) ⦄)) ∧
  ∀ K : List ℕ, K.Pairwise (· < ·) → K.length ≤ 8 → (∀ y ∈ K, y < count.val) → setIn count.val (setBytes count.val K) = some K

/-- **Openings.** take returns on all bytes, which fix the opening. -/
def Openings : Prop := Words64 → ∀ p a (j : Usize), Robust p → j.val < 32 → let x := siteIn a
  audit.Opening.bytes p a j ⦃ r => r.val = openingSize p x j.val ⦄ ∧
  (∀ b : Slice U8, audit.Opening.take p a j b ⦃ r => Matches (shownIn · = ·) r (orElse .Malformed (shownOf p x j.val (bytes b.val))) ⦄) ∧
  (∀ o : Shown, o.Fits p x j.val → o.bytes.length = openingSize p x j.val ∧ shownOf p x j.val o.bytes = some o) ∧
  ∀ o (out : alloc.vec.Vec U8), (shownIn o).Fits p x j.val → out.val.length < 2 ^ 50 →
    audit.Opening.put o out ⦃ r => bytes r.val = bytes out.val ++ (shownIn o).bytes ⦄

/-- **Weights and sums.** -/
def Blends : Prop := Words64 → ∀ p, Robust p →
  (∀ (last : Digest) (y : Usize) (v : Slice U8) w, blend p (bytes last.val) y.val (bytes v.val) = some w → audit.Weights.new p last y v ⦃ r => IsBlend p r w ⦄) ∧
  ∀ w y, IsBlend p w y → ∀ keys : Slice seed_engine.k.K, keys.val.length = y.keys.length →
    audit.Weights.on_keys w keys ⦃ r => elK r = y.onKeys (elsK keys.val) ⦄ ∧
    ∀ (x : Slice U64) (μ : Slice U32) m, m ≤ 8 → x.val.length = m * 2816 → Sized 1280 q μ.val →
      audit.Weights.sums w x μ keys ⦃ r => let s := y.sums m (nats x.val) (nats μ.val) (elsK keys.val); IsTotals r s ∧ s.Fits m ⦄

/-- **Sums in bytes.** take returns on all bytes, which fix the sums. put halves the points of part 1. -/
def Answers : Prop := Words64 → ∀ p, Robust p → audit.Sums.bytes p ⦃ r => r.val = totalsSize p ⦄ ∧
  (∀ b : Slice U8, audit.Sums.take p b ⦃ r => Matches IsTotals r (orElse .Malformed (totalsOf (deg p) (bytes b.val))) ⦄) ∧
  (∀ s : Totals, s.Fits (deg p) → s.bytes.length = totalsSize p ∧ ((∀ x ∈ s.second, Even x) → totalsOf (deg p) s.bytes = some s)) ∧
  ∀ s y (out : alloc.vec.Vec U8), IsTotals s y → y.Fits (deg p) → out.val.length < 2 ^ 50 →
    audit.Sums.put s out ⦃ r => bytes r.val = bytes out.val ++ y.bytes ⦄

/-- **The tests of the coordinator.** -/
def Tests : Prop := Words64 → ∀ p, Robust p →
  (∀ t (S : U32) (l : Slice audit.Sums) y, Valid t → Serves t p → S.val < 2 ^ p.n.val → S.val ≠ 0 → List.Forall₂ IsTotals l.val y →
    y.length = card S.val → (∀ s ∈ y, s.Fits (deg p)) → audit.fitted t S l ⦃ r => r.map elK = fittedSum t S.val y ⦄) ∧
  (∀ o : Slice audit.Opening, 0 < o.val.length → o.val.length ≤ 32 → (∀ x ∈ o.val, x.keys.val.length = o.val.length) →
    audit.claimed o ⦃ r => r.map (elsK ·.val) = claimedKeys (o.val.map shownIn) ⦄) ∧
  ∀ a, (siteIn a).Fits p →
    (∀ w y (j : Usize) o s z, IsBlend p w y → j.val < p.n.val → (shownIn o).Fits p (siteIn a) j.val → IsTotals s z → z.Fits (deg p) →
      (siteIn a).members.testBit j.val → audit.meets p (a, w) j o s ⦃ r => (r = true ↔ Meets p (siteIn a) y j.val (shownIn o) z) ⦄) ∧
    ∀ (o : Slice audit.Opening) (keys : Slice seed_engine.k.K), o.val.length = p.t.val → (∀ x ∈ o.val, x.keys.val.length = p.t.val) →
      keys.val.length = p.t.val * (p.t.val + 1) / 2 → audit.false_keys a o keys ⦃ r => r.val = falseClaims (siteIn a) (o.val.map shownIn) (elsK keys.val) ⦄

end Refine.FrazilRobust
