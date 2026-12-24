import Refine.SeedEngineFirm.Statement.Sweep
import Refine.SeedEngine.Statement.Name
/-! # Tallies and the name of a firm batch

The name of a batch and the algorithm of the tally in section 3 of specs/exact-robust.md. -/
noncomputable section
namespace Refine.SeedEngineFirm
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine Refine.SeedEngine Refine.SeedEngine.Batch Classical Finset
open seed_engine.firm.tally (Birth)
open Common (Bytes)

/-- The bytes of a birth, and the name of its batch. -/
def birthBytes (b : Birth) : Bytes := le 4 b.preparers.val ++ bytes b.held.val ++ bytes b.salts.val ++ bytes b.body.val
def birthName (b : Birth) : Bytes := digest "seed-engine/firm-name" (bytes b.kid.val ++ bytes b.setup.val ++ birthBytes b)
/-- The name of a tally, the commit of j, the root and the note of a lock. -/
def tallyName (g : Bytes) (attempt c : ℕ) : Bytes := digest "seed-engine/firm-tally" (g ++ le 2 attempt ++ le 2 c)
def commitOf (nm g : Bytes) (j : ℕ) (entry : Bytes) : Bytes := digest "seed-engine/firm-commit" (nm ++ g ++ le 1 j ++ entry)
def rootOf (nm g : Bytes) (commits : List Bytes) : Bytes := digest "seed-engine/firm-root" (nm ++ g ++ commits.flatten)
def lockOf (rid : Bytes) (j : ℕ) (s : Bytes) : Bytes := digest "seed-engine/firm-lock" (rid ++ le 1 j ++ s)
/-- One element for each ring, from the start of some bytes. -/
def eachOf : List Ring → Bytes → Option (List Vec)
  | [], _ => some []
  | r :: l, b => (decode r 1 (b.take (ringBytes r 1))).bind fun v => (eachOf l (b.drop (ringBytes r 1))).map (v :: ·)
/-- The elements of an entry, which ends in a salt of 32 bytes. -/
def entryOf (rings : List Ring) (b : Bytes) : Option (List Vec) := if b.length = eachBytes rings + 32 then eachOf rings b else none
/-- The vectors hold one element of each ring. -/
def AreEach (rings : List Ring) (d : alloc.vec.Vec store.Data) (v : List Vec) : Prop :=
  d.val.length = rings.length ∧ v.length = rings.length ∧ ∀ i (h : i < d.val.length), IsVec 2 1 rings[i]! 1 d.val[i] v[i]!
/-- The rings of a tally: K, F, the ring over p and one over 2^n, each at most once. -/
def TallyRings (rings : List Ring) : Prop := ∃ n : Usize, 1 ≤ n.val ∧ n.val ≤ 41 ∧ rings.Nodup ∧ ∀ r ∈ rings, r ∈ [program.Ring.K, .F, .P26, .L n]
/-- The entries sum to zero in each ring. -/
def Cancel (rings : List Ring) (entries : List (List Vec)) : Prop :=
  ∀ i < rings.length, entries.foldl (fun sum e => Vec.add sum e[i]!) (.zero rings[i]! 1) = .zero rings[i]! 1
/-- count whole values from words: 256 / m points are the coefficients of one element of K or of the ring over 2^32. -/
def wholeOf (m : ℕ) (ring : Ring) (count : ℕ) (v : Vec) : Vec :=
  let join {R : Type} [CommRing R] (x : R) (l : List R) := (List.range count).map fun i => ∑ a ∈ range (256 / m), x ^ a * l.getD (256 / m * i + a) 0
  match ring with
  | .K => .k (join gen v.ks)
  | .F => wholeF count (v.qs.map ZMod.val)
  | .P26 => .p26 (pList count (v.ss.map ZMod.val))
  | .L _ => .two 32 (join (genL 32) (v.ls 32))
  | _ => v
/-- The ring and the count of these words. -/
def wordsFor (m : ℕ) (ring : Ring) (count : ℕ) : Ring × ℕ := match ring with
  | .K => (.Bit, 256 / m * count)
  | .F => (.Residue, 11 * count)
  | .P26 => (.Short, 26 * count)
  | .L _ => (.Z 32#usize, 256 / m * count)
  | _ => (ring, count)
/-- Whole elements, each in bytes of its own. Elements over 2^h are cut to the bits of the ring. -/
def wholeBytes (ring : Ring) : Vec → Bytes
  | .k l => l.flatMap kBytes
  | .f l => l.flatMap fBytes
  | .p26 l => l.flatMap fun y => pack 10 (pCoeffs y)
  | v => match ring with
    | .L n => (v.ls n.val).flatMap fun y => pack n.val (coordsL n.val y)
    | _ => []

/-- **Births.** decode returns on all bytes, and undoes encode. -/
def Births : Prop := Words64 →
  (∀ (r : name.Request) (held : Slice U8), r.salts.val.length < 2 ^ 32 → firm.tally.Birth.of r held ⦃ b =>
    b.kid = r.kid ∧ b.setup = r.setup ∧ b.preparers = r.preparers ∧ b.body = r.body ∧
    bytes b.held.val = digest "seed-engine/firm-held" (bytes held.val) ∧
    bytes b.salts.val = digest "seed-engine/firm-salts" (r.salts.val.map (bytes ·.val)).flatten ⦄) ∧
  (∀ b : Birth, b.body.val.length < 2 ^ 60 → firm.tally.Birth.encode b ⦃ r => bytes r.val = birthBytes b ⦄ ∧
    firm.tally.Birth.rid b ⦃ r => bytes r.val = birthName b ⦄) ∧
  ∀ (kid setup : Array U8 64#usize) (x : Slice U8), firm.tally.Birth.decode kid setup x ⦃ r => match r with
    | .Ok b => b.kid = kid ∧ b.setup = setup ∧ birthBytes b = bytes x.val
    | .Err e => e = .Malformed ∧ x.val.length < 132 ⦄

/-- Names, commits, roots and locks. -/
def CommitCalls : Prop := Words64 → firm.tally.JOIN.val = 2 ^ 16 - 1 ∧ ∀ (nm g : Array U8 64#usize) (a c : Usize) (x : Slice U8),
  firm.tally.name g a c ⦃ r => bytes r.val = tallyName (bytes g.val) a.val c.val ⦄ ∧
  firm.tally.commit nm g a x ⦃ r => bytes r.val = commitOf (bytes nm.val) (bytes g.val) a.val (bytes x.val) ⦄ ∧
  firm.tally.lock g a x ⦃ r => bytes r.val = lockOf (bytes g.val) a.val (bytes x.val) ⦄ ∧
  (∀ l : Slice (Array U8 64#usize), l.val.length < 2 ^ 32 →
    firm.tally.root nm g l ⦃ r => bytes r.val = rootOf (bytes nm.val) (bytes g.val) (l.val.map (bytes ·.val)) ⦄) ∧
  ∀ (P : U32) (entries : Slice (alloc.vec.Vec U8)), entries.val.length ≤ (members P.val).card → firm.tally.root_of nm g P entries ⦃ r =>
    bytes r.val = rootOf (bytes nm.val) (bytes g.val)
      (List.zipWith (fun j e => commitOf (bytes nm.val) (bytes g.val) j (bytes e.val)) (listed P.val) entries.val) ⦄

/-- **Entries.** The readers return on all bytes of entries, and cancels tells whether they sum to zero. -/
def EntryCalls : Prop := Words64 → ∀ rings : Slice Ring, (∀ r ∈ rings.val, CheckRing r) → rings.val.length < cap →
  (∀ b : Slice U8, (eachBytes rings.val ≤ b.val.length →
      firm.tally.each rings b ⦃ r => Matches (AreEach rings.val) r (orElse .Malformed (eachOf rings.val (bytes b.val))) ⦄) ∧
    firm.tally.elements rings b ⦃ r => Matches (AreEach rings.val) r (orElse .Malformed (entryOf rings.val (bytes b.val))) ⦄) ∧
  ∀ entries : Slice (alloc.vec.Vec U8), TallyRings rings.val → firm.tally.cancels rings entries ⦃ r =>
    Matches (fun b v => b = true ↔ Cancel rings.val v) r (orElse .Malformed (entries.val.mapM fun e => entryOf rings.val (bytes e.val))) ⦄

/-- **Whole values** from words and in bytes, a point of a bit in K, and planes with zeros after their last lane. -/
def Wholes : Prop := Words64 →
  (∀ t ring (count : Usize) d v, Valid t → count.val < cap → v.There →
    IsVec (degreeOf t) (degreeOf t) (wordsFor (degreeOf t) ring count.val).1 (wordsFor (degreeOf t) ring count.val).2 d v →
    (∀ h l, v = .two h l → h = 32) → firm.tally.whole t ring count d ⦃ r => if ring ∈ [program.Ring.K, .F, .P26] ∨ ∃ n, ring = .L n then
      IsVec (degreeOf t) 1 (widened ring) count.val r (wholeOf (degreeOf t) ring count.val v) else r = d ⦄) ∧
  (∀ (out : alloc.vec.Vec U8) m held ring count d v, out.val.length < 2 ^ 59 → count < cap → CheckRing held → IsVec m 1 held count d v →
    firm.tally.put out d ⦃ r => bytes r.val = bytes out.val ++ wholeBytes .K v ⦄ ∧
    ((∀ n, ring = .L n → 1 ≤ n.val ∧ n.val ≤ 41 ∧ ∀ h l, v = .two h l → n.val ≤ h) →
      firm.tally.put_in out ring d ⦃ r => bytes r.val = bytes out.val ++ wholeBytes ring v ⦄)) ∧
  (∀ m z (n : Usize) (x : Slice U64) w (l : Usize), Degree m → ArePowers m z → n.val = m → x.val.length = m * w → l.val < 64 * w →
    firm.tally.lift z n x l ⦃ r => elK r = lane m w x.val l.val ⦄) ∧
  ∀ m planes (x : alloc.vec.Vec U64) (count : Usize), let w := (count.val + 63) / 64; x.val.length = planes * w →
    firm.cleared x count ⦃ d => IsVec m planes .Bit count.val d (.k ((List.range count.val).map fun i =>
      ∑ c ∈ range planes, bitK (bit x.val (64 * (c * w) + i)) * zeta m ^ c)) ⦄

end Refine.SeedEngineFirm
