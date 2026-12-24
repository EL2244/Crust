import Rust.GlazeSamplesInner.Funs
import Refine.GlazeSamples.Statement.Vector
import Refine.GlazeSamples.Statement.Tags
/-! # Inner products with the public vectors, and tags and keys on them (sections 2 and 3 of specs/glaze-lasting-samples.md)

A part is a first place and a count. Vector c of a list in a row has its entry i at 256 rank c + i. -/
noncomputable section
namespace Refine.GlazeSamples.Inner
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze_lasting_samples Classical Finset
open Common (Bytes)
open Glaze (F Runs Words64)
open GlazeJoined (zeros)
open GlazeLasting (DrawsIs Spells prefixOf turbo)
open _root_.Refine.GlazeSamples.Tags (Holds IsTable Smalls counter counters joinK key tag)

/-! ## The text -/

def places (parts : List (ℕ × ℕ)) : List ℕ := parts.flatMap fun p => List.range' p.1 p.2
/-- The number n serves a place of one of the parts, or the first place of an empty part if 256 does not divide this place. -/
def Serves (parts : List (ℕ × ℕ)) (n : ℕ) : Prop := ∃ p ∈ parts, p.1 / 256 ≤ n ∧ n < (p.1 + p.2 + 255) / 256
/-- va under the number n, for the fields of a label. -/
def vector (fields : List Bytes) (n rank : ℕ) : Option (List ℕ) :=
  ((List.range rank).mapM fun u => Vector.entry (turbo (prefixOf "glaze-samples/vector" fields) (n + 2 ^ 32 * u) (zeros 32))).map List.flatten
/-- va by number. It has no value just if a stream that serves the parts holds too few numbers. -/
def «public» (fields : List Bytes) (rank : ℕ) (parts : List (ℕ × ℕ)) : Option (ℕ → List ℕ) :=
  if ∀ n, Serves parts n → (vector fields n rank).isSome then some fun n => (vector fields n rank).getD [] else none
/-- [x] at a place: the coefficient of the sum over u of va_u x_u in Z[X]/(X^256 + 1), modulo Q2. -/
def value (V : ℕ → List ℕ) (rank : ℕ) (x : ℕ → ℤ) (place : ℕ) : ℤ := let t := place % 256
  (∑ u ∈ range rank, ∑ s ∈ range 256, ((V (place / 256))[256 * u + s]! : ℤ) * if s ≤ t then x (256 * u + (t - s)) else -x (256 * u + (256 + t - s))) % Q2
/-- Value c n + v of a table on the n places: [x] of vector c at place number v. -/
def table (V : ℕ → List ℕ) (rank : ℕ) (parts : List (ℕ × ℕ)) (x : ℕ → ℤ) (i : ℕ) : ℤ := let n := (places parts).length
  value V rank (fun j => x (256 * rank * (i / n) + j)) (places parts)[i % n]!
/-- The numbers [lt] + dt toward verifier h. -/
def dithered [moulin_core.Ext] (V : ℕ → List ℕ) (rank : ℕ) (parts : List (ℕ × ℕ)) (x : ℕ → ℤ) (draws : Bytes) (title : String) (h i : ℕ) : ℤ :=
  let n := (places parts).length
  table V rank parts x i + (GlazeLasting.Draws.chain draws title (20 * h + i / n) 11 (305 * 10 ^ 6) n)[i % n]!

/-! ## The calls -/

def spans (x : List inner.Part) : List (ℕ × ℕ) := x.map fun p => (p.first.val, p.count.val)
/-- At most 1,024 parts and 2^20 places, below the place 2^39. -/
def Small (parts : List (ℕ × ℕ)) : Prop := parts.length ≤ 2 ^ 10 ∧ (places parts).length ≤ 2 ^ 20 ∧ ∀ p ∈ parts, p.1 + p.2 ≤ 2 ^ 39
/-- Each place of the parts has its number among those that serve held. -/
def Within (held parts : List (ℕ × ℕ)) : Prop := Small parts ∧ ∀ v ∈ places parts, Serves held (v / 256)
/-- m vectors in a row, with entries of size 2^24 at most. -/
def Short (l : List I32) (rank m : ℕ) (x : ℕ → ℤ) : Prop := Holds (·.val = ·) l (256 * rank * m) x ∧ m ≤ 2 ^ 10 ∧ ∀ i < 256 * rank * m, |x i| ≤ 2 ^ 24
/-- The value serves the parts held: on it, inner gives [x] under V at each list of places within them. -/
def IsPublic (v : inner.Vectors) (rank : ℕ) (held : List (ℕ × ℕ)) (V : ℕ → List ℕ) : Prop := (v.all.first.val, v.all.count.val) = held[0]! ∧
  ∀ (parts : Slice inner.Part) (xs : Slice I32) m x, Within held (spans parts.val) → Short xs.val rank m x →
    inner.inner v parts xs ⦃ r => Tags.Bigs r.val (m * (places (spans parts.val)).length) (table V rank (spans parts.val) x) ⦄

/-- **Vectors and inner products**, at ranks 1 to 39. The vectors are made without end just where a stream holds too few numbers. -/
class Laws : Prop where
  several : ∀ (label : inner.Label) (rank : Usize) (parts : Slice inner.Part), 1 ≤ rank.val → rank.val ≤ 39 → parts.val ≠ [] → Small (spans parts.val) →
    Runs (inner.Vectors.over label rank parts) («public» (Vector.fields label) rank.val (spans parts.val)) fun v V => IsPublic v rank.val (spans parts.val) V
  new : ∀ (label : inner.Label) (rank first count : Usize), 1 ≤ rank.val → rank.val ≤ 39 → Small [(first.val, count.val)] →
    Runs (inner.Vectors.new label rank first count) («public» (Vector.fields label) rank.val [(first.val, count.val)]) fun v V =>
      IsPublic v rank.val [(first.val, count.val)] V
  all : ∀ {v rank held V}, IsPublic v rank held V → inner.Vectors.impl.all v ⦃ p => (p.first.val, p.count.val) = held[0]! ⦄
/-- **Dithers, tags, keys and the joined digit over K.** Chains read SHAKE256, an outside call. -/
class Columns [Ext] : Prop where
  dithered : ∀ {v rank held V x d draws s title} (long : Slice I32) (parts : Slice inner.Part) (h : Usize), IsPublic v rank held V → Within held (spans parts.val) →
    Short long.val rank 20 x → DrawsIs d draws → Spells s title → h.val ≤ 2 ^ 20 → let n := (places (spans parts.val)).length
    samples.dithered long v parts d s h ⦃ r => Tags.Bigs r.val (20 * n) (dithered V rank (spans parts.val) x draws title h.val) ∧
      ∀ i < 20 * n, |dithered V rank (spans parts.val) x draws title h.val i| < 2 ^ 177 ⦄
  tags : ∀ {M} (I : wide.Modulus M) k Is [Tags.Laws I k Is] {v rank held V x d draws s title rs} (long : Slice I32) (parts : Slice inner.Part) (rests : Slice _)
    (h : Usize), IsPublic v rank held V → Within held (spans parts.val) → Short long.val rank 20 x → DrawsIs d draws → Spells s title → h.val ≤ 2 ^ 20 →
    let n := (places (spans parts.val)).length; let y := Inner.dithered V rank (spans parts.val) x draws title h.val
    Tags.Bigs rests.val n rs → (∀ i < n, |rs i| < 2 ^ 150) → samples.tags I long v parts rests d s h ⦃ r => nats r.1.val = counters k n y rs ∧
      IsTable Is r.2 n fun i => tag k (y i) (counter k n (fun j => y (i / n * n + j)) rs (i % n / 28)) ⦄
  keys : ∀ {M} (I : wide.Modulus M) k Is [Tags.Laws I k Is] {v rank held V x dg sm} (digits long : Slice I32) (parts : Slice inner.Part) (sent : Slice _)
    (t : samples.Counters), IsPublic v rank held V → Within held (spans parts.val) → Short long.val rank 20 x → Smalls digits.val dg 2048 →
    let n := (places (spans parts.val)).length
    Tags.Bigs sent.val n sm → (∀ i < n, 0 ≤ sm i ∧ sm i < 2 ^ k.bits) → t.val.length = 20 * ((n + 27) / 28) → samples.keys I digits long v parts sent t ⦃ r =>
      IsTable Is r n fun i => key k (dg (i / n)) (sm (i % n)) (table V rank (spans parts.val) x i) (nats t.val)[(n + 27) / 28 * (i / n) + i % n / 28]! ⦄
  digit_k : ∀ {dg} (g : Slice I32), Smalls g.val dg (2 ^ 31) → samples.digit_k g ⦃ r => IsK r (joinK fun c => dg c) ⦄

def Claim : Prop := Words64 → ∀ [Wide.Laws] [Vector.Laws], Laws
def Columns.Claim : Prop := ∀ [Ext], Words64 → ∀ [Wide.Laws] [GlazeLasting.Streams.Wide], Columns

end Refine.GlazeSamples.Inner
