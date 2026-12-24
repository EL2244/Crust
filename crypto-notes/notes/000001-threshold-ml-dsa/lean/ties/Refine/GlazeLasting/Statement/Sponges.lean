import Rust.GlazeLastingStreams.Funs
import Refine.GlazeLasting.Statement.Arith
import Refine.Glaze.Statement.Calls
/-! # TurboSHAKE256 after a prefix, and streams side by side (sections 1 and 3 of specs/glaze-lasting.md) -/
noncomputable section
namespace Refine.GlazeLasting
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze_lasting Classical
open Common (Bytes)
open Fips204.Keccak
open Mldsa (read st)
open Glaze (Flow Runs Words64 label draws strings stream cshake)
open GlazeJoined (zeros)

/-- The string s spells the label l, which is short and not empty. -/
def Spells (s : Str) (l : String) : Prop := bytes (show Slice U8 from s).val = label l ∧ label l ≠ [] ∧ (label l).length < 2 ^ 10
/-- At most eight parts, each under 2^k bytes. -/
def Parts (k : ℕ) (x : Slice (Slice U8)) : Prop := x.length ≤ 8 ∧ ∀ p ∈ x.val, p.length < 2 ^ k

/-- prefix(x; fields): the label in 32 bytes, the fields, and zeros up to a multiple of 136 bytes. A longer label is cut, and the fields carry no
lengths. No claim says that two prefixes differ. -/
def prefixOf (l : String) (fields : List Bytes) : Bytes :=
  let x := (label l ++ zeros 32).take 32 ++ fields.flatten; x ++ zeros ((136 - x.length % 136) % 136)
/-- T_x(fields; w, s), on the prefix. -/
def turbo (pre : Bytes) (w : ℕ) (s : Bytes) : Flow := turboShake256 0x1F (pre ++ le 8 w ++ s)
/-- KMACXOF256 under a key and a label, on parts as strings. -/
def kmac (key : Bytes) (l : String) (parts : List Bytes) : Flow := kmacXof256 key (strings parts) (label l)
/-- The first n draws modulo Q of a stream. -/
def drawsQ (f : Flow) (n : ℕ) : Option (List ZQ) := (draws (drawQ f) n 0).map (·.1)

/-- The state after the whole blocks of pre. -/
def IsPrefix (p : lanes.Prefix) (pre : Bytes) : Prop := 136 ∣ pre.length ∧ st p = absorbP 136 12 pre
/-- State l of L side by side. -/
def stateAt {L : Usize} (x : Array (Array U64 L) 25#usize) (l : ℕ) : State := Vector.ofFn fun w => (x.val[w.val]!.val[l]!).bv
/-- State l holds block k of the stream f, which takes 12 rounds for each block. -/
def AtBlock {L : Usize} (four : lanes.Sponges L) (l : ℕ) (f : Flow) (k : ℕ) : Prop :=
  ∃ Z, (∀ j, f j = readByte ((keccakP 12)^[j / 136] Z) (j % 136)) ∧ stateAt four.state l = (keccakP 12)^[k] Z
/-- One more permutation of 24 rounds gives the first block of f. -/
def IsStart (s : zq.many.Start) (f : Flow) : Prop := ∀ j, f j = readByte ((keccakP 24)^[j / 136 + 1] (st s)) (j % 136)

/-- **The calls of lanes.rs, but for whole and soak, compute TurboSHAKE256**, in each lane. -/
class Sponges.Laws : Prop where
  bytes : ∀ {s l} (x : Slice (Slice U8)), Spells s l → Parts 28 x → lanes.prefix_bytes s x ⦃ r => bytes r.val = prefixOf l (parts x.val) ⦄
  new : ∀ {s l} (x : Slice (Slice U8)), Spells s l → Parts 28 x → lanes.Prefix.new s x ⦃ r => IsPrefix r (prefixOf l (parts x.val)) ⦄
  word : ∀ (b : Slice U8) (i : Usize), 8 * i.val + 8 ≤ b.length → lanes.word b i ⦃ r => r.val = number (((Rust.bytes b.val).drop (8 * i.val)).take 8) ⦄
  squeeze : ∀ {p pre} (head : U64) (seed : Array U8 32#usize) (out : Slice U8), IsPrefix p pre →
    lanes.Prefix.squeeze p head seed out ⦃ r => r.length = out.length ∧ Rust.bytes r.val = read (turbo pre head.val (Rust.bytes seed.val)) 0 out.length ⦄
  empty : ∀ L, lanes.Sponges.empty L ⦃ _ => True ⦄
  start : ∀ {L p pre} (four : lanes.Sponges L) (heads : Array U64 L) (seeds : Array (Array U64 L) 4#usize), IsPrefix p pre →
    four.start p heads seeds ⦃ r => ∀ l < L.val,
      AtBlock r l (turbo pre heads.val[l]!.val ((List.range 4).flatMap fun w => le 8 (seeds.val[w]!.val[l]!).val)) 0 ⦄
  next : ∀ {L} (four : lanes.Sponges L), four.next ⦃ r => ∀ l < L.val, ∀ f k, AtBlock four l f k → AtBlock r l f (k + 1) ⦄
  words : ∀ {L} {four : lanes.Sponges L} {l f k w}, AtBlock four l f k → w < 17 →
    (four.state.val[w]!.val[l]!).val = number (read f (136 * k + 8 * w) 8)

/-- **The calls of zq/many.rs draw from each stream what it gives alone.** -/
class Many.Laws : Prop where
  plain : ∀ {s l} (first : Slice U8) (x : Slice (Slice U8)), Spells s l → first.length < 2 ^ 24 → Parts 24 x →
    zq.many.Start.new none s first x ⦃ r => IsStart r (stream cshake l (bytes first.val :: parts x.val)) ⦄
  keyed : ∀ {s l} (key : Array U8 32#usize) (first : Slice U8) (x : Slice (Slice U8)), Spells s l → first.length < 2 ^ 24 → Parts 24 x →
    zq.many.Start.new (some key) s first x ⦃ r => IsStart r (kmac (bytes key.val) l (bytes first.val :: parts x.val)) ⦄
  fill : ∀ {fs} (starts : Slice zq.many.Start) (count : Usize) (out : Slice zq.Zq), List.Forall₂ IsStart starts.val fs → starts.length ≤ 4 →
    starts.length * count.val ≤ out.length → Runs (zq.many.fill starts count out) (fs.mapM (drawsQ · count.val)) fun r y =>
      r.length = out.length ∧ AreZ (r.val.take (starts.length * count.val)) y.flatten ∧ (∀ v ∈ y, v.length = count.val) ∧
        r.val.drop (starts.length * count.val) = out.val.drop (starts.length * count.val)

def Sponges.Claim : Prop := Words64 → Sponges.Laws
def Many.Claim : Prop := Words64 → ∀ [Arith.Laws], Many.Laws
end Refine.GlazeLasting
