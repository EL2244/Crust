import Refine.NunatakCores.Statement.View
import Refine.SeedEngine.Statement.Parts
/-! # The values that a preparer computes in a batch

Section 3 of specs/nunatak-cores.md, with the streams of section 9, on lists. A list of attempts holds 1,280 or 1,536 places for each attempt. -/
noncomputable section
namespace Refine.NunatakCores.Prep
open Aeneas Aeneas.Std Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Batch Classical
open nunatak_cores.profile (Profile)
open nunatak_cores.layout (Origin)
open Common (Bytes)
open Fips204 (Rq ntt intt matrixVectorNTT multiplyNTT addNTT ml65 real modq expandS)
open Refine.Mldsa (used read)

/-! ## Lists of residues -/
/-- The matrix, in transforms. -/
abbrev Mat := Vector (Vector Rq 5) 6
/-- The n polynomials of attempt k, and the places of n polynomials. -/
def polysAt (n : ℕ) (v : List Fq) (k : ℕ) : Vector Rq n := byPlace n fun l => v[256 * n * k + l]!
def flat {n : ℕ} (v : Vector Rq n) : List Fq := (List.range (256 * n)).map (place v)
/-- A v, attempt by attempt. -/
def times (A : Mat) (v : List Fq) : List Fq :=
  (List.range (v.length / 1280)).flatMap fun k => flat ((matrixVectorNTT A ((polysAt 5 v k).map ntt)).map intt)
def plus (a b : List Fq) : List Fq := List.zipWith (· + ·) a b
def minus (a b : List Fq) : List Fq := List.zipWith (· - ·) a b
def scaled (c : Fq) (a : List Fq) : List Fq := a.map (c * ·)
def asQ (a : List ℕ) : List Fq := a.map (↑)
/-- 1 / 8 and 1 / 16 modulo q. -/
def eighth : Fq := Ring.inverse 8
def sixteenth : Fq := Ring.inverse 16
/-- a(1 / X). -/
def conj (a : Rq) : Rq := Vector.ofFn fun i => if i = 0 then a[0] else -a[256 - i.val]!
/-- Minus the transpose of A times w, over 8, attempt by attempt. -/
def transposed (A : Mat) (w : List Fq) : List Fq := (List.range (w.length / 1536)).flatMap fun k =>
  flat (Vector.ofFn fun s : Fin 5 => conj (intt (Vector.ofFn fun i =>
    -eighth * ∑ r : Fin 6, A[r][s][i] * (ntt (conj (polysAt 6 w k)[r]))[i])))
/-- A (g / 8 + c) for an offset c by place. -/
def rounding (A : Mat) (g : List ℕ) (c : ℕ → ℤ) : List Fq := times A (g.mapIdx fun i (x : ℕ) => eighth * x + c (i % 1280))
/-- D or J of all attempts, from the reply to the difference. -/
def differences (p : Profile) (A : Mat) (reply : List Fq) (g : List ℕ) : List ℕ :=
  if p.form = .Coarse then reply.map fun j => j.val * 2 ^ (p.cell_bits.val - p.middle.val - 4)
  else (plus reply (rounding A g fun l => (atNonce p l).centres.1 - G)).mapIdx fun i d =>
    (d + ((γ₂ - (atCore p (i % 1536)).centres.2 : ℤ) : Fq)).val

/-! ## Slots and items -/
/-- The values at the places of slot s, and the same values written back, in items of n places. -/
def toSlot {T : Type} [Inhabited T] (p : Profile) (n s : ℕ) (all : List T) : List T := gathered all n (inSlot p n s)
def fromSlot {T : Type} [Inhabited T] (p : Profile) (n s : ℕ) (part all : List T) : List T := scattered all n (inSlot p n s) part
instance : Inhabited Origin := ⟨.New 0#usize⟩
/-- The origins of the nonces (side 0) or of the blocks (side 1) of all attempts, in order. -/
def originsOf (o : List (List Origin)) (side : ℕ) : List Origin := o.flatMap fun a => if side = 0 then a.take 1 else a.drop 1
/-- The values of the new items of n places, at their attempts. The other values stay. -/
def placed {T : Type} [Inhabited T] (o : List Origin) (n : ℕ) (new old : List T) : List T :=
  old.mapIdx fun i y => match o[i / n]! with
    | .New x => new[x.val * n + i % n]!
    | .Carried _ _ => y
def IsNew : Origin → Bool
  | .New _ => true
  | .Carried _ _ => false

/-! ## Bits -/
/-- A vector of bits as zeros and ones, and bit b of each number as a vector. -/
def digitsOf (v : Vec) : List ℕ := v.ks.map fun y => if y = 1 then 1 else 0
def bitVec (b : ℕ) (l : List ℕ) : Vec := .k (l.map fun a => bitK (a.testBit b))
/-- Adds c 2^e times row e to each number. -/
def weighed (c : ℕ) (rows : List (List ℕ)) (a : List ℕ) : List ℕ :=
  a.mapIdx fun i x => x + (rows.mapIdx fun e row => c * 2 ^ e * row[i]!).sum
/-- The sum of c 2^e times row e, on residues, where row e is the e-th run of count values. -/
def weighedQ (c count : ℕ) (bits : List Fq) : List Fq :=
  (List.range count).map fun i => ∑ e ∈ Finset.range (bits.length / count), (c * 2 ^ e : ℕ) * bits[e * count + i]!
/-- The larger preimage B of ξ, and above its 23 bits those of -ξ. -/
def word (ξ : Fq) : ℕ := min (ξ.val + ξ.val / 1023) (2 ^ 23 - 1) + 2 ^ 23 * ((2 ^ 23 - ξ.val) % 2 ^ 9)
/-- E ξ at the places of a slot, which lie in one run for each line, for items of this many groups. -/
def lineSums (p : Profile) (runs : List (ℕ × ℕ)) (items groups : ℕ) (ξ : List (List Fq)) : List Fq :=
  (List.range items).flatMap fun x => runs.zipIdx.flatMap fun r => (List.range r.1.2).map fun o =>
    ∑ d ∈ Finset.range ξ.length, (((chain p).row r.2)[d]! : Fq) * (ξ[d]!)[x * groups + o]!
/-- A signer has listed attempt k of count as void. -/
def Void (listed : List ℕ) (signers count k : ℕ) : Prop := listed ≠ [] ∧ ∃ s < signers, listed[s * count + k]! = 1

/-! ## Masks -/
/-- The low bits of the first n bytes of a stream, where they lie under W₁. -/
def under (t : Tape) (odd n : ℕ) : List ℕ := ((List.range n).map fun i => (t i).val % 2 ^ Nat.clog 2 odd).filter (· < odd)
/-- The first count of these values, if the stream holds them. -/
def smalls (t : Tape) (odd count : ℕ) : Option (List ℕ) :=
  if h : ∃ n, count ≤ (under t odd n).length then some ((under t odd (Nat.find h)).take count) else none
/-- The number whose bits are entered for v. The last bit has the weight w* = W₁ - 2^(n_v - 1). -/
def entered (odd v : ℕ) : ℕ := let h := 2 ^ (Nat.clog 2 odd - 1); if v < h then v else h + (v - (odd - h))
/-- The stream for a piece of attempt k. -/
def pieceTape (sh : key.Share) (rid : Bytes) (k side : ℕ) : Tape :=
  if sh.group.profile.sealed then
    prf (bytes sh.own.val) "nunatak-cores/sealed-piece" (bytes sh.group.kid.val ++ rid ++ le 1 sh.me.val ++ le 1 k ++ le 1 side)
  else prf (bytes sh.own.val) "nunatak-cores/piece" (rid ++ le 1 k ++ le 1 side)
/-- v under W₁ for a piece of all attempts, for m (side 0) or m' (side 1). -/
def drawPiece (sh : key.Share) (rid : Bytes) (count side odd : ℕ) : Option (List ℕ) :=
  ((List.range count).mapM fun k => smalls (pieceTape sh rid k side) odd (if side = 0 then 1280 else 1536)).map List.flatten
/-- The seed of the masks of attempt k. The sealed form reads no fresh bytes. -/
def maskSeed (sh : key.Share) (rid fresh : Bytes) (k : ℕ) : Bytes :=
  if sh.group.profile.sealed then read (prf (bytes sh.own.val) "nunatak-cores/seed" (bytes sh.group.kid.val ++ rid ++ le 1 sh.me.val ++ le 1 k)) 0 64
  else digest "nunatak-cores/masks" (fresh ++ bytes sh.own.val ++ le 1 sh.me.val ++ rid ++ le 1 k)
/-- m_j and m'_j of the coarse form, unless ExpandS runs out of bytes. -/
def coarseMasks (sh : key.Share) (rid fresh : Bytes) (count : ℕ) : Option (List ℕ × List ℕ) :=
  ((List.range count).mapM fun k => expandS ml65 real used (maskSeed sh rid fresh k)).map fun l =>
    (l.flatMap fun a => (flat (modq a.1)).map ZMod.val, l.flatMap fun a => (flat (modq a.2)).map ZMod.val)

/-! ## Readings -/
/-- The words hold these residues, or these numbers under q. -/
def HoldsQ (v : List U32) (l : List Fq) : Prop := Red v ∧ v.map res = l
def HoldsN (v : List U32) (l : List ℕ) : Prop := Red v ∧ nats v = l
/-- The vectors hold these points, in m planes each. -/
def HoldPlanes (m : ℕ) (v : List (alloc.vec.Vec U64)) (l : List (List K)) : Prop :=
  List.Forall₂ (fun a y => Planes m m y.length a.val y) v l
/-- The values number k of a list of runs of n values. -/
def chunk {α : Type} (l : List α) (n k : ℕ) : List α := (l.drop (n * k)).take n
/-- The number of holder j among the signers. -/
def rankOf (S j : ℕ) : Option ℕ := if S.testBit j then some ((listed S).idxOf j) else none

/-- **The factors are those of the transpose.** For all v, the inner product of the factors with v is minus that of w with A v, over 8. -/
def Transposes : Prop := ∀ (A : Mat) (w v : List Fq), w.length = 1536 → v.length = 1280 →
  dot (transposed A w) v = -eighth * dot w (times A v)

end Refine.NunatakCores.Prep
