import Refine.Glaze.Statement.Parts.Ranges
import Refine.GlazeProof.Statement.Sound
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
/-! # The rotation, as integer programs (section 4 of specs/glaze.md) -/
noncomputable section
namespace Refine.Glaze
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze Classical Finset
open Common (Bytes)
open Mldsa (read)

/-- The place after n tries from place i on. -/
def tried {α : Type} (try' : ℕ → Option (α × ℕ)) : ℕ → ℕ → Option ℕ
  | 0, i => some i
  | n + 1, i => (tried try' n i >>= try').map (·.2)
/-- The first try that is kept, with the place after it. It is none if no try is kept, or an earlier try does not end. -/
def retry {α : Type} (try' : ℕ → Option (α × ℕ)) (keep : α → Prop) (i : ℕ) : Option (α × ℕ) :=
  if h : ∃ n, ∃ x ∈ tried try' n i >>= try', keep x.1 then tried try' (Nat.find h) i >>= try' else none

namespace Rotation

/-! ## Normal values, with 48 bits after the point -/

def mul (a b : ℤ) : ℤ := roundedUp (a * b) 48
/-- ln(x / 2^64). -/
def lnf (x : ℕ) : ℤ :=
  let e := Nat.log 2 x
  let m : ℤ := x * 2 ^ 48 / 2 ^ e
  let t := (m - 2 ^ 48) * 2 ^ 48 / (m + 2 ^ 48)
  let s := (List.range 16).foldl (fun (p : ℤ × ℤ) (i : ℕ) => (p.1 + p.2.tdiv (2 * i + 1), mul p.2 (mul t t))) (0, t)
  2 * s.1 + (e - 64) * 195103586505167
/-- One more term of the series of cos and of sin: the sums c and s, and the last terms. -/
def terms (a2 : ℤ) (p : ℤ × ℤ × ℤ × ℤ) (j : ℕ) : ℤ × ℤ × ℤ × ℤ :=
  let tc := (-mul p.2.2.1 a2).tdiv ((2 * j - 1) * (2 * j))
  let ts := (-mul p.2.2.2 a2).tdiv (2 * j * (2 * j + 1))
  (p.1 + tc, p.2.1 + ts, tc, ts)
/-- cos and sin of 2 pi v / 2^48. -/
def cossin (v : ℕ) : ℤ × ℤ :=
  let o := v / 2 ^ 45
  let w : ℤ := if o % 2 = 1 then 2 ^ 45 - v % 2 ^ 45 else v % 2 ^ 45
  let a := mul w 1768559438007110
  let p := (List.range' 1 8).foldl (terms (mul a a)) (2 ^ 48, a, 2 ^ 48, a)
  let (c, s) := if o % 2 = 1 then (p.2.1, p.1) else (p.1, p.2.1)
  match o / 2 with
  | 0 => (c, s)
  | 1 => (-s, c)
  | 2 => (-c, -s)
  | _ => (s, -c)
/-- The method of Box and Muller on two words. -/
def box (x y : ℕ) : ℤ × ℤ :=
  let r : ℤ := Nat.sqrt ((-2 * lnf (x + 1)).toNat * 2 ^ 48)
  let p := cossin (y / 2 ^ 16)
  (mul r p.1, mul r p.2)
/-- Two words at a time, until the first is at least 2^28. -/
def pair : Flow → ℕ → Option ((ℤ × ℤ) × ℕ) := firstKept 16 fun b =>
  if 2 ^ 28 ≤ number (b.take 8) then some (box (number (b.take 8)) (number (b.drop 8))) else none

/-! ## Expand -/

/-- The first m values of pairs, with 28 bits after the point. -/
def entries (m : ℕ) (f : Flow) (i : ℕ) : Option (List ℤ × ℕ) :=
  (draws (pair f) ((m + 1) / 2) i).map fun p => (((p.1.flatMap fun g => [g.1, g.2]).map (roundedUp · 20)).take m, p.2)
/-- The vector of a reflection on m coordinates, and its sign. -/
def reflection (m : ℕ) (f : Flow) (i : ℕ) : Option ((List ℤ × ℤ) × ℕ) :=
  (retry (entries m f) (fun x => m * 2 ^ 56 ≤ 4 * sq x) i).map fun (x, j) =>
    let s : ℤ := if 0 ≤ x[0]! then 1 else -1
    let r : ℤ := (Nat.sqrt (4 * sq x).toNat + 1) / 2
    ((x.set 0 (x[0]! + s * r), s), j)
def expand (H : Hash) (seed : Bytes) (party attempt : ℕ) : Option Rot :=
  let parts := [seed, eight party, eight attempt]
  let f := stream H "glaze/rotation" parts
  ((List.range 257).foldlM (fun (p : List (List ℤ × ℤ) × ℕ) t =>
    (reflection (257 - t) f p.2).map fun x => (p.1 ++ [x.1], x.2)) ([], 0)).map fun p =>
      ⟨p.1.map (·.1), p.1.map (sq ·.1), p.1.map (·.2), parts.flatMap fun b => eight b.length ++ b⟩

/-! ## The rotation in fixed point -/

/-- The reflection in v on the coordinates from t on. Its coefficient takes s more bits and is cut toward zero, and each entry
is rounded once. -/
def reflect (s : ℕ) (v : List ℤ) (t : ℕ) (z : ℕ → ℤ) : ℕ → ℤ :=
  let a := (2 * (∑ i ∈ range v.length, v[i]! * z (t + i)) * 2 ^ s).tdiv (sq v)
  fun i => if t ≤ i then z i - roundedUp (a * v[i - t]!) s else z i
/-- O y in fixed point. -/
def apply (r : Rot) (y : List ℤ) : List ℤ :=
  (List.range 257).map ((List.range 257).foldr (fun t => reflect 40 r.vectors[t]! t) fun i => y[i]! * -r.signs[i]!)
/-- The vectors over 2^3, rounded. -/
def coarse (r : Rot) : List (List ℤ) := r.vectors.map (·.map (roundedUp · 3))
/-- Column j with 40 bits after the point. -/
def column (r : Rot) (j : ℕ) : ℕ → ℤ :=
  (List.range (j + 1)).foldr (fun t => reflect 20 (coarse r)[t]! t) fun i => if i = j then -r.signs[j]! * 2 ^ 40 else 0
/-- The rounded matrix, row by row. Its last rounding is dithered. -/
def matrix (H : Hash) (r : Rot) : List ℤ :=
  let f := stream H "glaze/rotation-round" [r.tag]
  (List.range (257 * 257)).map fun n => (column r (n % 257) (n / 257) + (number (read f (4 * n) 4) % 2 ^ 26 : ℕ)) / 2 ^ 26

/-! ## The exact rotation -/

abbrev Space := EuclideanSpace ℝ (Fin 257)
/-- The first 257 values. -/
def vec (z : ℕ → ℤ) : Space := WithLp.toLp 2 fun i => z i
/-- The reflection in v on the coordinates from t on. -/
def mirror (t : ℕ) (v : List ℤ) : Space ≃ₗᵢ[ℝ] Space := (ℝ ∙ vec fun i => if t ≤ i then v[i - t]! else 0)ᗮ.reflection
/-- diag(-s_0, …, -s_256). -/
def flip (signs : List ℤ) : Space ≃ₗᵢ[ℝ] Space :=
  .piLpCongrRight 2 fun i => if signs[i.val]! = 1 then .neg ℝ else .refl ℝ ℝ
/-- H_0 H_1 … H_256 diag(-s_0, …, -s_256). By its type it keeps lengths. -/
def exact (vectors : List (List ℤ)) (signs : List ℤ) : Space ≃ₗᵢ[ℝ] Space :=
  ((List.range 257).map fun t => mirror t vectors[t]!).prod * flip signs
end Rotation

open Rotation in
/-- **expand** computes Expand on each seed, never panics, and gives a rotation in range. -/
def Expands : Prop := Words64 → ∀ (s : Slice U8) (i k : Usize), s.length = 64 →
  Runs (rotation.Rotation.expand s i k) (expand cshake (bytes s.val) i.val k.val) fun r y => rotOf r = y ∧ ranges.rotation y
open Rotation in
/-- **apply** returns on each rotation in range and each vector of length at most 2^84, in units of its last bit. It is within
1,410 such units of the exact rotation. -/
def Applies : Prop := ∀ r (y : Slice I128), ranges.rotation (rotOf r) → y.length = 257 → sq (ints y.val) ≤ 2 ^ 168 →
  rotation.Rotation.apply r y ⦃ v => ints v.val = apply (rotOf r) (ints y.val) ∧
    ‖vec ((ints v.val)[·]!) - exact (rotOf r).vectors (rotOf r).signs (vec ((ints y.val)[·]!))‖ ≤ 1410 ⦄
open Rotation in
/-- **rounded** returns the matrix on each rotation in range. Each entry is within 1.07 of 2^14 times that of the exact
rotation in the coarse vectors. -/
def Rounds : Prop := Words64 → ∀ r, ranges.rotation (rotOf r) → rotation.Rotation.rounded r ⦃ v =>
  ints v.val = matrix cshake (rotOf r) ∧ ∀ i j : Fin 257, |((ints v.val)[257 * i.val + j.val]! : ℝ) -
    2 ^ 14 * exact (coarse (rotOf r)) (rotOf r).signs (EuclideanSpace.single j 1) i| ≤ 107 / 100 ⦄
/-- **The matrix meets the premise of the relation.** On each rotation in range and each stream of the dither, it stretches
no vector by more than 1.02 * 2^14. So a statement with this matrix and ends of shells of 32 bits is Bounded. -/
def Stretches : Prop := ∀ H r (s : Input), ranges.rotation r → s.rotation = Rotation.matrix H r →
  (∀ x ∈ s.low ++ s.high, x < 2 ^ 32) → Argument.Bounded s

end Refine.Glaze
