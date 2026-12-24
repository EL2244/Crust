import NistP.Field.Defs

/-!
# Products with fewer multiplications: executable definitions (Lean core only)

`V` is the type of factors and `P` that of sums of products, as in `NistP.Field.Defs`.
-/
namespace NistP.Limbs

variable {V P : Type} [Add V] [Sub V] [HMul Int V V] [HMul V V P] [Add P] [Sub P] [OfNat P 0] [HMul Int P P]

/-- Row `k` of a Toeplitz matrix with diagonals `T` and `m` columns, times the vector `x`. -/
def toep (T : Int → V) (m : Nat) (x : Nat → V) (k : Int) : P :=
  sumTo m fun j => T (k - j) * x j

/-- The diagonals of multiplication by `b` in `ℤ[t]/(t^L - c)`: `b`, and `c b` above the diagonal. -/
def wrapDiag (c : Int) (L : Nat) (b : Nat → V) (d : Int) : V :=
  if 0 ≤ d then b d.toNat else c * b (d + L).toNat

/-- A Toeplitz product with `3 n` columns by six block products of `n` columns for nine. Row `r` of
block `I`. The differences are taken on the vector's side, the sums on the matrix's. -/
def toep3 (T : Int → V) (n : Nat) (x : Nat → V) (I : Nat) (r : Int) : P :=
  let S := fun d => T (d - n) + T d + T (d + n)
  let A := toep (fun d => T (d - n)) n (fun j => x (n + j) - x (2 * n + j)) r
  let B := toep T n (fun j => x j - x (2 * n + j)) r
  let C := toep (fun d => T (d + n)) n (fun j => x j - x (n + j)) r
  match I with
  | 0 => toep (fun d => S (d - n)) n (fun j => x (2 * n + j)) r + A + B
  | 1 => toep S n (fun j => x (n + j)) r - A + C
  | _ => toep (fun d => S (d + n)) n x r - B - C

/-- `toep3` with another routine `blk` for row `r` of the six block products. -/
def toep3By (blk : (Int → V) → (Nat → V) → P) (T : Int → V) (n : Nat) (x : Nat → V)
    (I : Nat) : P :=
  let S := fun d => T (d - n) + T d + T (d + n)
  let A := blk (fun d => T (d - n)) (fun j => x (n + j) - x (2 * n + j))
  let B := blk T (fun j => x j - x (2 * n + j))
  let C := blk (fun d => T (d + n)) (fun j => x j - x (n + j))
  match I with
  | 0 => blk (fun d => S (d - n)) (fun j => x (2 * n + j)) + A + B
  | 1 => blk S (fun j => x (n + j)) - A + C
  | _ => blk (fun d => S (d + n)) x - B - C

/-- The transposed form: sums on the vector's side, differences on the matrix's. -/
def toep3' (T : Int → V) (n : Nat) (x : Nat → V) (I : Nat) (r : Int) : P :=
  let A := toep (fun d => T (d - n)) n (fun j => x (n + j) + x (2 * n + j)) r
  let B := toep T n (fun j => x j + x (2 * n + j)) r
  let C := toep (fun d => T (d + n)) n (fun j => x j + x (n + j)) r
  match I with
  | 0 => toep (fun d => T (d - 2 * n) - T (d - n) - T d) n (fun j => x (2 * n + j)) r + A + B
  | 1 => toep (fun d => T d - T (d - n) - T (d + n)) n (fun j => x (n + j)) r + A + C
  | _ => toep (fun d => T (d + 2 * n) - T (d + n) - T d) n x r + B + C

/-- A Toeplitz product with `2 n` columns by three block products for four. -/
def toep2 (T : Int → V) (n : Nat) (x : Nat → V) (I : Nat) (r : Int) : P :=
  let M := toep T n (fun j => x j + x (n + j)) r
  match I with
  | 0 => M + toep (fun d => T (d - n) - T d) n (fun j => x (n + j)) r
  | _ => M - toep (fun d => T d - T (d + n)) n x r

/-- The same with differences on the vector's side and sums on the matrix's. -/
def toep2' (T : Int → V) (n : Nat) (x : Nat → V) (I : Nat) (r : Int) : P :=
  let M := toep T n (fun j => x j - x (n + j)) r
  match I with
  | 0 => toep (fun d => T (d - n) + T d) n (fun j => x (n + j)) r + M
  | _ => toep (fun d => T d + T (d + n)) n x r - M

/-- `toep2'` with another routine `blk` for row `r` of the three block products. -/
def toep2By' (blk : (Int → V) → (Nat → V) → P) (T : Int → V) (n : Nat) (x : Nat → V) (I : Nat) : P :=
  let M := blk T (fun j => x j - x (n + j))
  match I with
  | 0 => blk (fun d => T (d - n) + T d) (fun j => x (n + j)) + M
  | _ => blk (fun d => T d + T (d + n)) x - M

/-- Column `k` of nine limbs in `ℤ[t]/(t^9 - c)` by a three-way cut of three-way cuts. -/
def cuts33 (c : Int) (a b : Nat → V) (k : Nat) : P :=
  toep3By (fun (T : Int → V) x => toep3 T 1 x (k % 3) 0) (wrapDiag c 9 b) 3 a (k / 3)

/-- Column `k` of twelve limbs in `ℤ[t]/(t^12 - c)` by a three-way cut of two-way cuts. -/
def cuts32 (c : Int) (a b : Nat → V) (k : Nat) : P :=
  toep3By (fun (T : Int → V) x => toep2 T 2 x (k % 4 / 2) (k % 4 % 2 : Nat)) (wrapDiag c 12 b) 4 a (k / 4)

/-- A vector of `m` limbs, and `z` (zero) above them. -/
def padTo (m : Nat) (z : V) (x : Nat → V) (j : Nat) : V := if j < m then x j else z

/-- Column `k` of the product of eleven limbs in `ℤ[t]/(t^11 - 2)` with one cut, 6 + 5; `z` is zero. -/
def oneCut (z : V) (a b : Nat → V) (k : Nat) : P :=
  toep2' (wrapDiag 2 11 b) 6 (padTo 11 z a) (k / 6) (k % 6 : Nat)

/-- The same with two cuts: 6 + 5, then 3 + 3 and 3 + 2. -/
def twoCuts (z : V) (a b : Nat → V) (k : Nat) : P :=
  toep2By' (fun (T : Int → V) x => toep2' T 3 x (k % 6 / 3) (k % 3 : Nat)) (wrapDiag 2 11 b) 6 (padTo 11 z a) (k / 6)

/-- The symmetric product: `L` products `a i b i` and one product of differences for each pair. -/
def symMul (N L : Nat) (a b : Nat → V) (k : Nat) : P :=
  sumTo L fun i =>
    let j := (k + L - i) % L
    if i < j then mixWrap N L i j * (a i * b i + a j * b j - (a i - a j) * (b i - b j))
    else if i = j then mixWrap N L i i * (a i * b i) else 0

/-- The square with each cross product once. -/
def mixSqr (N L : Nat) (a : Nat → V) (k : Nat) : P :=
  sumTo L fun i =>
    let j := (k + L - i) % L
    if i < j then mixWrap N L i j * ((2 : Int) * a i * a j)
    else if i = j then mixWrap N L i i * (a i * a i) else 0

/-- The square in `ℤ[t]/(t^L - c)` with each cross product once: `L (L + 1) / 2` products. -/
def wrapSqr (c : Int) (L : Nat) (a : Nat → V) (k : Nat) : P :=
  sumTo L fun i =>
    let j := (k + L - i) % L
    let w : Int := if i ≤ k then 1 else c
    if i < j then w * ((2 : Int) * a i * a j) else if i = j then w * (a i * a i) else 0

/-- A square of `2 n` limbs in `ℤ[t]/(t^(2n) - c)` by three squares of `n` limbs: of the even limbs,
of the odd limbs and of their sums. -/
def evenOddSqr (c : Int) (n : Nat) (a : Nat → V) (k : Nat) : P :=
  let e := fun i => a (2 * i)
  let o := fun i => a (2 * i + 1)
  let s := fun i => e i + o i
  let E := wrapSqr c n e
  let O := wrapSqr c n o
  let i := k / 2
  if k % 2 = 0 then E i + (if i = 0 then c * O (n - 1) else O (i - 1))
  else wrapSqr c n s i - E i - O i

/-- Columns of a product of `2 n` limbs by Karatsuba's three products of `n` limbs; `σ = 1` is the
form with sums, `σ = -1` that with differences. -/
def karaMul (σ : Int) (n : Nat) (a b : Nat → V) (k : Nat) : P :=
  let lo := schoolMul n a b
  let hi := schoolMul n (fun i => a (n + i)) (fun i => b (n + i))
  let mid := schoolMul n (fun i => a i + σ * a (n + i)) (fun i => b i + σ * b (n + i))
  lo k + (if n ≤ k then σ * (mid (k - n) - lo (k - n) - hi (k - n)) else 0)
    + (if 2 * n ≤ k then hi (k - 2 * n) else 0)

/-- Column `k` of the plain square of `L` limbs with each cross product once. -/
def schoolSqr (L : Nat) (a : Nat → V) (k : Nat) : P :=
  sumTo L fun i =>
    if 2 * i < k ∧ k - i < L then (2 : Int) * a i * a (k - i) else if 2 * i = k then a i * a i else 0

/-- Column `k` of a square of eleven limbs in `ℤ[t]/(t^11 - c)`, taken as one limb and two blocks `A`, `B` of
five: `a₀² + 2 a₀ (t A + t⁶ B) + (t² - t⁷) A² + (t¹² - t⁷) B² + t⁷ (A + B)²`. -/
def blockSqr11 (c : Int) (a : Nat → V) (k : Nat) : P :=
  let A2 : Nat → P := schoolSqr 5 fun i => a (1 + i)
  let B2 : Nat → P := schoolSqr 5 fun i => a (6 + i)
  let S2 : Nat → P := schoolSqr 5 fun i => a (1 + i) + a (6 + i)
  let up := fun (s : Nat) (X : Nat → P) (j : Nat) => if s ≤ j then X (j - s) else 0
  let col := fun j => up 2 A2 j - up 7 A2 j + up 12 B2 j - up 7 B2 j + up 7 S2 j
  (if k = 0 then a 0 * a 0 else (2 : Int) * a 0 * a k) + col k + c * col (k + 11)

/-- The product of two pairs of limbs at bits 0 and 44, in columns at bits 0, 44 and 87. -/
def pairMul (a b : Nat → V) : Nat → P
  | 0 => a 0 * b 0
  | 1 => a 0 * b 1 + a 1 * b 0
  | 2 => (2 : Int) * (a 1 * b 1)
  | _ => 0

/-- Column `k` of a product of six limbs at bits 0, 44, 87, 131, 174, 218 by the symmetric form on the three
pairs, which lie 87 bits apart. -/
def pairsMul (a b : Nat → V) (k : Nat) : P :=
  let M := fun i => pairMul (fun t => a (2 * i + t)) (fun t => b (2 * i + t))
  let D := fun i j => pairMul (fun t => a (2 * i + t) - a (2 * j + t)) (fun t => b (2 * j + t) - b (2 * i + t))
  let up := fun (s : Nat) (X : Nat → P) => if s ≤ k then X (k - s) else 0
  M 0 k + up 2 (fun t => M 0 t + M 1 t + D 0 1 t) + up 4 (fun t => M 0 t + M 1 t + M 2 t + D 0 2 t)
    + up 6 (fun t => M 1 t + M 2 t + D 1 2 t) + up 8 (M 2)

/-- One element of twelve limbs in three vectors of four lanes, limb `3 l + v` in lane `l` of vector
`v`: the operand's vector `u` rotated by `m` lanes, its wrapped lanes doubled. -/
def laneRot (a : Nat → V) (m u l : Nat) : V :=
  if m ≤ l then a (3 * (l - m) + u) else (2 : Int) * a (3 * (l + 4 - m) + u)

/-- Lane `l` of vector `v` of the product: twelve rotated vectors times broadcast limbs. -/
def laneMul (a b : Nat → V) (v l : Nat) : P :=
  sumTo 4 fun m => sumTo 3 fun w =>
    let u := (v + 3 - w) % 3
    laneRot a (m + (u + w) / 3) u l * b (3 * m + w)

/-- A square for an odd number `L = 2 n + 1` of limbs as products of windows around limb `h`:
column `2 h mod L` is the sum of `x (h + d) x (h - d)`, indices modulo `L`. -/
def windowSqr (c : Int) (n : Nat) (x : Nat → V) (h : Nat) : P :=
  let L := 2 * n + 1
  let term := fun d =>
    let i := (h + d) % L
    let j := (h + L - d) % L
    (if L ≤ i + j then c else 1 : Int) * (x i * x j)
  term 0 + (2 : Int) * sumTo n fun d => term (d + 1)

end NistP.Limbs
