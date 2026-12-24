import Ml87.Glaze.Common.KeyOnly.Statement
-- A copy of `Glaze.Centred.JointTest.Statement.Steer` at the constants of ML-DSA-87.
/-! # Steering: the public choice of the challenge

The signers open the sum `x` of their cells. Everyone computes from it an offset, then 64 candidates for `w₁` by moves at six places,
and the challenge of each candidate. The *pick* is an admissible challenge of least cost. If the four low bits of the first cell
are zero, it is the first admissible one. If no challenge is admissible, the attempt is void.

The claims on forgery hold for all `Rules`. A rule forms 4,096 offsets from row 0 of the opened sum and then chooses one of them, six places and a cost from the whole sum.
Steer of specs/glaze.md (`Rules.plain`) and SteerC of specs/glaze-centred.md on any string as its file (`Rules.centred`) are such rules. No bound on forgery needs them, and no claim bounds the
rate at which signatures pass the format. Here all 64 challenges are computed, also where the specifications stop at the first admissible one.

Cells have 11 or 10 bits. A value of 10 bits is written doubled, as an even value of 11 bits, so that both widths have one type. The rows for ML-DSA-87 have 11 bits. -/
noncomputable section
namespace JointTest
open Common Common.KeyOnly Finset Classical

/-- A challenge, by its coefficients. -/
abbrev Chal := Fin 256 → ℤ
/-- The product in `S[X]/(X^256 + 1)`. -/
def polyMul {S : Type} [CommRing S] (a c : Fin 256 → S) : Fin 256 → S :=
  fun k => ∑ e, (if e ≤ k then a (k - e) else -a (k - e)) * c e
/-- The conjugate `c*(X) = c(X⁻¹)`. -/
def conjugate (c : Chal) : Chal := fun k => if k = 0 then c 0 else -c (-k)
/-- The challenge has 60 coefficients `±1`, and the root mean square of `|c(ζ)|² - 60` over the roots is at most 54.9, in integers. SampleInBall of the standard always gives the
weight 60. The model's form gives less if one answer of the hash runs out, and such a challenge is not admissible. This has a chance under `2⁻³³¹` for a uniform answer. -/
def Fit (c : Chal) : Prop :=
  ∑ k, c k ^ 2 = 60 ∧ 10 ^ 4 * (∑ t, polyMul c (conjugate c) t ^ 2 - 60 ^ 2) ≤ 5490 ^ 2 ∧ ∀ k, |c k| ≤ 1

/-- Drops the low bit of each value, if cells have 10 bits. -/
def trim (ten : Bool) (x : Pad 11) : Pad 11 := if ten then fun i => (2 * ((x i).val / 2) : ℕ) else x
/-- The cells of an image: `[0, q - 1)` is cut into 2,048 intervals of 4,092 values, or into 1,024 intervals of 8,184 values. -/
def cellsAt (ten : Bool) (w : Vec 8 Fq) : Pad 11 := fun i => if ten then (2 * ((w i).val / 8184) : ℕ) else ((w i).val / 4092 : ℕ)
/-- Row 0 of a vector of eight polynomials. -/
def rowZero {S : Type} (x : Vec 8 S) : Fin 256 → S := fun p => x (p.castLE (by norm_num))

/-- The choices of steering. They read the public key with `t` and the opened sum. -/
structure Rules where
  /-- The number of signers whose cells are summed. -/
  signers : ℕ
  /-- Cells have 10 bits. -/
  ten : Bool
  /-- The offsets, one for each `e` below 512 and `b` below 8. They read row 0 of the sum alone. -/
  offsets : Public → (Fin 256 → ZMod (2 ^ 11)) → ZMod 512 × Fin 8 → Vec 7 ℤ
  /-- The index of the offset that is taken. -/
  index : Public → Pad 11 → ZMod 512 × Fin 8
  /-- The six places that may move. -/
  near : Public → Pad 11 → Fin 6 ↪ Fin (8 * 256)
  /-- The cost of a choice with its challenge. -/
  cost : Public → Pad 11 → Fin 64 → Chal → ℤ

/-- `W`, the summed image that the cells of `T` signers give: each cell times its width, and half a width for each signer. -/
def summed (ten : Bool) (T : ℕ) (x : Pad 11) : Vec 8 Fq := fun i => 4092 * (trim ten x i).val + (if ten then 4092 else 2046) * T
/-- The first 64 bytes of an answer of the hash. -/
def seedOf (o : Out) : Dig := fun i => o (i.castLE (by norm_num))
/-- The challenges of 64 answers, where `ball` calls the hash at a commitment hash. -/
def challenges {M : Type → Type 1} [Monad M] (ball : Dig → M Out) (y : Fin 64 → Out) : M (Fin 64 → Chal) :=
  each 64 fun j => sampleInBall <$> ball (seedOf (y j))

namespace Rules
variable (R : Rules) (k : Public) (x : Pad 11)
/-- The offset `U`. -/
def offset : Vec 7 ℤ := R.offsets k (rowZero (trim R.ten x)) (R.index k (trim R.ten x))
/-- `W + A U`. -/
def point : Vec 8 Fq := summed R.ten R.signers x + k.1.2.app (modq (R.offset k x))
/-- The move `m` of a choice at a place: toward the nearer edge where a set bit names the place, and zero elsewhere. -/
def move (j : Fin 64) (i : Fin (8 * 256)) : ℤ :=
  if ∃ n, R.near k (trim R.ten x) n = i ∧ j.val.testBit n then (if 0 ≤ lowBits (R.point k x) i then 1 else -1) else 0
/-- The candidate `w₁` of a choice. -/
def high (j : Fin 64) : High := fun i => highBits (R.point k x) i + R.move k x j i
/-- The choice that is picked, given the 64 challenges. -/
def pick (c : Fin 64 → Chal) : Option (Fin 64) :=
  let l := (List.finRange 64).filter fun j => decide (Fit (c j))
  if (if R.ten then (x 0).val / 2 else (x 0).val) % 16 = 0 then l.head? else l.argmin fun j => R.cost k (trim R.ten x) j (c j)
end Rules

/-! ## The rules of the specifications -/
/-- The phase of a value modulo `q`, in 16 bits. -/
def phase (v : Vec 8 Fq) : Vec 8 (ZMod 65536) := fun i => (((v i).val * 2 ^ 16 + q / 2) / q : ℕ)
/-- Eight bits of a phase. -/
def coarse (v : ZMod 65536) : ZMod 256 := ((v + 8).val / 16 : ℕ)
/-- A column of the matrix. -/
def column (A : Mat) (s : Fin 7) : Vec 8 Fq := fun i => A i.divNat s i.modNat
/-- The vector `(u, X^b, 0, …, 0)`. -/
def offsetOf (u : Fin 256 → ℤ) (b : Fin 8) : Vec 7 ℤ := fun i =>
  if i.divNat = 0 then u i.modNat else if i.divNat = 1 ∧ i.modNat.val = b then 1 else 0
/-- `X^e u` for `e` below 512, where `X^256 = -1`. -/
def turn (e : ZMod 512) (u : Fin 256 → ℤ) : Fin 256 → ℤ := fun p =>
  (if e.val < 256 then 1 else -1) * if e.val % 256 ≤ p then u (p - Fin.ofNat _ e.val) else -u (p - Fin.ofNat _ e.val)
/-- How near the coefficients lie to the edges of the intervals of HighBits, for the phases of a first image and of `X^e` times a second one. -/
def edges (dev : ℕ) (first second : Vec 8 (ZMod 65536)) (e : ZMod 512) : ℕ :=
  let r := (dev ^ 2 + 60 * 2 ^ 26 / 12).sqrt * 24 / 10 * 2 ^ 16 / q / 16
  ∑ i, let u := (coarse (first i + 2048) + coarse (rot e second i)).val
    (r - min u (256 - u)) ^ 2
/-- The first index of least score, in the order of `b` and then `e`. -/
def least (score : ZMod 512 × Fin 8 → ℕ) : ZMod 512 × Fin 8 :=
  (((List.finRange 8).flatMap fun b => (List.range 512).map fun e => ((e : ZMod 512), b)).argmin score).getD 0
/-- All places by falling size of `v`, the earlier place first at a tie. -/
def bySize (v : Vec 8 ℤ) : List (Fin (8 * 256)) := (List.finRange _).insertionSort fun i j => |v j| ≤ |v i|
/-- The first six of them. -/
def largest (v : Vec 8 ℤ) : Fin 6 ↪ Fin (8 * 256) :=
  ⟨fun n => (bySize v)[n.val]'(by simp [bySize]; omega), fun _ _ e => Fin.ext
    ((List.Nodup.getElem_inj_iff ((List.perm_insertionSort _ _).nodup_iff.2 (List.nodup_finRange _))).1 e)⟩
/-- The last steps, which both rules share: the six places of largest low part, and the hints to expect as the cost. `dev` is the total deviation dev2. -/
def Rules.ending (R : Rules) (dev : ℕ) : Rules :=
  let R : Rules := { R with near := fun k x => largest (lowBits (R.point k x)) }
  { R with cost := fun k x j c => ∑ i,
      let g := 261888 - |lowBits (R.point k x) i - 523776 * R.move k x j i + scale c (low k.2) i|
      let r : ℤ := dev * 24 / 10
      if 0 ≤ g then max (r - |g|) 0 ^ 2 else 2 * r ^ 2 - max (r - |g|) 0 ^ 2 }
/-- **Steer**, for `T` signers. The offsets are `(X^e, X^b, 0, …, 0)`. -/
def Rules.plain (ten : Bool) (T dev : ℕ) : Rules := Rules.ending
  { signers := T, ten, near _ _ := largest 0, cost _ _ _ _ := 0
    offsets _ _ o := offsetOf (turn o.1 (Pi.single 0 1)) o.2
    index k x := least fun o => edges dev (phase (summed ten T x) + rot o.2.val (phase (column k.1.2 1))) (phase (column k.1.2 0)) o.1 } dev

/-! ## The file and the centred rule -/
/-- The value of `a` in `n` bits with a sign. -/
def sgn (n : ℕ) (a : ℤ) : ℤ := (a + 2 ^ (n - 1)) % 2 ^ n - 2 ^ (n - 1)
/-- The four parts of a file. -/
structure File where (dual mu y : ℕ → ℕ → ℤ) (v₀ : Fin 256 → ℤ)
/-- Table 3 of the specification. Each string decodes, and a missing byte reads as zero. -/
def File.read (s : Bytes) : File :=
  let signed (i n : ℕ) : ℤ := sgn (8 * n) (∑ j ∈ range n, (s.getD (i + j) 0).val * 256 ^ j)
  { dual j p := (s.getD (128 * j + p / 2) 0).val / 16 ^ (p % 2) % 16
    mu j i := signed (65536 + 2 * (∑ r ∈ range j, (511 - r) + (i - j - 1))) 2
    y j p := signed (225088 + 768 * j + 3 * p) 3
    v₀ p := signed (618304 + 3 * p) 3 }
namespace File
variable (F : File) (w : Fin 256 → Fq)
/-- Steps 1 and 2 of Centre: the place in the interval in sixteenths, and the coordinates modulo 16. -/
def place (p : Fin 256) : ℤ := (((w p).val * 2 ^ 16 + q / 2) / q % 2 ^ 16 + 128 : ℕ) / 256 % 16
def start (j : ℕ) : ℤ := (∑ p : Fin 256, F.dual j p * place w p + 8) % 16 - 8
/-- Step 3 at row `j`. -/
def plane (g : ℕ → ℤ) (j : ℕ) : ℕ → ℤ :=
  Function.update g j (sgn 16 (g j - 16 * (sgn 32 (512 * g j + ∑ i ∈ Ioo j 512, F.mu j i * g i + 4096) / 2 ^ 13)))
def coordinates : ℕ → ℤ := (List.range 192).reverse.foldl F.plane (F.start w)
/-- **Centre.** -/
def centre (p : Fin 256) : ℤ := sgn 24 (∑ j ∈ range 512, F.coordinates w j * F.y j p) / 16
end File
/-- `A₀ u`, for column 0 of the matrix. -/
def onColumn (A : Mat) (u : Fin 256 → ℤ) : Vec 8 Fq := A.app (modq fun i : Fin (7 * 256) => if i.divNat = 0 then u i.modNat else 0)
/-- `y_b`, from row 0 of the opened sum. -/
def File.centring (F : File) (T : ℕ) (A : Mat) (x : Fin 256 → ZMod (2 ^ 11)) (b : Fin 8) : Fin 256 → ℤ :=
  F.centre fun p => 4092 * (x p).val + 2046 * T + rowZero (rot b.val (column A 1)) p
/-- **SteerC**, for `T` signers and cells of 11 bits. The offsets are `(y_b + X^e v₀, X^b, 0, …, 0)`, with the first entry centred modulo `q`. -/
def Rules.centred (T dev : ℕ) (F : File) : Rules := Rules.ending
  { signers := T, ten := false, near _ _ := largest 0, cost _ _ _ _ := 0
    offsets k x o := offsetOf (fun p => ((F.centring T k.1.2 x o.2 p + turn o.1 F.v₀ p : ℤ) : Fq).valMinAbs) o.2
    index k x := least fun o => edges dev
      (phase (summed false T x + rot o.2.val (column k.1.2 1) + onColumn k.1.2 (F.centring T k.1.2 (rowZero x) o.2))) (phase (onColumn k.1.2 F.v₀)) o.1 } dev

end JointTest
