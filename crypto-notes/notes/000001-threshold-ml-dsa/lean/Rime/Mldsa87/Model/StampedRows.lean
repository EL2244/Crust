import Rime.Mldsa87.Model.Functions
/-! # The stamped form: rows and functions

The functions of the stamped form that call no oracle. A commitment holds K nonces, each a core and a free part, and m
columns. Digits mix the columns into each nonce, and an offset makes each challenge input fresh. Digits and offsets
are uniform values of finite types here, and Rime.Mldsa87.Proof.HashBytes.StreamSpec reads them from bytes. The nine
rows are in Rime.Mldsa87.Proof.Figures.NumSpec. No step tests the range of a value in a commitment or in a total. The
table of cosines is defined by rounding.

The names of a row are those of section 8 of specs/rime-variants.md, but for hidden (its hid) and filt (its filter). The argument XE of
keyCheckOne is its off. -/
noncomputable section
namespace Rime.Mldsa87
open Finset
open Common (q Fq Vec Bytes Out scale modq)

/-- One row of the stamped form: the threshold t, the number of parties n, the law of pieces, the number K of attempts,
the variance V of the second part of a core (32 V in the first), hid (hidden), the integer Z ln M (lnMZ), and nom, off
and nb of the key check. vx1 and vx2 are the variances of a free part, vc1 and vc2 those of a column, lam is the bound of the test narrow on digits, and filt
the filter bound. bases lists the base of each column. nu counts the low bits dropped from the
image of a column (5), wb the zero bits of a session identifier that passes (8), and eb the zero bits of a coin that
aborts (12). most caps the length of a message at Sign. The bounds and the numbers hold for each value of it. -/
structure Row where
  (t n : ℕ) (dist : PieceDist) (K V hidden lnMZ nom off nb vx1 vx2 vc1 vc2 lam filt : ℕ) (bases : List ℕ) (nu wb eb most : ℕ)
/-- L of section 3 of specs/rime.md: the least common multiple of 1 to min(t, n - t + 1). -/
def Row.L (ρ : Row) : ℕ := (List.range' 1 (min ρ.t (ρ.n - ρ.t + 1))).foldl Nat.lcm 1
/-- Z = 64 L² V of that section, with its L. -/
def Row.Z (ρ : Row) : ℕ := 64 * ρ.L ^ 2 * ρ.V
/-- The number of columns. -/
abbrev Row.m (ρ : Row) : ℕ := ρ.bases.length
/-- The key check of the stamped form: a range check on the integer share, then a bound at the worst challenge that passes
the filter. -/
def keyCheckOne (nb nom XE filt : ℕ) (N : Pair) : Bool :=
  let un : Vector ℤ 128 := .ofFn fun m => gram N (m.castLE (by decide)) * (2 ^ 88 / nom) / 2 ^ 48
  let mean : ℤ := 60 * un[0] / 2 ^ 10 + 1
  let room : ℤ := 2 ^ 10 * XE - mean
  let rest : ℤ := ∑ m ∈ (univ : Finset (Fin 128)).erase 0, un[m] ^ 2
  decide ((∀ i, -2 ^ nb ≤ N.1 i ∧ N.1 i < 2 ^ nb) ∧ ∀ i, -2 ^ nb ≤ N.2 i ∧ N.2 i < 2 ^ nb) &&
    decide (0 < room) && decide (4 * filt * rest / (2 ^ 20 : ℤ) < room * room)
/-- The test that decides at n = t whether a drawn piece is kept: a Gaussian piece must pass the key check, and a stock
piece is always kept. -/
def Row.keeps (ρ : Row) (N : Pair) : Bool := decide (ρ.dist = .uniform) || keyCheckOne ρ.nb ρ.nom ρ.off ρ.filt N
variable {ρ : Row}

/-- The number of vectors that a Commit draws: K cores, K free parts and m columns, in this order. -/
abbrev Row.slots (ρ : Row) : ℕ := ρ.K + ρ.K + ρ.m
/-- The variances of vector j in its two parts. -/
def Row.width (ρ : Row) (j : ℕ) : ℕ × ℕ :=
  if j < ρ.K then (32 * ρ.V, ρ.V) else if j < ρ.K + ρ.K then (ρ.vx1, ρ.vx2) else (ρ.vc1, ρ.vc2)
/-- Sample for vector j, which gives none if the draw fails. -/
def Row.draw (ρ : Row) (j : ℕ) (X : Strings) : Option Pair := gaussianSample ((ρ.width j).1, 1) ((ρ.width j).2, 1) X
/-- The vectors of a commitment: the cores x, which the accept test reads, the free parts g and the columns r. -/
structure Body (ρ : Row) where (x g : Fin ρ.K → Pair) (r : Fin ρ.m → Pair)
/-- The vectors as a body, or none if some draw failed. -/
def Body.of (v : Fin ρ.slots → Option Pair) : Option (Body ρ) :=
  if ∀ j, (v j).isSome then some ⟨fun k => (v ((k.castAdd _).castAdd _)).getD 0,
    fun k => (v ((k.natAdd _).castAdd _)).getD 0, fun a => (v (a.natAdd _)).getD 0⟩ else none
/-- The top bits of an image: eight polynomials with r low bits dropped from each value. At r = 13 this is a cell. -/
abbrev Bound (r : ℕ) := Vec 8 (Fin (2 ^ (23 - r)))
/-- Drops the r low bits of each value. -/
def encode (r : ℕ) (w : Vec 8 Fq) : Bound r := fun i => .ofNat _ ((w i).val / 2 ^ r)
/-- The value that a sum of t parties' top bits stands for: 2^r x + t (2^(r - 1) - 1) mod q. -/
def decodeSum (t r : ℕ) (x : Bound r) : Vec 8 Fq := fun i => ((x i).val * 2 ^ r + t * (2 ^ (r - 1) - 1) : ℕ)
/-- The layout of what a Commit shows, and of a total: K cells for the nonces and m parts for the columns. -/
abbrev Wh (ρ : Row) := (Fin ρ.K → Bound 13) × (Fin ρ.m → Bound ρ.nu)
/-- What a Commit shows of its vectors: the top 10 bits of the image of each nonce, and the image of each column less nu
low bits. -/
def shown (A : Mat) (b : Body ρ) : Wh ρ :=
  (fun k => encode 13 (image A (b.x k + b.g k)), fun a => encode ρ.nu (image A (b.r a)))
/-- A total read back as images: one for each attempt and one for each column. -/
abbrev Parts (ρ : Row) := (Fin ρ.K → Vec 8 Fq) × (Fin ρ.m → Vec 8 Fq)
/-- The images that a total gives, for the attempts and for the columns. -/
def partsOf (x : Wh ρ) : Parts ρ := (fun k => decodeSum ρ.t 13 (x.1 k), fun a => decodeSum ρ.t ρ.nu (x.2 a))

/-- The first four bytes, low end first, are a multiple of 2^w. -/
def low {n : ℕ} (w : ℕ) (x : B n) : Bool := le (B.take 4 x) % 2 ^ w = 0
/-- The digits of one attempt: 256 for each column, each with b values for the column's odd base b. -/
abbrev Digits (ρ : Row) := (a : Fin ρ.m) → Fin 256 → Fin (2 * (ρ.bases[a] / 2) + 1)
/-- The digits of column a as a polynomial, with coefficients from -(b - 1)/2 to (b - 1)/2. -/
def Digits.poly (u : Digits ρ) (a : Fin ρ.m) : Challenge := fun p => (u a p).val - (ρ.bases[a] / 2 : ℕ)
/-- The sum over the columns a of the digit polynomial times v a. -/
def mix {n : ℕ} {S : Type} [CommRing S] (u : Digits ρ) (v : Fin ρ.m → Vec n S) : Vec n S := ∑ a, scale (u.poly a) (v a)
/-- The offsets: seven polynomials with 80 coefficients 1 or -1 in all, and 0 elsewhere. -/
abbrev Offsets := {y : Vec 7 SignType // #{p | y p ≠ 0} = 80}
instance : Nonempty Offsets := ⟨⟨fun p => if p.val < 80 then 1 else 0, by simp [Fin.card_filter_val_lt]⟩⟩
def Offsets.vec (y : Offsets) : Vec 7 ℤ := fun p => y.1 p
/-- The input of Steer for attempt k: A times the offset, plus the part of the total for the attempt, plus the digits
times the parts for the columns. -/
def aim (A : Mat) (P : Parts ρ) (k : Fin ρ.K) (y : Offsets) (u : Digits ρ) : Vec 8 Fq :=
  A.app (modq y.vec) + P.1 k + mix u P.2
/-- The table of cosines: 2^14 cos(π e / 256), rounded. -/
def cs (e : ℕ) : ℤ := round (2 ^ 14 * Real.cos (Real.pi * e / 256))
/-- 2^14 times the value of f at root number s of X^256 + 1, with rounded cosines, as a real and an imaginary part. -/
def atRoot (s : Fin 128) (f : Challenge) : ℤ × ℤ :=
  (∑ p, f p * cs (p * (2 * s + 1)), ∑ p, f p * cs (p * (2 * s + 1) + 384))
/-- Turn p of the elimination in the test narrow. It gives none where the test fails. -/
def pivot (lam : ℕ) {n : ℕ} (T : Fin n → Fin n → ℤ × ℤ) (p : Fin n) : Option (Fin n → Fin n → ℤ × ℤ) :=
  let d := (T p p).1
  if d ≤ 0 ∨ ∃ i, p < i ∧ ((T i i).1 ≤ 0 ∨ 2 ^ 11 * lam < |(T p i).1| ∨ 2 ^ 11 * lam < |(T p i).2| ∨
    d * (T i i).1 < (T p i).1 ^ 2 + (T p i).2 ^ 2) then none
  else some fun i l => if p < i ∧ i ≤ l then
    let a := 2 ^ 30 * (T p i).1 / d; let b := -2 ^ 30 * (T p i).2 / d
    ((T i l).1 - (a * (T p l).1 - b * (T p l).2) / 2 ^ 30,
      (T i l).2 - if i < l then (a * (T p l).2 + b * (T p l).1) / 2 ^ 30 else 0)
  else T i l
/-- Narrow at one root, on a matrix with n rows. -/
def narrowAt (lam : ℕ) {n k : ℕ} (w : Fin n → Fin k → ℤ × ℤ) : Bool :=
  ((List.finRange n).foldlM (pivot lam) fun i l =>
    (((if i = l then 2 ^ 28 * (lam : ℤ) else 0) - ∑ j, ((w i j).1 * (w l j).1 + (w i j).2 * (w l j).2)) / 2 ^ 17,
      (∑ j, ((w i j).1 * (w l j).2 - (w i j).2 * (w l j).1)) / 2 ^ 17)).isSome
/-- The test on the digits of all attempts, for K ≤ m. The branch for K > m runs the same test on the transposed matrix, and the claims on forgery take K ≤ m. -/
def narrow (u : Fin ρ.K → Digits ρ) : Bool := decide (∀ s : Fin 128,
  if ρ.K ≤ ρ.m then narrowAt ρ.lam fun k a => atRoot s ((u k).poly a) else narrowAt ρ.lam fun a k => atRoot s ((u k).poly a))
/-- The challenge that an answer of the hash gives, if it passes the filter. -/
def challenge (filt : ℕ) (o : Out) : Option Challenge := if admissible filt (sampleInBall o) then some (sampleInBall o) else none
/-- The response of attempt k before the masks: the first part of core, free part and mixed columns, plus c ŝ₁ L⁻¹, mod q. -/
def bare (b : Body ρ) (k : Fin ρ.K) (u : Digits ρ) (c : Challenge) (N : Pair) : Vec 7 Fq :=
  modq ((b.x k).1 + (b.g k).1 + mix u fun a => (b.r a).1) + scale c ((ρ.L : Fq)⁻¹ • modq N.1)
end Rime.Mldsa87
