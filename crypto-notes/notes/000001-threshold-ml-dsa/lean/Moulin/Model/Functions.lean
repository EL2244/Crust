import Common.Tools.Norm
import Shared.Games.Spec
import Shared.Gauss.Text
import Moulin.Model.Nonce
import Moulin.Statement.Field
import Moulin.Statement.Sampler
/-! # The functions of a key and of one signing attempt

A vector of 2,816 values is a pair: part 1 faces s1 and part 2 faces s2. The nonce is made mod the prime P, rounded to
integers with a dither, and tested by a masked comparison of θ + E with a window. SampleInBall reads 256 bytes of
output. -/
open Common Moulin.Proof.Nonce Moulin.Sampler
noncomputable section
namespace Moulin.Proof
open Classical Finset Shared.Games
open Shared.Gauss (Chal Key times conj)
open Moulin.Sampler (value draw weights spread)

/-- A pair of vectors: one that faces `s₁` and one that faces `s₂`. -/
abbrev Both (S : Type) := Vec 5 S × Vec 6 S
/-- A primitive 512-th root of 1 mod P. -/
def psi : Fp := 7 ^ ((P - 1) / 512)
/-- The negacyclic number-theoretic transform mod P, on values or on shared values. -/
def ntt {S : Type} [AddCommGroup S] [Module Fp S] (a : Fin 256 → S) (k : Fin 256) : S := ∑ i, psi ^ ((2 * k.val + 1) * i.val) • a i
/-- The inverse transform modulo `P`. -/
def intt {S : Type} [AddCommGroup S] [Module Fp S] (b : Fin 256 → S) (i : Fin 256) : S :=
  (256 : Fp)⁻¹ • ∑ k, psi⁻¹ ^ ((2 * k.val + 1) * i.val) • b k

/-- The two parameter sets, a small one and a large one. They differ in the scales, the window and the dither. -/
inductive Class | c32 | c128
/-- A parameter set: the scales of the two parts, the lifts with 2 q · scale · lift = P - 1, the two caps of the key test,
the window of the rejection test, the margin of the offset search, and the samplers of the dither. -/
structure Row where (sc1 sc2 lift1 lift2 cap0 cap1 wlo whi near : ℕ) (d1 d2 : ℕ × ℕ)
/-- The numbers of the two parameter sets. -/
def Class.row : Class → Row
  | c32 => ⟨5, 20, 196608, 49152, 181888, 3184000000, 1341888974713, 10705314658420, 122,
      (20, 715 * 2 ^ 44), (19, 925 * 2 ^ 41)⟩
  | c128 => ⟨6, 24, 163840, 40960, 181888, 3184000000, 1608560234020, 10207528307714, 122,
      (20, 658 * 2 ^ 44), (19, 754 * 2 ^ 41)⟩
variable (r : Row)

/-- A bit as `1` or `-1`. -/
def sign (b : Bool) : ℤ := if b then 1 else -1
/-- One digit in [0, 8] for each coefficient of s1 and s2. -/
abbrev Signs := Vec 5 (Fin 9) × Vec 6 (Fin 9)
/-- The key whose coefficients are the digits less 4. -/
def keyOf (e : Signs) : Pair := (fun i => (e.1 i).val - 4, fun i => (e.2 i).val - 4)
/-- The distribution of the secret key in FIPS 204 at η = 4: each coefficient of s1 and s2 is uniform on [-4, 4]. -/
def keyLaw : PMF Pair := (unif Signs).map keyOf
/-- Each coefficient lies in [-4, 4]. -/
def InRange (s : Pair) : Prop := size s.1 ≤ 4 ∧ size s.2 ≤ 4
/-- The sum over the 11 polynomials of x_b times the conjugate of s_b, with the weight a on part 1 and b on part 2. -/
def paired (a b : ℤ) (x s : Pair) (k : Fin 256) : ℤ :=
  a * ∑ j, times (part x.1 j) (conj (part s.1 j)) k + b * ∑ j, times (part x.2 j) (conj (part s.2 j)) k
/-- The scaled correlation of a nonce with the key. -/
def cross (x s : Pair) : Fin 256 → ℤ := paired r.sc1 r.sc2 x s
/-- The scaled autocorrelation of the key. -/
def gram (s : Pair) : Fin 256 → ℤ := paired (r.sc1 ^ 2) (r.sc2 ^ 2) s s
/-- The autocorrelation divided by the square of the first scale, which is exact. -/
def gram' (s : Pair) (k : Fin 256) : ℤ := gram r s k / r.sc1 ^ 2
/-- The sum over the coefficients 1 to 127. -/
def sides (f : Fin 256 → ℤ) : ℤ := ∑ k : Fin 256 with 1 ≤ k.val ∧ k.val ≤ 127, f k
/-- The key test, which bounds the norm of c s for every challenge that passes the filter. -/
def Passes (s : Pair) : Prop := gram' r s 0 ≤ r.cap0 ∧ sides (gram' r s · ^ 2) ≤ r.cap1
/-- The two bits of the key test, computed mod P. -/
def bits (s : Pair) : Bool × Bool :=
  (decide ((gram' r s 0 : Fp).val ≤ r.cap0), decide ((sides (gram' r s · ^ 2) : Fp).val ≤ r.cap1))
/-- The mask that key generation adds to the image of the key, in multiples of `q`: one 20-bit number for each
coefficient. -/
abbrev Quotient := Vec 6 (Fin (2 ^ 20))
/-- A s1 + s2 plus a masking multiple of q, mod P, with the entries of A centred. -/
def opened (A : Mat) (s : Pair) (qm : Quotient) : Vec 6 Fp := fun c =>
  (∑ j, ringMul (fun k => (A c.divNat j k).valMinAbs) s.1 j c.modNat + s.2 c + q * (qm c).val : ℤ)
/-- Both bits are 1 and each coefficient of the opened vector is below 2^20 q. -/
def Lives (b : Bool × Bool) (Tz : Vec 6 Fp) : Prop := b = (true, true) ∧ ∀ c, (Tz c).val < 2 ^ 20 * q
/-- The public vector t, the opened vector mod q. -/
def reduced (Tz : Vec 6 Fp) : Vec 6 Fq := fun c => ((Tz c).val : ℕ)

/-- The seed that is drawn after the masked key is fixed: twelve values modulo `P`. -/
abbrev Omega := Fin 12 → Fp
/-- The seed ρ, from ten uniform values mod P. -/
def rhoOf (ω : Omega) : Key := fun i =>
  .ofNat 256 ((∑ j : Fin 10, (ω (j.castLE (by decide))).val * P ^ j.val) / 256 ^ i.val)
/-- The random weights that tie the sharing of s1 mod P to its sharing mod q. -/
abbrev Weights := Fin 21 → Vec 5 (Fin 256)
/-- One weighted sum of s1. -/
def weigh (g : Weights) (s1 : Vec 5 ℤ) (l : Fin 21) : ℤ := ∑ i, ((g l i).val - 128 : ℤ) * s1 i
/-- The standard deviation of a wide mask. -/
def sW : ℝ := spread 13.2 (weights 13 0)

/-- The randomness of four nonces: a sign and 21 further bits for each of 11,264 coordinates. -/
abbrev Block := (Fin 11264 → Bool) × (Fin 11264 → Om)
/-- A coordinate of the nonce: its sign times a Hadamard mix of all inner values. -/
def Block.nonce (b : Block) (g : Fin 11264) : ℤ := sign (b.1 g) * ∑ h, Hd g h * tv (b.2 h)
/-- The coordinates of attempt i. -/
def slice {S : Type} (x : Fin 11264 → S) (i : Fin 4) : Both S :=
  (fun k => x ⟨2816 * i + k, by omega⟩, fun k => x ⟨2816 * i + 1280 + k, by omega⟩)
/-- The thresholds of the rejection coin, as 46-bit numbers: eleven for its binary digits and two for its top digit. -/
def th : Fin 13 → ℕ := ![35171044321101, 35157716557195, 35131061056156, 35077750268263, 34971130405929,
  34757904388039, 34331561979729, 33479753327689, 31783118078596, 28444844837152, 22182373592940, 14379542418763,
  2514429550063]
/-- The randomness of the noise E. -/
abbrev Coin := (Fin 12 → Fin (2 ^ 46)) × (Fin 124 → Bool)
/-- The noise E, whose distribution is close to an exponential one. -/
def Coin.gn (u : Coin) : ℕ :=
  let less (i : Fin 12) (k : Fin 13) : ℕ := if (u.1 i).val < th k then 1 else 0
  ∑ i : Fin 11, 2 ^ (31 + i.val) * less i.castSucc (i.castLE (by decide)) + 2 ^ 42 * (less 11 11 + less 11 12) +
    ∑ j, 2 ^ (j.val % 31) * (u.2 j).toNat

/-- The dither: one draw of the table sampler for each coefficient. -/
def dither : PMF Pair := do pure (← each _ fun _ => wide r.d1, ← each _ fun _ => wide r.d2)
/-- The centred residue that rounding from mod P to mod q leaves. -/
def residue (x : Both Fp) (d : Pair) : Pair :=
  (fun k => (-(q * r.lift1) * x.1 k - d.1 k : Fp).valMinAbs, fun k => (-(q * r.lift2) * x.2 k - d.2 k : Fp).valMinAbs)
/-- A pair of integer vectors, modulo `P`. -/
def modP (x : Pair) : Both Fp := (fun k => x.1 k, fun k => x.2 k)
/-- The top 14 bits of each coefficient of w. -/
abbrev Digits := Pad 14
def pack (v : Digits) (i : Fin 768) : Fp := (v ⟨2 * i, by omega⟩).val + 2 ^ 21 * (v ⟨2 * i + 1, by omega⟩).val
def unpack (W : Fin 768 → Fp) : Digits := fun k =>
  let x := (W ⟨k / 2, by omega⟩).val; (if k.val % 2 = 0 then x else x / 2 ^ 21 : ℕ)
def digits (w : Vec 6 Fq) (aw : Fin 768 → Fp) (sh : Digits) : Digits := unpack (pack (enc' 14 w) + aw) + sh

/-- Column `j` of the matrix. -/
def column (A : Mat) (j : Fin 5) : Vec 6 Fq := fun c => A c.divNat j c.modNat
/-- w moved by offset number k, a rotation of two columns of A. -/
def moved (A : Mat) (wt : Digits) (k : Fin 8192) : Digits :=
  wt + enc' 14 (rot (k.val : ZMod 512) (column A 0)) + enc' 14 (rot (k.val / 512 : ℕ) (column A 1))
/-- How near the coefficients lie to a boundary of the high bits. -/
def score (p : Digits) : ℤ := ∑ i, max 0 ((r.near : ℤ) - 512 + |(((p i).val + 512) % 1024 : ℕ) - (512 : ℤ)|) ^ 2
/-- The 16 offsets of least score. -/
def least (A : Mat) (wt : Digits) (j : Fin 16) : Fin 8192 :=
  let f k := score r (moved A wt k)
  ((List.finRange 8192).mergeSort fun k k' => f k < f k' ∨ f k = f k' ∧ k ≤ k').getD j 0
/-- The high bits w1 as the signer forms them. They differ from HighBits on 4,092 values modulo q. -/
def bucket (p : Digits) : Vec 6 (ZMod 16) := fun i => ((p i + 512).val / 1024 : ℕ)
/-- The inputs of H at the 16 offsets. -/
def points (A : Mat) (mu : Bytes) (wt : Digits) (j : Fin 16) : Bytes :=
  mu ++ w1Encode (bucket (moved A wt (least r A wt j)))
/-- The filter on the autocorrelation of the challenge. -/
def Filter (c : Chal) : Prop := sides (times c (conj c) · ^ 2) ≤ 1250
/-- The first of 16 challenges that passes the filter. -/
def first (c : Fin 16 → Chal) : Option (Fin 16) := (List.finRange 16).find? fun j => decide (Filter (c j))
/-- The chosen offset, commitment hash and challenge. -/
structure Pick where (k : Fin 8192) (ct : Bytes) (c : Chal)
/-- The choice of offset and challenge, with 32 calls of H. -/
def pickOffset {M : Type → Type 1} [Monad M] (hash : Bytes → M Out) (A : Mat) (mu : Bytes) (wt : Digits) : M (Option Pick) := do
  let ct ← each 16 fun j => take 48 <$> hash (points r A mu wt j); let c ← each 16 fun j => sampleInBall <$> hash (ct j)
  pure ((first c).map fun j => ⟨least r A wt j, ct j, c j⟩)
/-- The scaled log-ratio θ of the rejection test. -/
def logRatio (x s : Pair) (c : Chal) : ℤ :=
  -12 * (∑ i, c i * cross r x s i + times c (conj c) 0 * gram r s 0 + 2 * sides fun i => times c (conj c) i * gram r s i)
/-- Cell j of the mask is accepted under v if v - r lies in the window for each r in that cell. -/
def Admitted (gv : Fp) (j : ℕ) : Prop :=
  let lo : ℕ := 2 ^ 37 * j; let hi : ℕ := min (lo + 2 ^ 37) P - 1
  r.wlo ≤ (gv - hi).val ∧ (gv - hi).val ≤ (gv - lo).val ∧ (gv - lo).val < r.whi
/-- The accept bit b is 1 exactly when the cell of the mask r is accepted. -/
def Accepts (gv gr : Fp) : Prop := Admitted r gv (gr.val / 2 ^ 37)
end Moulin.Proof
