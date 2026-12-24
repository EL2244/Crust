import Graupel.Proof.RowsRing
import Graupel.Proof.WeightsSpec
/-! # Graupel's circuit: bounds on noise, and the rules that carry them

Each ciphertext of the evaluation carries a short element of `RingSk`, whose size is its noise. A `Claim` describes
this element at each of the 61,440 complex embeddings of the ring. The file gives the bounds on keys that the rules
read, one rule for each operation, and the two bounds on the error of a read-out. A read-out is a weighted sum of the
240 components of a phase, each a polynomial in X.

The rules are a transcription of the certificate in the reference code, on exact values. The code computes in floating
point and adds allowances for rounding. No rule here has such an allowance: `Covers` is the step from a rule's claim
to a larger one, and that the code's bounds lie above the exact ones is a premise on the code (see
`Graupel.Evaluator.RunsCircuit`). The Lean text writes `S` for the evaluation key sk, `sub` for the mark of a
ciphertext under the opening key ok, and `tp` for π. -/
open Graupel.Proof.Rows
noncomputable section
namespace Graupel.Proof.Noise
open Classical Finset Graupel.Proof.Rows
open Graupel.RingOk (X zeta7 zeta11)

/-- The complex embeddings of `RingSk`. -/
abbrev Emb := RingSk →+* ℂ
/-- The automorphisms of `RingSk`. -/
abbrev Auto := RingSk ≃+* RingSk
instance : Finite Emb := Finite.of_injective (β := {z : ℂ // z ∈ Polynomial.nthRootsFinset 197120 (1 : ℂ)})
  (fun σ => ⟨σ gen, (Polynomial.mem_nthRootsFinset (by norm_num) 1).2 (by
    rw [← map_pow, (IsPrimitiveRoot.coe_submonoidClass_iff.1 gen_prim).pow_eq_one, map_one])⟩)
  fun σ τ h => congrArg AlgHom.toRingHom (power.algHom_ext (f := σ.toIntAlgHom) (g := τ.toIntAlgHom)
    (by rw [power_gen]; exact congrArg Subtype.val h))
instance : Fintype Emb := .ofFinite _
/-- The automorphism that `m` names. It is taken by choice among the maps that act as `RingSk.image m`, and it is the
identity if there is none. -/
def auto (m : Automorphism) : Auto := if h : ∃ σ : Auto, ∀ v, σ (RingSk.element v) = RingSk.image m v then h.choose else .refl RingSk
/-- The embedding that reads the image under `h`: it applies `h` and then `σ`. -/
def after (σ : Emb) (h : Auto) : Emb := σ.comp h
/-- The values of an embedding at ζ₅, ζ₇ and ζ₁₁. Embeddings that agree on them differ at X alone. -/
def odd (σ : Emb) : ℂ × ℂ × ℂ := (σ RingSk.zeta5, σ (RingSk.ofOk zeta7), σ (RingSk.ofOk zeta11))
/-- The embedding sends ζ₅ to the first or the second power of exp(2πi / 5). This keeps one embedding of each conjugate
pair. -/
def Kept (σ : Emb) : Prop := σ RingSk.zeta5 = unitRoot 5 ∨ σ RingSk.zeta5 = unitRoot 5 ^ 2
/-- The bound on the size of sk at each embedding. -/
def smax : ℝ := 643.8
/-- The bound on the sum of the squared sizes of sk over the embeddings that agree on ζ₅, ζ₇ and ζ₁₁. -/
def ex : ℝ := 2255000
/-- The bound on the sum of the squared sizes of sk over the kept embeddings. -/
def etot : ℝ := 230680000
/-- The bound on the size of ok at each embedding. -/
def s2max : ℝ := 902.5
/-- The factor from norms to sizes: an element whose coefficients have Euclidean norm n has size at most 175.28 n at each
embedding. -/
def one : ℝ := 175.28
/-- The bound on the Euclidean norm, over coefficients, of the value of a seed row, which is π times its phase. -/
def prf : ℝ := 9380 * 284.2
/-- The key sk meets its three bounds. Used in the proof alone. -/
def Inside (S : RingSk) : Prop := (∀ σ : Emb, ‖σ S‖ ≤ smax) ∧
  (∀ σ : Emb, ∑ τ : Emb with odd τ = odd σ, ‖τ S‖ ^ 2 ≤ ex) ∧ ∑ σ : Emb with Kept σ, ‖σ S‖ ^ 2 ≤ etot

/-- The values that the 48 seed ciphertexts carry. -/
abbrev Seeds := Fin 48 → RingSk
/-- A description of an element at each embedding. `a` is a known part, and `b` is a known factor of sk, which is exact up
to `g`. `ms` lists the automorphisms at whose images of sk the element has terms, and `f2` bounds the sum of the
squared factors of these terms. `e` bounds the rest, and `seeds` is a part that depends on the values of the seed
ciphertexts. -/
structure Claim where (a b : Emb → ℂ) (g e f2 : Emb → ℝ) (ms : List Auto) (seeds : Seeds → Emb → ℂ)
/-- What a claim says of the values `f`. At each embedding, `f` is `a + (b + d) S`, plus a sum of factors times images of
`S`, plus a rest `r`, plus the part on the seed values, with `d`, the factors and `r` within their bounds. Used in the
proof alone. -/
def Meets (S : RingSk) (w : Seeds) (k : Claim) (f : Emb → ℂ) : Prop := ∀ σ, ∃ (d r : ℂ) (c : Fin k.ms.length → ℂ),
  f σ = k.a σ + (k.b σ + d) * σ S + ∑ i, c i * σ (k.ms[i] S) + r + k.seeds w σ ∧
    ‖d‖ ≤ k.g σ ∧ ‖r‖ ≤ k.e σ ∧ ∑ i, ‖c i‖ ^ 2 ≤ k.f2 σ
/-- The claim `big` allows all that `small` allows. Both have the same automorphisms up to order and the same part on the
seed values, and the bounds of `big` also cover the differences of the known parts. -/
def Covers (big small : Claim) : Prop := big.ms.Perm small.ms ∧ big.seeds = small.seeds ∧ ∀ σ,
  small.e σ + ‖big.a σ - small.a σ‖ ≤ big.e σ ∧ small.g σ + ‖big.b σ - small.b σ‖ ≤ big.g σ ∧ small.f2 σ ≤ big.f2 σ
/-- A figure that bounds, at any one embedding, the sum of the squared sizes of the images of sk under `ms`, from the
three bounds on sk. The same figure serves all embeddings, so it is computed at the inclusion into ℂ. `count τ` says
how many maps of the list lead from the inclusion to the embedding `τ` or to its conjugate. Term `l` covers the
embeddings that are met `l` times or more. -/
def profile (ms : List Auto) : ℝ :=
  let count (τ : Emb) := ms.countP fun h => decide (after RingSk.val.toRingHom h = τ ∨ after RingSk.val.toRingHom h = (starRingEnd ℂ).comp τ)
  ∑ l ∈ Icc 1 ms.length, min etot (∑ ρ ∈ (univ.filter Kept).image odd,
    min (#{τ : Emb | odd τ = ρ ∧ l ≤ count τ} * smax ^ 2) ex)

namespace Claim
/-- The public values `a`, within `e`. -/
def known (a : Emb → ℂ) (e : Emb → ℝ) : Claim := ⟨a, 0, 0, e, 0, [], 0⟩
/-- The value of seed ciphertext `b`, with no other part. -/
def seed (b : Fin 48) : Claim := ⟨0, 0, 0, 0, 0, [], fun w σ => σ (w b)⟩
/-- The rule for a sum: parts and bounds add, and the lists of automorphisms are joined. -/
def add (x y : Claim) : Claim := ⟨x.a + y.a, x.b + y.b, x.g + y.g, x.e + y.e, x.f2 + y.f2, x.ms ++ y.ms, x.seeds + y.seeds⟩
/-- The rule for a product with a public value `k`. -/
def scale (k : Emb → ℂ) (x : Claim) : Claim := ⟨k * x.a, k * x.b, fun σ => ‖k σ‖ * x.g σ, fun σ => ‖k σ‖ * x.e σ,
  fun σ => ‖k σ‖ ^ 2 * x.f2 σ, x.ms, fun w => k * x.seeds w⟩
/-- The bound at the embedding `σ` on the factor of sk itself, as against its images. -/
def own (x : Claim) (σ : Emb) : ℝ := ‖x.b σ‖ + x.g σ
/-- The claim has no term on an image of sk and no part on the seed values. -/
def Flat (x : Claim) : Prop := x.ms = [] ∧ x.seeds = 0
/-- The rule for a product of two flat claims. The term in sk² is bounded as a factor of sk, by `smax`. -/
def mul (x y : Claim) : Claim := ⟨x.a * y.a, x.a * y.b + y.a * x.b,
  fun σ => ‖x.a σ‖ * y.g σ + ‖y.a σ‖ * x.g σ + x.own σ * smax * y.own σ + x.e σ * y.own σ + y.e σ * x.own σ,
  fun σ => ‖x.a σ‖ * y.e σ + ‖y.a σ‖ * x.e σ + x.e σ * y.e σ, 0, [], 0⟩
/-- The rule for the image under `h`. The term on sk becomes a term on the image of sk under `h`. -/
def image (h : Auto) (x : Claim) : Claim := ⟨fun σ => x.a (after σ h), 0, 0, fun σ => x.e (after σ h),
  fun σ => x.own (after σ h) ^ 2 + x.f2 (after σ h), h :: x.ms.map (·.trans h), fun w σ => x.seeds w (after σ h)⟩
/-- Moves the terms on images of sk into the rest, by the Cauchy-Schwarz inequality and `profile`. -/
def fold (x : Claim) : Claim := { x with e := fun σ => x.e σ + √(x.f2 σ * profile x.ms), f2 := 0, ms := [] }
/-- The rule for a division with rounding. It divides by the product `m` of the dropped chain primes and takes off π ^ n
times the rounding terms `t0` and `t1` of the two halves, which are the dropped parts over the product of all dropped
primes. Under sk, `t1` enters the known factor of sk. Under ok it enters the rest, by `s2max`. The bound `key` on the
errors of a key switch enters the rest too, times the size of π ^ n. -/
def down (m n : ℕ) (t0 t1 : Emb → ℂ) (key : Emb → ℝ) (sub : Bool) (x : Claim) : Claim :=
  let y := x.scale fun _ => 1 / m
  { y with a := fun σ => y.a σ - σ Rows.tp ^ n * t0 σ, b := fun σ => if sub then y.b σ else y.b σ - σ Rows.tp ^ n * t1 σ
           e := fun σ => y.e σ + ‖σ Rows.tp ^ n‖ * (key σ + if sub then ‖t1 σ‖ * s2max else 0) }
/-- The inner products of the generator: the sum over `g` below 8 of the image, under the g-th power of X ↦ X ^ 449, of
the sum of `a g b` times seed value `b`. -/
def orbit (a : Fin 8 → Fin 48 → RingSk) (w : Seeds) : RingSk := ∑ g, (auto (449, 0, 0, 0) ^ g.val) (∑ b, a g b * w b)
/-- Moves the part on the seed values into the rest, by the Cauchy-Schwarz inequality. `B` stands for a bound on the norm
of the seed values at the embeddings that the sum reads. -/
def absorb (a : Fin 8 → Fin 48 → RingSk) (B : Emb → ℝ) (x : Claim) : Claim := { x with
  e := fun σ => x.e σ + √(∑ g, ∑ b, ‖σ ((auto (449, 0, 0, 0) ^ g.val) (a g b))‖ ^ 2) * B σ, seeds := 0 }
end Claim
/-- The norm of the 48 seed values at the eight embeddings that the inner products at `σ` read. Used in the proof alone. -/
def reach (w : Seeds) (σ : Emb) : ℝ := √(∑ g : Fin 8, ∑ b, ‖σ ((auto (449, 0, 0, 0) ^ g.val) (w b))‖ ^ 2)

/-- The values that X takes under the embeddings, which are the primitive roots of unity of order 512. -/
def points : Finset ℂ := univ.image fun σ : Emb => σ (RingSk.ofOk X)
/-- The sum of `f` over the embeddings that send X to `z`. -/
def above {M : Type} [AddCommMonoid M] (f : Emb → M) (z : ℂ) : M := ∑ σ : Emb with σ (RingSk.ofOk X) = z, f σ
/-- The root of the mean square of `f` over the 256 points. -/
def rms (f : ℂ → ℝ) : ℝ := √((∑ z ∈ points, f z ^ 2) / 256)
/-- The largest value of `f` at a point, or 0 if no value is above 0. -/
def most (f : ℂ → ℝ) : ℝ := points.fold max 0 f
/-- The sum of `f` over the points. -/
def total (f : ℂ → ℝ) : ℝ := ∑ z ∈ points, f z
namespace Claim
variable (x : Claim) (l : Emb → ℂ)
/-- The known part of a read-out with the dual values `l`, at each point. -/
def open0 : ℂ → ℂ := above fun σ => l σ * x.a σ
/-- The bound on the rest, at each point. -/
def rest : ℂ → ℝ := above fun σ => ‖l σ‖ * x.e σ
/-- The bound on the terms on sk, with `smax` at each embedding. -/
def ownSum : ℂ → ℝ := above fun σ => ‖l σ‖ * x.own σ * smax
/-- At each point, the sum of the squared bounds on the factors of sk, each times the squared size of its dual value. -/
def ownSquares : ℂ → ℝ := above fun σ => (‖l σ‖ * x.own σ) ^ 2
/-- The bound on the terms on images of sk, with `profile` at each embedding. -/
def farSum : ℂ → ℝ := above fun σ => ‖l σ‖ * √(x.f2 σ * profile x.ms)
/-- At each point, the same sum for the factors of the images of sk. -/
def farSquares : ℂ → ℝ := above fun σ => ‖l σ‖ ^ 2 * x.f2 σ
/-- The bound on the Euclidean norm of the 256 coefficients of a polynomial in X. Its value at a point is the sum of `l`
times the described element over the embeddings that send X to the point. For `l = lam W` and a ciphertext modulo Q
with the plaintext modulus π ^ 4, this polynomial over Q is the error of the read-out with the weights `W`. The terms
on sk and those on its images each take the smaller of two bounds. The part on the seed values is not read. -/
def norm : ℝ := rms (‖x.open0 l ·‖) + rms (x.rest l) + min (rms (x.ownSum l)) √(most (x.ownSquares l) * (2 * etot) / 256) +
  min (rms (x.farSum l)) √(most (x.farSquares l) * x.ms.length * (2 * etot) / 256)
/-- The bound on the coefficient of X ^ 0 of that polynomial. It is at most `norm`. -/
def first : ℝ := min ((‖∑ z ∈ points, x.open0 l z‖ + total (x.rest l) +
  min (total (x.ownSum l)) √(total (x.ownSquares l) * (2 * etot)) +
  min (total (x.farSum l)) √(total (x.farSquares l) * x.ms.length * (2 * etot))) / 256) (x.norm l)
end Claim
/-- Weights on the 240 components of an element: `W t a` weighs component 60 a + t. -/
abbrev Weights := Fin 60 → Zeta5
/-- Coefficient `i` of the weighted sum of the components of `v`. -/
def weigh (W : Weights) (v : Parts) (i : Fin 256) : ℤ := ∑ a, ∑ t, W t a * v a ⟨256 * t + i, by omega⟩
/-- 385 times the element that is dual to the weights under the trace to ℤ[X]: the sum of the images of `dual W * y` under
the 240 maps that fix X is 385 times the weighted sum of the components of `y`. For a root of order p, the power p - u
is the inverse of the power u. -/
def dual (W : Weights) : RingSk := ∑ a, ∑ t, W t a • ((RingSk.zeta5 ^ (5 - 2 ^ a.val % 5) - 1) *
  (RingSk.ofOk zeta7 ^ (7 - 3 ^ (t.val / 10) % 7) - 1) * (RingSk.ofOk zeta11 ^ (11 - 2 ^ (t.val % 10) % 11) - 1))
/-- The dual values of the weights at each embedding, divided by π ^ 4. -/
def lam (W : Weights) (σ : Emb) : ℂ := σ (dual W) / 385 / σ Rows.tp ^ 4
/-- The cofactor P ^ 4 / π ^ 4, which is the fourth power of the image of π under ζ₅ ↦ ζ₅². -/
def cof : RingSk := five (fourthPower tpBar)
/-- A ciphertext modulo `Q` that carries `v` shows the values `x` modulo P ^ 4 under the weights `W`, at the places in
`I`. Here `m` is any element with `Q m` equal to `-cof v` modulo P ^ 4. Used in the proof alone. -/
def Shows (W : Weights) (Q : ℕ) (v : RingSk) (I : Set (Fin 256)) (x : Fin 256 → ℤ) : Prop :=
  ∀ m, (P4 : RingSk) ∣ cof * v + Q * RingSk.element m → ∀ i ∈ I, weigh W m i ≡ x i [ZMOD P4]
end Graupel.Proof.Noise
