import Ml87.Glaze.Centred.Statement.Names
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
-- A copy of `Glaze.Centred.Statement.Files` at the constants of ML-DSA-87.
/-! # The centred row: what a file does

Lemmas N1 and N5 (a) of proofs/glaze-centred.md, and controls. The bounds on forgery hold for each string as a file. These claims say what a true file gives, what a file of another key gives, what a pass of the
test shows, and why a file must be fixed before the sum opens. No claim bounds the Gram-Schmidt lengths of a basis, so none shows a file that centres.
No claim bounds the rate at which signatures pass the format. -/
noncomputable section
namespace Glaze.Game.Named
open Common hiding Vec
open Common.KeyOnly Function Classical JointTest
open Finset hiding image

/-- The product `A₀₀ y`. -/
def corner (A : Mat) (y : Fin 256 → ℤ) : Fin 256 → Fq := rowZero (onColumn A y)
/-- The row `b_j = (U_j, 14 Y_j)`. -/
def basisRow (F : File) (U : ℕ → Fin 256 → ℤ) (j : ℕ) : EuclideanSpace ℝ (Fin 256 ⊕ Fin 256) := WithLp.toLp 2 (Sum.elim (U j ·) fun p => 14 * F.y j p)
/-- The coordinate of `v` along the Gram-Schmidt vector `b*_j` of these rows. -/
def along (F : File) (U : ℕ → Fin 256 → ℤ) (j : ℕ) (v : EuclideanSpace ℝ (Fin 256 ⊕ Fin 256)) : ℝ :=
  let b := InnerProductSpace.gramSchmidt ℝ (basisRow F U) j; Inner.inner ℝ b v / ‖b‖ ^ 2
/-- The file is true for the matrix: it comes from a basis of the lattice `L`. The rows lie in `L`, their second halves give all integer vectors, and an integer matrix `D'` combines them to `(q e_i, 0)`.
So the 512 rows generate `L`. Dual is `D'` modulo 16, and Mu holds `512 μ_ij` to a nearest integer. The first parts have no bound, so one file that reads no key but in Mu can be true for each matrix. -/
structure TrueFor (A : Mat) (F : File) (U : ℕ → Fin 256 → ℤ) : Prop where
  lattice : ∀ j < 512, ∀ p, (U j p : Fq) = 16 * corner A (F.y j ·) p
  spans : ∀ v : Fin 256 → ℤ, ∃ c : ℕ → ℤ, ∀ p : Fin 256, ∑ j ∈ range 512, c j * F.y j p = v p
  dual : ∃ D : ℕ → Fin 256 → ℤ, (∀ j < 512, ∀ i : Fin 256, F.dual j i = D j i % 16) ∧
    ∀ i p : Fin 256, ∑ j ∈ range 512, D j i * U j p = (if p = i then q else 0) ∧ ∑ j ∈ range 512, D j i * F.y j p = 0
  mu : ∀ j < 192, ∀ i ∈ Ioo j 512, |F.mu j i - 512 * along F U j (basisRow F U i)| ≤ 1 / 2
/-- **Lemma N1**, but for its last sentence. Let the file be true, and let no sum wrap in step 4 of Centre. Then the shift is exact, and `16 (w + A₀₀ y)` lies within `129 q/4096` of `r = ∑ g_j U_j/16` modulo `q`.
It bounds no length of `U` or of `r`, so it does not show that the sum is short. -/
def Centres : Prop := ∀ A F U, TrueFor A F U → ∀ w : Fin 256 → Fq, let g := F.coordinates w
  (∀ p : Fin 256, |∑ j ∈ range 512, g j * F.y j p| < 2 ^ 23) → ∀ p : Fin 256, 16 * F.centre w p = ∑ j ∈ range 512, g j * F.y j p ∧
    ∃ z : ℤ, (z : Fq) = 16 * (w p + corner A (F.centre w) p) ∧ 256 * |16 * z - ∑ j ∈ range 512, g j * U j p| ≤ 129 * q
/-- **The last sentence of lemma N1.** Let the file be true, and let the new value of `g_j` in step 3 of Centre fit its 16 bits, so that no value wraps at row `j`. Then the coordinate of `∑ g_i b_i/16` along `b*_j` is small. -/
def Planes : Prop := ∀ A F U, TrueFor A F U → ∀ w : Fin 256 → Fq, let g := F.coordinates w
  ∀ j < 192, |F.start w j - 16 * ((512 * F.start w j + ∑ i ∈ Ioo j 512, F.mu j i * g i + 4096) / 2 ^ 13)| < 2 ^ 15 →
    |along F U j (∑ i ∈ range 512, (g i / 16 : ℝ) • basisRow F U i)| ≤ 1 / 2 + ∑ i ∈ range 512, |(g i : ℝ)| / 2 ^ 14
/-- **Witness.** Each matrix has a true file of 619,072 bytes. In the proof it comes from the plain basis, and it is not reduced. -/
def TrueExists : Prop := ∀ A, ∃ s : Bytes, s.length = 619072 ∧ ∃ U, TrueFor A (.read s) U
/-- **Control: a file of another key centres nothing.** Let the file and `w` be fixed before the entry `A₀₀` is drawn. Unless the offset is zero, each coefficient of `w + A₀₀ y` is uniform modulo `q`. -/
def AnotherKey : Prop := ∀ (s : Bytes) (w : Fin 256 → Fq), let y := (File.read s).centre w; y ≠ 0 → ∀ p,
  (Common.unif Mat).map (fun A => w p + corner A y p) = Common.unif Fq
/-- **Control: a file that is named late sets the offset.** For each key, each opened sum and each short polynomial `u`, some file makes the first entry of the offset a rotation of `u`. So a file chosen after the sum opens
gives more than `2⁵⁶⁰⁰` offsets, where a fixed file gives 4,096 for each row 0 of the sum. This shows many offsets and no forgery. -/
def LateFile : Prop := ∀ T dev k x (u : Fin 256 → ℤ), (∀ p, |u p| < 2 ^ 21) → ∃ s : Bytes, s.length = 619072 ∧ ∃ e, ∀ p : Fin 256,
  (Rules.centred T dev (.read s)).offset k x (p.castLE (by norm_num)) = turn e u p
/-- **The count in lemma N2 (c).** Under a fixed file each row 0 of the opened sum has at most 4,096 offsets. This holds by the type of `Rules`. -/
def FewOffsets : Prop := ∀ (R : Rules) k (a : Fin 256 → ZMod (2 ^ 11)), ({u | ∃ x, rowZero (trim R.ten x) = a ∧ R.offset k x = u} : Set _).ncard ≤ 2 ^ 12
/-- The chance that one trial passes, on fresh values, where `g` answers the verifier's hash. -/
def trialRate (σ : Row) (R : Rules) (a : Rho × Mat) : ℝ := (Env.random fun | .inl _ => Common.unif Out | .inr z => Ora₇.law z).Pr do
  (·.1) <$> trial σ R a (← sample (Ora₇.law (.trial 0 [] 0)))
/-- **Lemma N5 (a), for one file.** A file on which a trial passes with a chance `p` under `a = bar/4096` passes the test with a chance of at most `exp(-4096 D(a ‖ p))`. The last term pays for
equal values of `μ` and for equal commitment hashes in two trials. -/
def TestBounds : Prop := ∀ (σ : Row) R a bd, let p := trialRate σ R a; let b : ℝ := σ.bar / 4096; 0 < p → p < b → b < 1 →
  (Env.random fun | .inl _ => Common.unif Out | .inr z => Ora₇.law z).Pr ((· ≠ none) <$> rate σ R a bd) ≤
    Real.exp (-4096 * (b * Real.log (b / p) + (1 - b) * Real.log ((1 - b) / (1 - p)))) + 2⁻¹ ^ 468

end Glaze.Game.Named
