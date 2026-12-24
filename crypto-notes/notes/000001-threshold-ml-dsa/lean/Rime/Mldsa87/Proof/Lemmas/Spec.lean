import Rime.Mldsa87.Model.StampedRows
import Rime.Mldsa87.Proof.Commitments.Spec
import Rime.Mldsa87.Proof.Figures.Defs
import Rime.Mldsa87.Proof.Lemmas.Part3TokLin
import Rime.Mldsa87.Proof.Lemmas.TokenRingSpec
import Rime.Mldsa87.Proof.Problems
/-! # Lemmas on lattices and laws under the stamped form

The opening of a cell, samples of MLWE one column at a time, the map from an instance of MLWE to columns with hints,
and facts on good matrices, offsets and Narrow at the shape (8, 7). -/
open Common Rime.Lemmas.GaussianHints Rime.Lemmas.Hints Rime.Lemmas.Hybrids Rime.Mldsa87
noncomputable section
namespace Rime.Lemmas.OneRound.Lat
open Classical Function MeasureTheory
open scoped ENNReal
open Rime.Lemmas.Binding (Ex ind)
open Rime.Lemmas.GadgetBinding (piPMF prodPMF cellLaw)
open Rime.Lemmas.Hybrids (cond wP DG)
open Rime.Lemmas.Hints (Gd)
open Rime.Lemmas.GaussianHints (Within Flat smOf)
open Rime.Lemmas.Tokens (Wd hkL resid2)
open Rime.Lemmas.OneRound.Tok (unif bias mix Challenge)
/-- The factor exp x. -/
def expo (x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp x)

section opening
variable {Ω U D K : Type} [Inhabited Ω] [Fintype U] [Nonempty U] [Fintype K]
/-- The ideal law of an opening at the cell d: uniform digits u, a failure with the chance φ, and else a value from P
given that its cell under u is d. -/
def late (P : PMF Ω) (cell : Ω → U → D) (φ : ℝ) (d : D) : PMF (U × Option Ω) :=
  (Tok.unif U).bind fun u => Tok.mix φ (PMF.pure (u, none)) ((Hybrids.cond P fun r => cell r u = d).map fun r => (u, some r))
/-- The digits of all attempts, and their values if no attempt failed. -/
def stack (p : K → U × Option Ω) : (K → U) × Option (K → Ω) :=
  (fun k => (p k).1, if ∀ k, (p k).2.isSome then some fun k => (p k).2.getD default else none)
/-- The first success among k tries. -/
def firstOf {β : Type} (t : PMF (Option β)) : ℕ → PMF (Option β)
  | 0 => PMF.pure none
  | k + 1 => t.bind fun o => o.elim (firstOf t k) fun x => PMF.pure (some x)
/-- k tries and one coin, which brings the chance of failure to φ if a try succeeds at the rate s₀. A failure gives new
digits. -/
def cut (t : PMF (Option (U × Ω))) (ν : PMF U) (s₀ φ : ℝ) (k : ℕ) : PMF (U × Option Ω) :=
  (firstOf t k).bind fun o => (bias (1 - (1 - φ) / (1 - (1 - s₀) ^ k))).bind fun stop =>
    match o, stop with
    | some x, false => PMF.pure (x.1, some x.2)
    | _, _ => ν.map (·, none)
end opening
/-- The cut is within a small factor of the ideal law, if the digits of a success have nearly the law ν, the rate is near
s₀, and (1 - s₀)^k ≤ φ ≤ 1/2. -/
def Cuts : Prop := ∀ (U Ω : Type) [Inhabited U] [Inhabited Ω] (t : PMF (Option (U × Ω))) (π : PMF (U × Ω)) (ν : PMF U)
  (s s₀ φ ep : ℝ) (k : ℕ), 0 ≤ s → (∀ x, t (some x) = ENNReal.ofReal s * π x) → Within (expo ep) (π.map Prod.fst) ν →
  s ≤ Real.exp ep * s₀ → s₀ ≤ Real.exp ep * s → s₀ ≤ 15 / 16 → (1 - s₀) ^ k ≤ φ → φ ≤ 1 / 2 → 0 ≤ ep → 32 * k * ep ≤ 1 →
  Within (expo (ep * (1 + 64 * k))) (cut t ν s₀ φ k)
    (ν.bind fun u => Tok.mix φ (PMF.pure (u, none)) ((Hybrids.cond π (·.1 = u)).map fun x => (u, some x.2)))
/-- K attempts that fail independently with the chance φ have the ideal law at 1 - (1 - φ)^K, and distances add up. -/
def Stacks : Prop := ∀ (Ω U D K : Type) [Inhabited Ω] [Fintype U] [Nonempty U] [Fintype K] [DecidableEq K],
  (∀ (P : PMF Ω) (cell : Ω → U → D) (φ : ℝ) (d : K → D), 0 ≤ φ → φ ≤ 1 → (∀ k u, ∃ r, P r ≠ 0 ∧ cell r u = d k) →
    (piPMF fun k => late P cell φ (d k)).map stack =
      late (piPMF fun _ => P) (fun r u k => cell (r k) (u k)) (1 - (1 - φ) ^ Fintype.card K) d) ∧
  ∀ p q : K → PMF (U × Option Ω), Rime.tv ((piPMF p).map stack) ((piPMF q).map stack) ≤ ∑ k, Rime.tv (p k) (q k)
/-- Maps on finite uniform coins come as near as one likes to finitely many laws. This gives a sampler as a table, with no
bound on its size. -/
def Coins : Prop := ∀ (ι β : Type) [Finite ι] (p : ι → PMF β) (δ : ℝ≥0∞), 0 < δ →
  ∃ (n : ℕ) (f : ι → Fin (n + 1) → β), ∀ i, Rime.tv (p i) ((Tok.unif (Fin (n + 1))).map (f i)) ≤ δ

section samples
variable {𝒜 Ω G : Type} [Fintype G] [Nonempty G] {m : ℕ} (ν : PMF 𝒜) (P : PMF Ω) (φ : 𝒜 → Ω → G)
/-- The signed gap of a test between a sample and a uniform value. -/
def gapOne (test : 𝒜 → G → ℝ≥0∞) : ℝ :=
  (Ex ν fun A => Ex P fun r => test A (φ A r)).toReal - (Ex ν fun A => Ex (Tok.unif G) (test A)).toReal
/-- A test of m columns as a test of column i, with uniform columns before it and samples after it. -/
def atColumn (test : 𝒜 → (Fin m → G) → ℝ≥0∞) (i : Fin m) (A : 𝒜) (y : G) : ℝ≥0∞ :=
  Ex (piPMF fun j => if j < i then Tok.unif G else P.map (φ A)) fun D => test A (update D i y)
/-- One test for a weighted sum of tests. -/
def joined {ι : Type} (I : Finset ι) (w : ι → ℝ) (test : ι → 𝒜 → G → ℝ≥0∞) (A : 𝒜) (y : G) : ℝ≥0∞ :=
  ∑ i ∈ I, ENNReal.ofReal (|w i| / ∑ j ∈ I, |w j|) * if 0 ≤ w i then test i A y else 1 - test i A y
end samples
/-- A signed sum of gaps is a multiple of the gap of the joined test. -/
def Joins : Prop := ∀ (𝒜 Ω G ι : Type) [Fintype G] [Nonempty G] (ν : PMF 𝒜) (P : PMF Ω) (φ : 𝒜 → Ω → G) (I : Finset ι)
  (w : ι → ℝ) (test : ι → 𝒜 → G → ℝ≥0∞), (∀ i A y, test i A y ≤ 1) →
  ∑ i ∈ I, w i * gapOne ν P φ (test i) = (∑ i ∈ I, |w i|) * gapOne ν P φ (joined I w test)
/-- The gap on m columns is the sum of the gaps on single columns. -/
def Columns : Prop := ∀ (𝒜 Ω G : Type) [Fintype G] [Nonempty G] (m : ℕ) (ν : PMF 𝒜) (P : PMF Ω) (φ : 𝒜 → Ω → G)
  (test : 𝒜 → (Fin m → G) → ℝ≥0∞), (∀ A D, test A D ≤ 1) →
  gapOne ν (piPMF fun _ => P) (fun A R i => φ A (R i)) test = ∑ i, gapOne ν P φ (atColumn P φ test i)

section challenge
variable {ι G Kt U : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup G] [Fintype G] [MeasurableSpace G]
  [MeasurableSingletonClass G] [Fintype Kt] [DecidableEq Kt] {m n : ℕ} (Ab : (ι → ℤ) →+ G)
/-- Adds a rounded real Gaussian to the secret of a sample, and keeps the fractions. -/
def rounded (a a₀ : ι → ℝ) (y : G) : Measure ((ι → ℝ) × G) :=
  (Gd 0 (smOf a a₀)).map fun e => (H3d.frac e, y + Ab (H3d.rnd e))
/-- One shared column before the gadget, with its hint on the reals. -/
def column (w : Wd ι) (a₀ : ι → ℝ) (y : G) : Measure (G × (ι → ℝ)) :=
  (rounded Ab w.a a₀ y).bind (H3d.mapK Ab w.sh w.a (smOf w.sS w.a))
/-- The law of a draw from k c, where c is drawn from the measure μ. -/
def mean {C β : Type} [MeasurableSpace C] [Inhabited β] (μ : Measure C) (k : C → PMF β) : PMF β :=
  wP fun b => ∫⁻ c, k c b ∂μ
/-- The challenge from m samples: the shared columns with the gadget added, and a rounded hint on the mixed columns of
each commitment whose digits pass. No real number leaves this law. -/
def challenge (w : Wd ι) (a₀ : ι → ℝ) (mul : U → Fin m → Matrix ι ι ℤ) (ok : (Kt → U) → Prop) (gad y : Fin m → G) :
    Tok.Challenge n (Fin m → ι → ℤ) (Kt → U) (Fin m → G) (Kt → ι → ℤ) := fun q =>
  letI : Inhabited G := ⟨0⟩
  mean (Measure.pi fun j => column Ab w a₀ (y j)) fun c =>
    (piPMF fun θ => if ok (q θ).2 then hkL w mul (fun j => WithLp.toLp 2 (c j).2) (q θ).1 (q θ).2 else PMF.pure 0).map
      fun h => (fun j => (c j).1 + gad j, h)
end challenge
/-- The conditions on widths for rounded. -/
def Room {ι : Type} (a a₀ : ι → ℝ) : Prop := ∀ i, 2 ≤ a₀ i ∧ 0 < a i ∧ 2 * a i ≤ a₀ i * √(a i ^ 2 - a₀ i ^ 2)
def Rounds : Prop := ∀ (ι G : Type) [Fintype ι] [DecidableEq ι] [AddCommGroup G] [Fintype G] [MeasurableSpace G]
  [MeasurableSingletonClass G] (Ab : (ι → ℤ) →+ G) (a a₀ : ι → ℝ), Fintype.card ι ≤ 3840 → Room a a₀ →
  let real := ((DG a₀ 0).map Ab).toMeasure.bind (rounded Ab a a₀)
  let F := expo (2 ^ (-99.9 : ℝ))
  H3d.inReal Ab a ≤ F • real ∧ real ≤ F • H3d.inReal Ab a ∧
    (Tok.unif G).toMeasure.bind (rounded Ab a a₀) = H3d.inIdeal (Tok.unif G).toMeasure (smOf a a₀)
def Hints : Prop := OneHint
/-- On real samples, the columns with the hints of any one commitment are within a small factor of real columns and hints,
if its digits pass and leave room for the noise (resid2 is positive semidefinite). On uniform samples the gadget
leaves no trace. -/
def Challenges : Prop := ∀ (ι G Kt U : Type) [Fintype ι] [DecidableEq ι] [AddCommGroup G] [Fintype G] [MeasurableSpace G]
  [MeasurableSingletonClass G] [Fintype Kt] [DecidableEq Kt] (m n : ℕ) (Ab : (ι → ℤ) →+ G) (w : Wd ι) (a₀ : ι → ℝ)
  (mul : U → Fin m → Matrix ι ι ℤ) (ok : (Kt → U) → Prop) (gad : Fin m → G) (q : Fin n → (Fin m → ι → ℤ) × (Kt → U)),
  Fintype.card ι ≤ 3840 → Room w.a a₀ →
  (∀ θ, ok (q θ).2 → (resid2 w mul (q θ).2).PosSemidef → Within (expo (m / 2 ^ 98 + Fintype.card Kt / 2 ^ 238))
    (((piPMF fun _ => (DG a₀ 0).map Ab).bind fun y => challenge Ab w a₀ mul ok gad y q).map fun p => (p.1, p.2 θ))
    ((piPMF fun _ => DG w.sS 0).bind fun R => (piPMF fun _ => DG w.sf 0).map fun g =>
      (fun j => Ab (R j) + gad j, fun k => ∑ j, (mul ((q θ).2 k) j).mulVec (R j + (q θ).1 j) + g k))) ∧
  ((Tok.unif (Fin m → G)).bind fun y => challenge Ab w a₀ mul ok gad y q) =
    (Tok.unif (Fin m → G)).bind fun y => challenge Ab w a₀ mul ok 0 y q

open Rime.Mldsa87
open Common (Vec Fq modq)
/-- The matrix is smooth at half the variances of a core, with the error 2^-400, and no two offsets have close images
under it. -/
def Good (V : ℝ) (A : Mldsa87.Mat) : Prop := Constants.Smooth √(32 * V / 2) √(V / 2) (2 ^ (-400 : ℤ)) A ∧ FreshA A
/-- For V from 7,000,000 on, a uniform matrix fails Good with a chance of at most 2^-3799. -/
def Rare : Prop := ∀ V : ℝ, 7000000 ≤ V → Ex (Tok.unif Mldsa87.Mat) (fun A => ind (¬ Good V A)) ≤ 2⁻¹ ^ 3799
/-- There are more than 2^547 offsets, and on a matrix that gives no two offsets close images, at most 2^12 of them give
one string w₁. -/
def Fresh : Prop := 2 ^ 547 < Fintype.card Offsets ∧ ∀ (A : Mldsa87.Mat) hidden (v : Vec 8 Fq) w1, FreshA A →
  (Finset.univ.filter fun y : Offsets => (Mldsa87.cells A hidden (A.app (modq y.vec) + v)).w1 = w1).card ≤ 2 ^ 12
/-- The sum of two centred discrete Gaussians of variances S and P, with 4 (S + P) ≤ S P in each part, is near one
Gaussian. -/
def Sums : Prop := ∀ S₁ S₂ P₁ P₂ : ℝ, 0 < S₁ → 0 < S₂ → 0 < P₁ → 0 < P₂ → 4 * (S₁ + P₁) ≤ S₁ * P₁ → 4 * (S₂ + P₂) ≤ S₂ * P₂ →
  Within (expo (2 ^ (-98.5 : ℝ))) (Mldsa87.gauss₂ √(S₁ + P₁) √(S₂ + P₂))
    ((Mldsa87.gauss₂ √S₁ √S₂).bind fun r => (Mldsa87.gauss₂ √P₁ √P₂).map (r + ·))
/-- On a good matrix a core alone makes its cell near the law of cells, at any offset. -/
def Spreads : Prop := ∀ (V : ℝ) (A : Mldsa87.Mat) (o : Vec 8 Fq), 0 < V → Good V A →
  Within (ENNReal.ofReal (Renyi.Resp.e1 (2 ^ (-400 : ℤ))))
    ((Mldsa87.gauss₂ √(32 * V) √V).map fun x => encode 13 (Mldsa87.image A x + o)) (cellLaw (encode 13))
/-- The bound on the digits that Narrow guarantees, a little above the row's lam. -/
def lamPlus (ρ : Mldsa87.Row) : ℝ := let k : ℝ := min ρ.K ρ.m
  (√(ρ.lam + k * (3.5 * k + 3) / 2 ^ 11) + 0.005525 * √(ρ.K * (ρ.bases.map fun b : ℕ => (b : ℝ) ^ 2).sum)) ^ 2
/-- If Narrow holds, the matrix of digits has squared singular values of at most lamPlus at each root of X^256 + 1. -/
def Narrows : Prop := ∀ (ρ : Mldsa87.Row) (u : Fin ρ.K → Digits ρ), ρ.lam < 2 ^ 19 → narrow u = true →
  Binding.Ring.SpecOk (fun k a => (u k).poly a) (lamPlus ρ)
/-- The advantage of a program against MLWE is the size of the gap of its chance to accept. -/
def Named : Prop := ∀ (V₁ V₂ : ℝ) (B : Mldsa87.Mat × Vec 8 Fq → Closed Bool), mlwe V₁ V₂ B =
  |gapOne (Tok.unif Mldsa87.Mat) (Mldsa87.gauss₂ √V₁ √V₂) Mldsa87.image fun A y => ENNReal.ofReal (odds (B (A, y)))|
end Rime.Lemmas.OneRound.Lat
