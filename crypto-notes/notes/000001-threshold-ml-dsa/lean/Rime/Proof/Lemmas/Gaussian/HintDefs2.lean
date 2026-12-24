import Rime.Proof.Lemmas.Binding.Mat
import Rime.Proof.Lemmas.Binding.SmInst
import Rime.Proof.Lemmas.Gaussian.HintDefs
import Rime.Proof.Lemmas.Hints.H3
import Rime.Proof.Lemmas.Hints.RoundH3
import Rime.Proof.Lemmas.Hints.Smooth
import Rime.Proof.Lemmas.Renyi.Resp
/-! # Lemmas on Gaussians over lattices: definitions and statements -/
open Rime.Lemmas.Binding Rime.Lemmas.Hints Rime.Lemmas.Hybrids

open scoped ENNReal BigOperators Classical Matrix
open MeasureTheory ProbabilityTheory

namespace Rime.Lemmas.GaussianHints
open Rime.Lemmas.Binding (Ex ind)
open Rime.Lemmas.GadgetBinding (piPMF prodPMF cellLaw mass openW)
open Common (Fq)
open Common.Smoothing (Rq rmul)
open Rime.Lemmas.GadgetBinding.Fresh (nq ternary)
open Rime.Lemmas.Hybrids (DG wP cond SR nsq rho Nd)
open Rime.Lemmas.Hints (delta r0 RR N intE)
open Rime.Lemmas.Renyi.Resp (e1 etaPlus gPlus kappa dF psiF)
open Rime.Lemmas.Ring

def Within {α : Type} (F : ℝ≥0∞) (p q : PMF α) : Prop := ∀ a, p a ≤ F * q a ∧ q a ≤ F * p a
/-- The map smooths at the deviations s: the Gaussian mass of the dual lattice off zero is at most ε. -/
def Good {ι G : Type} [Fintype ι] [AddCommGroup G] (Ab : (ι → ℤ) →+ G) (s : ι → ℝ) (ε : ℝ) : Prop :=
  eps Ab s ≤ ENNReal.ofReal ε
def Flat {Ω X : Type} (P : PMF Ω) (φ : Ω → X) (e : ℝ≥0∞) : Prop := ∀ x x', P.map φ x ≤ e * P.map φ x'

def DGeq : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (s : ι → ℝ) (hs : ∀ i, 0 < s i),
  (∀ m, DG s m = Dpmf s m hs) ∧ DG s 0 = gaussPMF hs ∧
    ∀ m, DG s m = DM (Matrix.diagonal fun i => s i ^ 2) m

def SmoothA : Prop :=
  ∀ (ι G : Type) [Fintype ι] [DecidableEq ι] [AddCommGroup G] [Fintype G] (Ab : (ι → ℤ) →+ G) (s : ι → ℝ) (ε : ℝ)
    (S : Matrix ι ι ℝ) (m : ι → ℝ), Function.Surjective Ab → (∀ i, 0 < s i) → 0 ≤ ε → Good Ab s ε →
    (S - Matrix.diagonal fun i => s i ^ 2).PosSemidef →
    (∀ w, ∑' z : ι → ℤ, (if Ab z = w then ENNReal.ofReal (pdfM S fun i => z i - m i) else 0) ∈
      Set.Icc (ENNReal.ofReal ((1 - ε) / Fintype.card G)) (ENNReal.ofReal ((1 + ε) / Fintype.card G))) ∧
    ∑' z : ι → ℤ, ENNReal.ofReal (pdfM S fun i => z i - m i) ∈
      Set.Icc (ENNReal.ofReal (1 - ε)) (ENNReal.ofReal (1 + ε))

def FlatFacts : Prop :=
  (∀ (ι G : Type) [Fintype ι] [DecidableEq ι] [AddCommGroup G] [Fintype G] (Ab : (ι → ℤ) →+ G) (s s' m : ι → ℝ)
    (ε : ℝ), Function.Surjective Ab → (∀ i, 0 < s i ∧ s i ≤ s' i) → 0 ≤ ε → ε < 1 → Good Ab s ε →
    Flat (DG s' m) Ab (ENNReal.ofReal (e1 ε))) ∧
  (∀ (M X : Type) [AddCommGroup M] [AddCommGroup X] (Ab : M →+ X) (Px Pg : PMF M) (o : X) (e : ℝ≥0∞),
    Flat Px Ab e → Flat (prodPMF Px Pg) (fun w => Ab (w.1 + w.2) + o) e) ∧
  (∀ (Ω X : Type) [Fintype X] [Nonempty X] (P : PMF Ω) (φ : Ω → X) (e : ℝ≥0∞), 1 ≤ e → Flat P φ e →
    Within e (P.map φ) (PMF.uniformOfFintype X)) ∧
  (∀ (Ω X : Type) [AddCommGroup X] [Fintype X] (P : PMF Ω) (φ : Ω → X) (ε : ℝ≥0∞), Flat P φ (1 + ε) →
    GadgetBinding.Smooth P φ ε)

def ConvB : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (a b m m' : ι → ℝ) (r : ℝ), 2 ≤ r → (∀ i, 0 < a i ∧ 0 < b i) →
    (∀ i, r ≤ a i * b i / √(a i ^ 2 + b i ^ 2)) →
    Within (ENNReal.ofReal (Real.exp (Fintype.card ι * (4.01 * delta r))))
      ((prodPMF (DG a m) (DG b m')).map fun w => w.1 + w.2) (DG (fun i => √(a i ^ 2 + b i ^ 2)) (m + m'))

def Peel : Prop :=
  ∀ (ι G κ : Type) [Fintype ι] [DecidableEq ι] [AddCommGroup G] [Fintype G] [Fintype κ] [DecidableEq κ]
    (Ab : (ι → ℤ) →+ G) (s0 s : ι → ℝ) (ε : ℝ) (v : Option κ → ι → ℝ) (o : Option κ → G)
    (Y : Option κ → Finset G) (hY : ∀ j, (Y j).Nonempty), Function.Surjective Ab →
    (∀ i, 0 < s0 i ∧ 0 < s i ∧ s0 i ^ 2 ≤ s i ^ 2 / 2) → 0 ≤ ε → ε < 1 → Good Ab s0 ε →
    Within (ENNReal.ofReal (e1 ε) ^ (Fintype.card κ + 1))
      ((piPMF fun j => Hybrids.cond (DG s (-v j)) fun r => Ab r - o j ∈ Y j).map
        fun r => (fun j : κ => Ab (r (some j)) - o (some j), ∑ j, r j))
      ((piPMF fun j : κ => PMF.uniformOfFinset (Y (some j)) (hY _)).bind fun p =>
        (Hybrids.cond (DG (fun i => √((Fintype.card κ : ℝ) + 1) * s i) (-∑ j, v j))
          fun r => Ab r - ∑ j, o j - ∑ j, p j ∈ Y none).map fun r => (p, r))

def OneHint : Prop :=
  ∀ (ι G : Type) [Fintype ι] [DecidableEq ι] [AddCommGroup G] [Fintype G] [MeasurableSpace G]
    [MeasurableSingletonClass G] (Ab : (ι → ℤ) →+ G) (p h a : ι → ℝ), Fintype.card ι ≤ 3840 →
    (∀ i, 0 < p i ∧ 0 < h i ∧ 0 < a i ∧ 1 / a i ^ 2 = 1 / p i ^ 2 + 1 / h i ^ 2 ∧ 4 ≤ p i ^ 2 - a i ^ 2) →
    let F := ENNReal.ofReal (Real.exp ((2 : ℝ) ^ (-(98.5 : ℝ))))
    let K := H3d.mapK Ab h a (smOf p a)
    (H3d.realLaw p h).map (Prod.map Ab id) ≤ F • (H3d.inReal Ab a).bind K ∧
      (H3d.inReal Ab a).bind K ≤ F • (H3d.realLaw p h).map (Prod.map Ab id) ∧
      (H3d.inIdeal (H3.unif G) a).bind K =
        (H3.unif G).prod ((H3d.simLaw h a (smOf p a)).map Prod.snd)

noncomputable def xiS {ι : Type} [Fintype ι] (σ v z : ι → ℝ) : ℝ := -(∑ i, z i * v i / σ i ^ 2) / √(nsq σ v)
def Major : Prop :=
  ∀ (ι G : Type) [Fintype ι] [DecidableEq ι] [AddCommGroup G] [Fintype G] (Ab : (ι → ℤ) →+ G) (σ v u : ι → ℝ)
    (ω ε M α χ : ℝ) (w : G), Function.Surjective Ab → (∀ i, 0 < σ i) → v ≠ 0 → 0 < ω → ω < 1 → 0 ≤ ε → 0 < M →
    0 ≤ α → Good Ab (fun i => ω * σ i) ε →
    let b := √(nsq σ v)
    ∑' z : ι → ℤ, (if Ab z = w then
        ENNReal.ofReal (dF b (xiS σ v (fun i => z i - u i) - χ) * Nd σ fun i => z i - u i) else 0) ≤
      ENNReal.ofReal ((1 + ε) / Fintype.card G * (M * etaPlus (1 - ω ^ 2) b χ M)) ∧
    ∑' z : ι → ℤ, (if Ab z = w then
        ENNReal.ofReal (psiF α b (xiS σ v (fun i => z i - u i) - χ) * Nd σ fun i => z i - u i) else 0) ≤
      ENNReal.ofReal ((1 + ε) / Fintype.card G * (M * gPlus (1 - ω ^ 2) α b χ M))

noncomputable def aT {ι : Type} [Fintype ι] (σ v : ι → ℝ) (M : ℝ) (x : ι → ℤ) : ℝ :=
  Hybrids.rho σ (fun i => x i + v i) / (M * Hybrids.rho σ fun i => x i)
/-- etaPlus at the threshold kappa for M and b, and at the fraction 1 - ω² of the variance that is left after smoothing. -/
noncomputable def mP (ω M b : ℝ) : ℝ := etaPlus (1 - ω ^ 2) b (kappa M b) M
/-- gPlus at the same threshold and fraction, for the order α. -/
noncomputable def gP (ω α M b : ℝ) : ℝ := gPlus (1 - ω ^ 2) α b (kappa M b) M
/-- The factor e1 times M times the sum of two losses of the accept test: the bound mP on the mass that is lost where the
ratio of densities passes M, and the error d0 of the test. -/
noncomputable def dBar (ε ω M d0 b : ℝ) : ℝ := e1 ε * M * (mP ω M b + d0)
/-- A bound on the relative distance of the chance to accept from 1 / M. -/
noncomputable def yOf (ε ω M d0 b : ℝ) : ℝ := 3 * ε + e1 ε * dBar ε ω M d0 b
/-- A bound on the Rényi moment of order α, less 1, of the accept bit against a coin of bias 1 / M. -/
noncomputable def fF (ε ω α M d0 b : ℝ) : ℝ :=
  α ^ 2 * Real.exp (α * (yOf ε ω M d0 b * max 1 (1 / (M - 1)))) * yOf ε ω M d0 b ^ 2 / (2 * (M - 1))
/-- A bound on the Rényi moment of order α, less 1, of an accepted response against the ideal one. -/
noncomputable def fR (ε ω α M d0 b : ℝ) : ℝ :=
  Real.exp (2 * α * dBar ε ω M d0 b) * e1 ε * M * (gP ω α M b + α ^ 2 * d0 ^ 2 * M * Real.exp (b ^ 2) / 2)

noncomputable def prA (k l : ℕ) (E : Mat k l → Prop) : ℝ≥0∞ :=
  Ex (PMF.uniformOfFintype (Mat k l)) fun A => ind (E A)

def GoodNum : Prop :=
  prA 8 7 (fun A => ¬ Good (Abar A) (blk 8 7 (√32 * 941) 941) ((2 : ℝ) ^ (-110 : ℤ))) ≤ 2⁻¹ ^ 290 ∧
  ∀ V2 : ℝ, 6 * 10 ^ 7 ≤ V2 →
    prA 8 7 (fun A => ¬ Good (Abar A) (blk 8 7 √(32 * V2 / 2) √(V2 / 2)) ((2 : ℝ) ^ (-400 : ℤ))) ≤ 2⁻¹ ^ 9000

def Y80 : Finset (Fin 7 × Fin 256 → ℤ) := ternary _ 80
def actA {k l : ℕ} (A : Mat k l) (y : Fin l × Fin 256 → ℤ) : Vq k := matA A *ᵥ fun p => (y p : Fq)
def Close {k : ℕ} (B : ℤ) (e : ℕ) (v : Vq k) : Prop := {p | ¬ nq (v p) ≤ B}.ncard ≤ e
def FreshA (A : Mat 8 7) : Prop :=
  ∀ y ∈ Y80, ∀ y' ∈ Y80, Close (2 * 261888 + 512) 8 (actA A (y - y')) → y = y'
def Fresh : Prop :=
  prA 8 7 (fun A => ¬ FreshA A) ≤ 2⁻¹ ^ 3800 ∧ 2 ^ 546 < Y80.card ∧
  ∀ (A : Mat 8 7) (κ : Type) (Sh : Finset κ) (x : κ → Vq 8), FreshA A →
    (Y80.filter fun y => ∃ s ∈ Sh, Close (261888 + 256) 4 (x s + actA A y)).card ≤ Sh.card

end Rime.Lemmas.GaussianHints
