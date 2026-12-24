import Graupel.Proof.GLawGSrcS1
import Graupel.Proof.GLawGVGModelSpec
import Graupel.Proof.GLawGVGNumGen
import Graupel.Proof.GLawGVUTabLaw
import Graupel.Proof.GLawGVXGate
import Graupel.Proof.Rejection.LDefs
open Graupel.Rejection Graupel.Rejection.Abstract
noncomputable section
namespace Graupel.Proof.Gate
open Mldsa.LawG Mldsa.LawG.Lb Mldsa.LawG.VG
open Graupel.Rejection.Abstract (Layout)
open Mldsa.LawG.Ad (srcS1)
open Mldsa.LawG.VU (LU Om)

def s0 : ℚ := 590295810358705659749 / 2 ^ 69
def sig : ℚ := 4722366482869645295857 / 2 ^ 72
def eps : ℚ := 80115 / 2 ^ 213

variable {ι : Type} [Fintype ι] [DecidableEq ι]
abbrev Hidden (ι : Type) := (ι → Bool) × (ι → Om)
abbrev source (U : Matrix ι ι ℝ) (σ : Signs ι) : Source (Hidden ι) ι := srcS1 LU rho U σ
def Gated {J V Λ : Type} [Fintype J] [DecidableEq J] [Fintype Λ] {Y : Layout ι J} (S : Source (Hidden ι) ι)
    (A : Tests Y V Λ (Hidden ι)) : Prop :=
  ∃ b Smax zt, 0 < b ∧ b ≤ 6115 / 100000 ∧ 43 / 5 * b ≤ Smax ∧ FairWithin S rho b Smax (84 / 5 * b) (5675 / 10000)
    (9602 / 10000) (3 / 2 ^ 45) (17 / 2 ^ 39) (33 / 2 ^ 38) (1 / 2 ^ 32) (1 / 2 ^ 50) (1 / 2 ^ 41) A zt

def TheoremG : Prop := ∀ (ι J V Λ : Type) [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J] [Countable V] [Fintype Λ]
  (Y : Layout ι J) (U : Matrix ι ι ℝ) (σ : Signs ι) (A : Tests Y V Λ (Hidden ι)),
  Fintype.card ι = 20480 → Fintype.card J ≤ 7 → Flat U → NearUniform σ → Gated (source U σ) A →
  Concl (source U σ) rho A 450 s0 sig eps

def Numbers : Prop := ∀ B M : ℕ, M ≤ 2 ^ 60 →
  ((s0 : ℝ) ^ min B M * sig ^ M) ^ (1 / 450 : ℝ) ≤ 2 ^ (0.115 : ℝ) ∧ (min B M : ℕ) * (eps : ℝ) ≤ 2 ^ (-136.7 : ℝ)

def consts : Fin 17 → ℚ := ![24 / 10 ^ 17, 2247 / 10 ^ 15, 61174670 / 10 ^ 12, 25 / 10 ^ 15, 28 / 10 ^ 12,
  10273812 / 10 ^ 7, 0, 0, 34 / 10 ^ 12, 34 / 10 ^ 12, 34 / 10 ^ 12, 64829420000, 34 / 10 ^ 12, 1 / 2 ^ 51,
  1 / 2 ^ 35, 1 / 2 ^ 32, 45 / 10 ^ 14]
def bounds (c : ℝ) : ℕ → ℝ := Cof consts ((36052479040 - 2771423214 - 85377888) / natUnits) c
def Scale (c : ℝ) : Prop := 0 < c ∧ c ≤ (1 + 1 / 2 ^ 15) / (natUnits * (1 - Real.exp (-(769 ^ 4 / natUnits))))

def Model : Prop := ∀ (ι J V : Type) [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J] [Countable V]
  (Y : Layout ι J) (U : Matrix ι ι ℝ) (σ : Signs ι) (q : ℤ → ℝ) (K : ℕ) (Z : Band K) (dS : Fin K → ℂ)
  (W : Use Y V (Hidden ι) signingPlan) (tilt c : ℝ),
  Fintype.card ι = 20480 → Fintype.card J ≤ 7 → Flat U → NearUniform σ → Scale c →
  GateNumV2 signingPlan q Z dS W (source U σ) rho natUnits tilt shiftCap (263 / 500) (84 / 5 * shiftCap) (bounds c) (3 / 2 ^ 35) →
  Gated (source U σ) (W.acts _ q (source U σ)) ∧
  ∀ (Ξ M : Type) [Fintype Ξ] [Fintype M] (S : Source Ξ ι) (Sp : Split Y S (source U σ) M) (A : Tests Y V _ Ξ),
    Avg Y S _ Sp A (W.acts _ q (source U σ)) → (∀ j a ξ, ∑ l, (A.pa j a l ξ + A.pr j a l ξ) = 1) →
    Concl S rho A 450 s0 sig eps

end Graupel.Proof.Gate
