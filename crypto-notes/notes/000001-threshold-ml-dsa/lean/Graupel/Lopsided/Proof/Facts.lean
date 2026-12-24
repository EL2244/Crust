import Graupel.Lopsided.Statement
import Graupel.Proof.GLawGVGPlan
import Graupel.Proof.GPlanHead
import Graupel.Proof.HeadSpec
/-! # The facts on the noise that the fit reads, at the lopsided key's constants -/
noncomputable section
namespace Graupel.Lopsided
open Finset Real Common Graupel.Rejection Mldsa.LawG.VG
open Graupel.Proof.Head hiding Band
open Graupel.Proof.Gate (Scale)
open Graupel.Rejection.Abstract (rho)
set_option maxRecDepth 100000

def consts : Fin 17 → ℚ := ![24 / 10 ^ 17, 2247 / 10 ^ 15, 61174670 / 10 ^ 12, 1306 / 10 ^ 17, 3810 / 10 ^ 15,
  7864701 / 10 ^ 7, 0, 0, 1717 / 10 ^ 15, 1716 / 10 ^ 15, 3682 / 10 ^ 15, 49627480158, 2731 / 10 ^ 15, 1 / 2 ^ 51,
  1 / 2 ^ 35, 1 / 2 ^ 33, 3851 / 10 ^ 16]
def bounds (c : ℝ) : ℕ → ℝ := Cof consts ((29940457355 - 2771423214 - 85377888) / natUnits) c
def scale : ℝ := base * lift * (1 + 15 / 10 ^ 13)

structure Windows (p : ℤ → ℝ) (c : ℝ) : Prop where
  scale : Scale c
  window : ∀ l < P4, ∀ s : ℤ, -bounds c 5 ≤ s / natScale → s / natScale ≤ bounds c 6 →
    |TestPlan.acceptedSum signingPlan p (TestPlan.uniformWeight _) l s - Real.exp (s / natScale) * TestPlan.acceptedMass signingPlan p l| ≤
      (bounds c 3 + bounds c 4 * |s / natScale|) * (Real.exp (s / natScale) * TestPlan.acceptedMass signingPlan p l)
  least : ∀ l < P4, c * (1 - bounds c 8) * refSum signingPlan (1 / natScale) l 0 signingPlan.low ≤ TestPlan.acceptedMass signingPlan p l
  most : ∀ l < P4, TestPlan.acceptedMass signingPlan p l ≤ c * (1 + bounds c 9) * refSum signingPlan (1 / natScale) l 0 signingPlan.low
  kept : ∀ l < P4, ∀ s : ℤ, 0 ≤ s → s ≤ bounds c 11 →
    c * (1 - bounds c 10) * refSum signingPlan (1 / natScale) l s signingPlan.floor ≤ keptSum signingPlan p (TestPlan.uniformWeight _) l s signingPlan.floor
  above : ∀ l < P4, ∀ s : ℤ, 0 ≤ s → s ≤ bounds c 11 → TestPlan.acceptedSum signingPlan p (TestPlan.uniformWeight _) l s ≤
    c * (1 + bounds c 12) * Real.exp (s / natScale) * refSum signingPlan (1 / natScale) l 0 signingPlan.low
structure Labels (p : ℤ → ℝ) {K : ℕ} (Z : Band K) (dS : Fin K → ℂ) (c : ℝ) : Prop where
  band : ∀ y : ℤ, |P4 * (∑ l, 1 / 2 ^ 12 * p (y - signingPlan.maskOf l - signingPlan.offset)) - 1 - Z.eval P4 (fun _ => 1) y| ≤ bounds c 13
  apart : ∀ k, ¬ (P4 : ℤ) ∣ Z.freq k
  damped : ∀ l : Fin P4, |Z.eval P4 dS l| ≤ bounds c 14
  sharp : ∀ v : ℝ, 0 ≤ v → v ≤ (1 - rho ^ 2) * natScale ^ 2 * (1 + bounds c 1) ^ 2 * shiftCap ^ 2 / rho ^ 2 →
    ∀ y : ℝ, |Z.eval P4 (fun k => dec P4 (Z.freq k) v) y| ≤ 3 / 2 ^ 36
  rest : ∀ b2 r : ℝ, 0 ≤ b2 → b2 ≤ shiftCap ^ 2 → |r| ≤ bounds c 2 → ∑ l : Fin P4, bandDensity signingPlan Z dS l *
    ((Z.eval P4 (fun k => Complex.exp (-(Complex.I * (bandAngle Z k * (natScale * (-(b2 / 2) - r)) : ℝ))) *
      Real.exp (-(bandAngle Z k ^ 2 * (natScale ^ 2 * (1 + tiltFit) ^ 2 * b2) / 2))) l - Z.eval P4 dS l) / (1 + Z.eval P4 dS l)) ^ 2 ≤
    bounds c 16 ^ 2

/-- A polynomial `Φ` with `Φ v - exp (-τ) Φ (v + τ)` close to `plain v - 1`. -/
def phi : List ℤ := [157398367584441120097, 3056133597366075783155, -1143624584005924382665, 1407674143645625591,
  134351776743719175343, -12285002053618620011, -142018664611208195, 452862241399995, -634338819391, 487241686, 243300]
/-- The mean of `plain - 1` along a run of 2,944 steps. -/
def avg : List ℤ := [-173631822971069136, 3911149040237307164, -1662180999853487429, 1496058384728033,
  188778158447170394, -16527359617169080, -192341302253775, 612829788660, -858146742, 658554, 329]
def Run : Prop := ∀ l < P4, ∃ (a : ℤ) (O : ℕ → ℤ), 30025835243 ≤ a ∧ a ≤ 41394750467 ∧ O 0 = 0 ∧
  (∀ j < 2944, |4096 * O j - j * P4| ≤ 16384) ∧
  ∀ f : ℤ → ℝ, ∑ i, (if signingPlan.accepts l i = true then f (signingPlan.arg l i) else 0) = ∑ j ∈ range 2944, f (a + O j)
def Average : Prop := ∀ (o : ℕ → ℝ) (v : ℝ), (∀ j < 2944, |o j - j * tau| ≤ 2 / 10 ^ 10) →
  (v ∈ Set.Icc (-0.32 : ℝ) 1.45 → |∑ j ∈ range 2944, exp (-o j) * (plain (v + o j) - 1 - poly avg v)| ≤
    1 / 10 ^ 17 * ∑ j ∈ range 2944, exp (-o j)) ∧
  ∀ n, 2680 ≤ n → n ≤ 2944 → v ∈ Set.Icc (0.0439 : ℝ) 0.6561 →
    -(5 / 10 ^ 13) * ∑ j ∈ range n, exp (-o j) ≤ ∑ j ∈ range n, exp (-o j) * (plain (v + o j) - 1)
def Shape : Prop := (∀ v ∈ Set.Icc (0.0466 : ℝ) 1.4425, ∀ w ∈ Set.Icc (0.0466 : ℝ) 1.4425,
    |poly avg v - poly avg w| ≤ 377 / 10 ^ 14 * |v - w|) ∧
  (∀ v ∈ Set.Icc (0.4758 : ℝ) 0.6561, 130 / 10 ^ 14 ≤ poly avg v) ∧
  (∀ v ∈ Set.Icc (-0.32 : ℝ) 0.6561, poly avg v ≤ 173 / 10 ^ 14) ∧
  ∀ v ∈ Set.Icc (0.0439 : ℝ) 0.6561, -(1 / 10 ^ 14) ≤ poly avg v

theorem window_eq : ∀ j < 32, planWindow 29940457355 297323390243 2844651925 j = decide (4 ≤ j ∧ j ≤ 26) := by
  decide +kernel
theorem acc_eq (l : Fin P4) (i : Fin (2 ^ signingPlan.maskBits)) : signingPlan.accepts l i = window i (rangeOf l) := by
  show planWindow _ _ _ ((l.val / 769 ^ 3 * 32 / 769 + 32 - i.val / 128) % 32) = _
  rw [window_eq _ (Nat.mod_lt _ (by norm_num)), mul_comm]; rfl
theorem plan_ok : signingPlan.OK :=
  VgplanP.plan_ok (by rw [VgplanP.tt_eq]; norm_num) (by norm_num) 15 (by norm_num) (window_eq 15 (by norm_num))
end Graupel.Lopsided
