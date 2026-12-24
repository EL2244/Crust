import Graupel.Proof.FloodHopSpec
namespace Graupel.Proof.Two.Flood
export Graupel.Proof.Flood (HopAt row)
export Graupel (NoiseSampler SmudgeStep lockPlaces)
end Graupel.Proof.Two.Flood
namespace Graupel.Proof.Two.Flood.Step
export Graupel.SmudgeStep (reshare lock nonce value response)
end Graupel.Proof.Two.Flood.Step
noncomputable section
namespace Graupel.Proof.Two.Flood
open Classical Finset Function Common Real
open Common.Hop (val)
open scoped ENNReal

def Step.shifts (T : ℕ) (k : SmudgeStep) : ℝ := 16384 * (SmudgeStep.cap T k) / (2 * k.dev ^ 2)
def Step.cost (T : ℕ) (k : SmudgeStep) : ℝ := (1 + 1 / 4096) * ((Flood.Step.shifts T k) + k.sums T + k.edges T + k.folds T + k.samps T)
def lnR (T H : ℕ) : ℝ := row H (Step.cost T)
def Totals : Prop := lnR 17 (2 ^ 22) ≤ 2 ^ (-7.9 : ℝ) ∧ lnR 25 (2 ^ 22) ≤ 2 ^ (-7.3 : ℝ) ∧
  lnR 128 (2 ^ 22) ≤ 2 ^ (-4.4 : ℝ) ∧ lnR 17 (2 ^ 32) ≤ 2 ^ (-7.9 : ℝ) ∧ lnR 128 (2 ^ 32) ≤ 2 ^ (-4.4 : ℝ)

def Hop : Prop := ∀ T H : ℕ, T ≤ 128 → HopAt (SmudgeStep.cap T) T H (lnR T H)
def Sized : Prop := HopAt (SmudgeStep.cap 17) 17 (2 ^ 22) (2 ^ (-7.9 : ℝ)) ∧ HopAt (SmudgeStep.cap 128) 128 (2 ^ 22) (2 ^ (-4.4 : ℝ))
end Graupel.Proof.Two.Flood
