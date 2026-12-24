import Graupel.Keygen.Quantum.Statement.Ideal
import Graupel.Keygen.Whole.Proof.Items
import Common.Coins.Main
/-! # The checks for every program: the steps -/
noncomputable section
namespace Graupel.Keygen.Quantum.Ideal
open Classical Common Whole
open Checks (P' Upload Bits Weights Shown)
open scoped ENNReal

/-- Items of a finite type with few members, each of which makes a share of at most s of the values bad. -/
structure Items (V : Type) [Fintype V] [Nonempty V] (s : ℝ≥0∞) where
  (Y : Type) [fin : Fintype Y] [some : Nonempty Y] (bad : Y → V → Prop)
  few : (Fintype.card Y : ℝ) ≤ 2 ^ (2 ^ 47 : ℝ)
  rare : ∀ y, mean (unif V) (fun v => ind (bad y v)) ≤ s
/-- A false upload passes only on bits that are bad for one item, or on weights that are bad for an item which the bits and the shown
projections fix. -/
def Splits : Prop := ∀ T : ℕ, 1 ≤ T → T ≤ 128 → Whole.layout.Fits →
  ∃ (I : Items Bits (2 ^ (-136.26 : ℝ))) (J : Items (Weights Whole.layout) (2 ^ (-133.88 : ℝ))), ∀ U : Upload Whole.layout,
    ∃ y, ∀ b, ¬ I.bad y b → ∀ S, ∃ z, ∀ x, Whole.Items.Slips T U b S x → J.bad z x
def FormCheck : Prop := ∀ T N C loads (E : Evaluator) (F : Primitives E) A, Fit T N C →
  overall T N C loads F A (fun κ f ω R r => ind (FalseForm N C (real κ f) ω R r.2)) ≤ .ofReal (1 / P' ^ 3 + 1 / 2 ^ 230)
def ItemCheck : Prop := ∀ T N C loads (E : Evaluator) (F : Primitives E) A, Fit T N C →
  overall T N C loads F A (fun κ f ω R r => ind (FalseItem T N C (real κ f) ω R r.2)) ≤
    .ofReal (2 ^ (-136.26 : ℝ) + 2 ^ (-133.88 : ℝ) + 2 / 2 ^ 230)
end Graupel.Keygen.Quantum.Ideal
