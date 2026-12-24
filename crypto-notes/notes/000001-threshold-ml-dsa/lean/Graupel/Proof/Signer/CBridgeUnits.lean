import Common.Dist
import Common.Tools.Prog
import Graupel.Proof.Oracle.Lifted.Base
import Shared.Gauss.Lemmas.GadgetFreshGraupel
open Common
noncomputable section
namespace Graupel.Proof.Signer.Bridge
open Classical Function MeasureTheory Graupel.Proof.Games
open scoped ENNReal

section
variable {O N N' : Type} [MeasurableSpace O]
def Meas (κ : O → PMF N) : Prop := ∀ c, Measurable fun y => κ y c
theorem meas_bind [Countable N] {κ : O → PMF N} {f : O → N → PMF N'} (h : Meas κ) (h' : ∀ a, Meas (f · a)) :
    Meas fun y => κ y >>= f y := fun c => by
  show Measurable fun y => ∑' a, κ y a * f y a c
  exact Measurable.tsum fun a => (h a).mul (h' a c)
theorem meas_each [Countable N] {n : ℕ} {f : O → Fin n → PMF N} (h : ∀ i, Meas (f · i)) : Meas fun y => each n (f y) := by
  induction n with
  | zero => exact fun _ => measurable_const
  | succ n ih => exact meas_bind (h 0) fun _ => meas_bind (ih fun i => h i.succ) fun _ _ => measurable_const
theorem meas_gauss (s : ℝ) {u : O → ℝ} (hu : Measurable u) : Meas fun y => gauss s (u y) := fun c => by
  let w (y : O) (x : ℤ) := ENNReal.ofReal (Real.exp (-(x - u y) ^ 2 / (2 * s ^ 2)))
  have m (x) : Measurable (w · x) := by fun_prop
  have t : Measurable fun y => ∑' x, w y x := Measurable.tsum m
  have e (y) : gauss s (u y) c =
      if (∑' x, w y x) ≠ 0 ∧ (∑' x, w y x) ≠ ⊤ then w y c * (∑' x, w y x)⁻¹ else (pure 0 : PMF ℤ) c := by
    unfold gauss; dsimp only; split_ifs <;> rfl
  simp only [e]
  exact .ite ((t (measurableSet_singleton 0)).compl.inter (t (measurableSet_singleton ⊤)).compl) ((m c).mul t.inv)
    measurable_const
end

end Graupel.Proof.Signer.Bridge
