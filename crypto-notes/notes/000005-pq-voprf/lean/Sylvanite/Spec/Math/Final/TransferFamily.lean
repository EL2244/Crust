import Sylvanite.Spec.Final.Play
import Sylvanite.Spec.Lemmas.Math.Final.AverageRom
import Sylvanite.Spec.Math.Final.Rebase
import Sylvanite.Spec.Math.Final.TransferRefine
/-! `Model.Slices`: models with fixed functions whose mean is a model, for `rom` and `extend`, with lemmas on `mean`. -/
open ENNReal MeasureTheory
namespace Sylvanite.Final
open Model Scheme
open Sylvanite.Comp hiding pure
variable {Q : Type} {R : Q → Type} [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] {α : Type}
theorem mean_congr {f g : (∀ q, R q) → ℝ≥0∞} (h : ∀ H, f H = g H) : mean f = mean g :=
  congrArg mean (funext h)

theorem mean_eval [DecidableEq Q] (c : Comp Q R α) (E : α → Prop) :
    mean (fun H => Pr (c.eval H) E) = Pr (out (unif R) c []) E := by
  let _ : ∀ q, MeasurableSpace (R q) := fun _ => ⊤
  rw [lintegral_out]
  refine lintegral_congr fun H => ?_
  have : clip (unif R) H = H := funext fun q => if_pos (PMF.mem_support_uniformOfFintype _)
  rw [this]; rfl

/-- Models with fixed functions whose mean is `M`. -/
structure Model.Slices (M : Model Q R) where
  σ : Type
  init : PMF σ
  step : (∀ q, R q) → ∀ q : M.E ⊕ Q, σ → PMF (SumR M.RE R q × σ)
  fixed : ∀ H, (M.re init (step H)).Fixed H
  mean : ∀ {α : Type} (c : M.Prog α) (E : α → Prop), mean (fun H =>
    Pr ((M.re init (step H)).run c) E) = Pr (M.run c) E

namespace Model.Slices
variable {M : Model Q R} (N : M.Slices)

abbrev slice (H : ∀ q, R q) : Model Q R := M.re N.init (N.step H)

/-- `rom.slice H` is `fixed H` by definition. -/
noncomputable def rom [DecidableEq Q] : (rom Q R).Slices where
  σ := Unit
  init := PMF.pure ()
  step H := (Final.fixed H).step
  fixed _ := Fixed.fixed
  mean c E := by
    rw [rom_run, ← mean_eval]
    refine mean_congr fun H => congrArg (Pr · E) ?_
    exact (PMF.pure_bind ..).trans ((congrArg _ ((run_plain ..).trans (eval_eq_run H _ ()))).trans
      (by rw [PMF.map_comp]; exact PMF.map_id _))

/-- `(N.extend h t₀ cost).slice H` is `(N.slice H).extend h t₀ cost` by definition. -/
noncomputable def extend {E τ : Type} {RE : E → Type} (h : ∀ e, τ → Comp Q R (RE e × τ)) (t₀ : τ)
    (cost : E → ℕ) : (M.extend h t₀ cost).Slices where
  σ := τ × N.σ
  init := N.init.map (t₀, ·)
  step H := ((N.slice H).extend h t₀ cost).step
  fixed H := (N.fixed H).extend h t₀ cost
  mean c E := by
    rw [extend_run, ← N.mean]
    exact mean_congr fun H => congrArg (Pr · E) (extend_run (M := N.slice H) h t₀ cost c)

end Model.Slices

end Sylvanite.Final
