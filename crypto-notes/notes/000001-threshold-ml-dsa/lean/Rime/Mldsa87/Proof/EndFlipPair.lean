import Common.Hops.Proof.LawVia
import Rime.Mldsa87.Proof.EndFlipStep
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.Ideal.Flipping
open Classical Finset Function Shared.Games Common
open Rime.Mldsa87.Box (head Named)
open scoped ENNReal
variable {ρ : Row} {T : ℕ} {Cn : Type} [Fintype Cn] [Nonempty Cn] (O : Opener ρ Cn) (g : (z : Cell ρ T) → z.Ans Cn)
variable (a : Addr ρ T) (w : (Cell.coins (T := T) a).Ans Cn)

theorem cell_update (z : Cell ρ T) (hz : z ≠ .coins a) :
    Hop.eval (update g (.coins a) w) (cell (Cn := Cn) z) = Hop.eval g (cell (Cn := Cn) z) := update_of_ne hz w g
theorem vw_update (d : Data ρ) (tk : Fin T) (mu : Dig) : vw O (update g (.coins a) w) d tk mu = vw O g d tk mu := by
  simp only [vw, view, hidden_plain, opened, Option.filter, Option.elim, eval_bind, eval_pure, eval_each]
  rw [cell_update g a w _ (by simp)]
theorem pk_update (y : Bytes) : pk (update g (.coins a) w) y = pk g y := by
  simp only [pk, Stamped.pick, eval_bind, eval_map, eval_pure]
  have e : ∀ y', Hop.eval (update g (.coins a) w) (cell (Cn := Cn) (.f y')) = Hop.eval g (cell (Cn := Cn) (.f y')) :=
    fun y' => cell_update g a w _ (by simp)
  have e' : ∀ y', Hop.eval (update g (.coins a) w) (take 64 <$> cell (Cn := Cn) (.f y')) = Hop.eval g (take 64 <$> cell (Cn := Cn) (.f y')) :=
    fun y' => by rw [eval_map, eval_map, e]
  rw [e, e', e]
theorem gm_update (h : B 55) : update g (.coins a) w (.gm h) = g (.gm h) := update_of_ne (by simp) _ _
theorem other_update (x : Call ρ T) (hx : ∀ tk mu i, x ≠ .peek tk mu i) (s : State ρ T) :
    fixed (update g (.coins a) w) (answer O .plain x s) = fixed g (answer O .plain x s) := by
  have cu (z : Cell ρ T) (hz : z ≠ .coins a) : fixed (update g (.coins a) w) (cell (Cn := Cn) z) = fixed g (cell (Cn := Cn) z) :=
    congrArg PMF.pure (update_of_ne hz w g)
  cases x with
  | f y =>
    show fixed _ ((·, s) <$> read O .plain s.slots y) = fixed _ ((·, s) <$> read O .plain s.slots y)
    rw [read_plain, fixed_map, fixed_map, cu _ (by simp)]
  | gm y =>
    show fixed _ ((·, s) <$> cell (.gm y)) = fixed _ ((·, s) <$> cell (.gm y))
    rw [fixed_map, fixed_map, cu _ (by simp)]
  | digits tk mu k =>
    show fixed _ ((·, s) <$> reading O .plain s.slots (.digits tk mu k)) = fixed _ ((·, s) <$> reading O .plain s.slots (.digits tk mu k))
    rw [fixed_map, fixed_map]
    congr 1
    simp only [reading]
    cases s.slots tk with
    | none => rfl
    | some d =>
      simp only [Option.elim, hidden_plain, opened, Option.filter, fixed_bind]
      rw [cu _ (by simp)]
      simp only [fixed_pure, PMF.pure_bind]
  | offset tk mu k =>
    show fixed _ ((·, s) <$> reading O .plain s.slots (.offset tk mu k)) = fixed _ ((·, s) <$> reading O .plain s.slots (.offset tk mu k))
    rw [fixed_map, fixed_map]
    congr 1
    simp only [reading]
    cases s.slots tk with
    | none => rfl
    | some d => simp only [Option.elim, fixed_map]; rw [cu _ (by simp)]
  | deal u => rfl
  | plant tk b => rfl
  | peek tk mu i => exact absurd rfl (hx tk mu i)
end Rime.Mldsa87.Ideal.Flipping
