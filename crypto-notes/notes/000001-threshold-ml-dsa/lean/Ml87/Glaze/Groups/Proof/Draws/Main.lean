import Ml87.Glaze.Joined.Proof.Orders
import Ml87.Glaze.Common.Smoothing.Proof.Image
import Ml87.Glaze.Centred.Game.Proof.Fixed.Top
import Ml87.Glaze.Groups.Proof.Draws.Budget
import Ml87.Glaze.Groups.Proof.Draws.Copy
import Ml87.Glaze.Centred.JointTest.Proof.NonceRound
-- A copy of `Ml87.Glaze.Joined.Proof.Draws.Main` for keys on small groups.
/-! # Other draws: the theorems -/
noncomputable section
namespace Glaze.Game.Joined
open Common hiding Vec
open Common.Threshold Common.Gauss Common.KeyOnly Function Classical JointTest Real Redraw
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {S : Session Γ}

theorem copies : Copies := Redraw.copies
theorem redrawnCounts : RedrawnCounts := fun Γ S D n A h x =>
  ⟨Fixed.calls_via (fun y => by cases y <;> first | exact Prog.Calls.call _ | trivial) (h _).1,
    Fixed.calls_via (fun y => by cases y <;> first | exact Prog.Calls.call _ | trivial) (h _).2⟩
theorem Redraw.exists_recast (D D' : Draws Γ.R) {α : Type} (A : Adversary (D.argued S).scheme α) : ∃ A' : Adversary (D'.argued S).scheme α, D'.recast A' = D.recast A := by
  let move (x : Move (D'.argued S).scheme) : Prog (Move (D'.argued S).scheme) Move.Reply x.Reply := call x
  refine ⟨fun (pub, st) => (A (pub, fun i => (st i).map fun s => (s.1, {}))).via fun
    | .oracle x => move (.oracle x) | .step i run x => move (.step i run x) | .ideal c x => move (.ideal c x)
    | .corrupt _ => pure none, funext fun ⟨pub, st⟩ => ?_⟩
  simp only [Draws.recast, via_via, Option.map_map]
  congr 1
  funext x; cases x <;> rfl
theorem redraws : Redrawn := by
  intro Γ S D C n Qt A ε a d d' sound few e0 ha d0 ⟨near, d₁, d₂, p₁, p₂, sum, mask, coin⟩
  obtain ⟨A', hA⟩ := exists_recast D (.exact Γ) A
  have a0 : 0 < a := by linarith
  have θ0 : 0 < 1 - 1 / a := by rw [sub_pos, div_lt_one a0]; exact ha
  have θ1 : 1 - 1 / a ≤ 1 := sub_le_self _ (by positivity)
  have d0' : 0 ≤ d' := (add_nonneg p₁ p₂).trans sum
  rw [factors sound, ← hA, ← copies, factors sound, hA, redrawn, show (Draws.exact Γ).test = .exact from rfl]
  set N := n.Qa * (Γ.ρ.N - #C)
  set E := kit (Draws.exact Γ)
  let Good (x : Rho × Mat) := Smoothing.Even (1 / 2 ^ 110) (√32 * 941) 941 x.2
  have le1 {K : Kit Γ.R} {p : Over (Slot Γ) Γ.R Prop} : K.odds (Serves Γ) p ≤ 1 := event_le_one ..
  have top {K : Kit Γ.R} {p : Over (Slot Γ) Γ.R Prop} : K.odds (Serves Γ) p ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top le1
  have budget : ((ENNReal.ofReal (exp ((a - 1) * d₁)) * .ofReal (exp ((a - 1) * d₂))) ^ 4096) ^ Qt ≤ .ofReal (exp ((a - 1) * (4096 * Qt * d'))) := by
    rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, ← pow_mul, ← ENNReal.ofReal_pow (exp_pos _).le, ← exp_nat_mul, ← mul_add]
    refine ENNReal.ofReal_le_ofReal (exp_le_exp.2 ?_)
    push_cast
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left sum (by positivity)) (by linarith)
  have one (x : Rho × Mat) : (kit D x.2).odds (Serves Γ) (env D.test C n.Qa n.Qs (D.recast A) x) ≤ ind (¬ Good x) + (.ofReal (N * ε) +
      .ofReal (exp (N * d + 4096 * Qt * d')) * (E x.2).odds (Serves Γ) (env .exact C n.Qa n.Qs (D.recast A) x) ^ (1 - 1 / a)) := by
    by_cases g : Good x
    swap; · exact le_add_right (le1.trans_eq (ind_pos g).symm)
    have := Nonempty.intro (D.listed 0)
    have := Nonempty.intro (D.committed 0)
    choose! l c e₁ e₂ h using fun (y : Rest) κ (p : Serves Γ y κ) => near y.1 p.1 x.2 y.2 κ g p.2
    have := composes (Serves Γ) (kit D x.2) (E x.2) (fun y κ => l y κ κ) (fun y κ => c y κ x.2 y.2) e0 ha d0 (by positivity) (N := N) (cap_calls ..).map.law
      ((twin_env (Qs := n.Qs) ⟨ha, one_le_pow₀ (one_le_mul ((one_le_renyi ha ..).trans mask) ((one_le_renyi ha ..).trans (coin 0 0))),
        fun _ _ _ _ _ => (twin_prove ha mask coin ..).up (mul_one _).le⟩ few (D.recast A) x).up budget) fun y κ p => ⟨e₁ y κ, e₂ y κ, h y κ p⟩
    refine le_add_left ?_
    rw [← ENNReal.ofReal_toReal top, ← ENNReal.ofReal_toReal (a := (E x.2).odds ..) top,
      ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg θ0.le, ← ENNReal.ofReal_mul (exp_pos _).le,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal this
  have bad : mean (Common.unif (Rho × Mat)) (fun x => ind (¬ Good x)) ≤ .ofReal (2⁻¹ ^ 290) := by
    rw [mean_unif_prod, inv_pow, ← one_div, Common.Smoothing.ofReal_half_pow]
    exact mean_le _ fun _ _ => JointTest.Proof.goodMatrices
  set y := mean (Common.unif (Rho × Mat)) fun x => (E x.2).odds (Serves Γ) (env .exact C n.Qa n.Qs (D.recast A) x)
  have ty : y ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le_one _ fun _ => le1)
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((mean_mono _ fun x _ => one x).trans ?_)
  rw [mean_add, mean_add, mean_const, mean_mul, add_assoc, ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (exp_pos _).le,
    ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg θ0.le, ENNReal.ofReal_toReal ty]
  exact add_le_add bad (add_le_add_right (mul_le_mul_right (mean_rpow_le _ _ θ0 θ1) _) _)
theorem zeroMaskFar : ZeroMaskFar := by
  rintro T e ⟨d₁, d₂, -, p₂, sum, mask, -⟩
  have h := toReal_apply_le_renyi (by norm_num) (exp_pos _).le mask 0
  have small : (testMask 0).toReal ≤ 2⁻¹ ^ 70 := by
    have one : (gauss 7873920 0 0).toReal ≤ 2⁻¹ := by
      have a := (JointTest.Proof.theta_near (s := 7873920) (by norm_num) 0).1
      have b : 1 ≤ √(2 * π) := le_sqrt_of_sq_le (by linarith [pi_gt_three])
      rw [gauss_apply (by norm_num), ENNReal.toReal_ofReal (div_nonneg (rho_pos ..).le (by nlinarith)), div_le_iff₀ (by nlinarith)]
      simp only [rho, Int.cast_zero, sub_zero]
      norm_num; nlinarith
    rw [testMask, each_apply, ENNReal.toReal_prod]
    exact (prod_le_prod₀ (fun _ _ => ENNReal.toReal_nonneg) fun _ _ => one).trans_eq (by simp)
  rw [e, show (pure 0 : PMF (Fin 70 → ℤ)) 0 = 1 from if_pos rfl, ENNReal.toReal_one, ← exp_mul] at h
  have b : (testMask 0).toReal ^ (1 - 1 / 16384 : ℝ) ≤ 2⁻¹ ^ 35 :=
    (rpow_le_rpow ENNReal.toReal_nonneg small (by norm_num)).trans (by
      rw [← rpow_natCast, ← rpow_natCast, ← rpow_mul (by norm_num)]; exact rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num))
  have c : exp ((16384 - 1) * d₁ * (1 / 16384)) ≤ 3 := (exp_le_exp.2 (by linarith)).trans (exp_one_lt_d9.le.trans (by norm_num))
  have := h.trans (mul_le_mul c b (by positivity) (by norm_num))
  norm_num at this

end Glaze.Game.Joined
