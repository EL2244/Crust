import Common.OracleGames.Proof.ReprogramWhole
import Rime.Proof.Box.Base
import Rime.Proof.Box.OneLawBase
open Common.Hop
noncomputable section
namespace Rime.Core
open Classical Function Shared.Games Shared.GamesRime Common
open Rime.Constants (wide xiLaw)
open scoped ENNReal
theorem order_one : (1 : ℝ) < 16384 := by norm_num
theorem exp_order {x y : ℝ} (h : x ≤ 16383 * y) (hy : 0 ≤ y) : Real.exp (x / 16384) ≤ Real.exp y :=
  Real.exp_le_exp.2 (by rw [div_le_iff₀ (by norm_num)]; linarith)
namespace Single
variable {ℓ : Line}
theorem nonces_exact (P : Place) (pick : Key) : nonces ℓ true P pick = (each ℓ.K fun _ => wide 1 P.V 0).bind fun x =>
    (each ℓ.K fun _ => xiLaw).bind fun xi => (unif (Fin ℓ.K → B 8 × B 8)).map fun u k => (x k, xi k, u k) := by
  refine (each_bind (fun _ => wide 1 P.V 0) _).trans (congrArg _ (funext fun x => ?_))
  refine (each_bind (fun _ => xiLaw) _).trans (congrArg _ (funext fun xi => ?_))
  rw [unif_each ℓ.K, ← each_pmf_map (fun _ => unif (B 8 × B 8)) fun k u => (x k, xi k, u)]
  exact congrArg _ (funext fun k => (Reprogram.unif_prod fun u : B 8 × B 8 => PMF.pure (x k, xi k, u)).symm)
theorem nonces_early (P : Place) (pick : Key) : nonces ℓ false P pick = (each ℓ.K fun _ => sampLaw (32 * P.V, 1) (P.V, 1)).bind fun x =>
    ((sampLaw (2 ^ 32 - 16, 1) (2 ^ 28, 1)).map fun dv k => dither dv (live ℓ.K pick k)).bind fun xi =>
      (unif (Fin ℓ.K → B 8 × B 8)).map fun u k => (x k, xi k, u k) := by
  simp only [PMF.bind_map]; rfl
theorem nonces_moment (P : Place) (pick : Key) {x y : ℝ}
    (h1 : moment 16384 (sampLaw (32 * P.V, 1) (P.V, 1)) (wide 1 P.V 0) 1 ≤ xp x)
    (h2 : moment 16384 ((sampLaw (2 ^ 32 - 16, 1) (2 ^ 28, 1)).map fun dv k => dither dv (live ℓ.K pick k))
      (each ℓ.K fun _ => xiLaw) 1 ≤ xp y) : moment 16384 (nonces ℓ false P pick) (nonces ℓ true P pick) 1 ≤ xp (ℓ.K * x + y) := by
  rw [nonces_early, nonces_exact, xp_add]
  refine moment_bind_le order_one (moment_each_xp order_one fun _ => h1) fun x => ?_
  rw [← mul_one (xp y)]
  exact moment_bind_le order_one h2 fun xi => moment_one order_one _
theorem samples (T : Tools) : Samples := fun ℓ W φ dither least mark B weak H => by
  obtain ⟨-, -, -, n0, p0, -⟩ := H.common.signs
  have d0 := H.dither.1
  have h0 := H.common.piece
  rw [fig_moment] at h0
  refine (renyi_stages T order_one .early .exact weak B (c := ℓ.K * (16383 * φ.nonce) + 16383 * dither) (Λ₀ := 16383 * φ.piece)
    (by positivity) (by simp) (start_moment order_one _ _ _ (by rw [if_neg (by simp), if_pos (by simp)]; exact h0)) fun k key j s mu pick off _ _ _ => ?_).trans
    (mul_le_mul_of_nonneg_right (exp_order (le_of_eq (by unfold lamS; ring)) (by unfold lamS; positivity))
      (Real.rpow_nonneg (chance_nonneg _ _) _))
  have h1 := H.common.nonce _ ⟨j, rfl⟩; have h2 := H.dither.2 pick
  rw [fig_moment] at h1 h2
  simp only [draws, reduceCtorEq, if_false, ne_eq, not_true_eq_false, decide_false, not_false_eq_true, decide_true]
  exact .bind order_one (u := 1) (.sample order_one (nonces_moment _ _ h1 h2)) fun _ => .same order_one (.all _ fun _ => le_rfl)
end Single
end Rime.Core
