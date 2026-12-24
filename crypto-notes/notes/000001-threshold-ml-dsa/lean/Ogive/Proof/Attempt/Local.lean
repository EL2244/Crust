import Ogive.Proof.Attempt.LocalIdeal
import Ogive.Proof.Attempt.One
import AllLive.Proof.Facts.Steer
/-! # Three signers: the stake at a picked challenge -/
noncomputable section
namespace Ogive.Three
open Classical Function Common Real Local
open Finset hiding image
open scoped ENNReal
open Rime.Constants (ec)

theorem locals_of (O : OneAttempt) (J : Joints) (S : Shorts) (mv : Moves) (sh : Shapes) (W : Weights) (gd : GridDraws) : Locals := by
  intro Γ κ δ F N A r s k hA ck
  have vals := values_le (Γ := Γ) k gd F.wide F.grid hA
  refine ⟨vals, fun x c hc => ?_⟩
  intro h n'
  have e1 : 1 ≤ ec := one_le_ec
  have k0 : 0 ≤ δ.kit := N.2.1.kit.1
  have α1 : 1 < κ.α := by linarith [F.sizes.2.2.2]
  have up {y K : ℝ} (y0 : 0 ≤ y) (l : y ≤ K) : ENNReal.ofReal y ^ κ.α ≤ .ofReal (K ^ κ.α) := by
    rw [ENNReal.ofReal_rpow_of_nonneg y0 (by linarith)]; exact ENNReal.ofReal_le_ofReal (rpow_le_rpow y0 l (by linarith))
  have six {j : ℕ} (l : j ≤ 6) : ec ^ j ≤ ec ^ 6 := pow_le_pow_right₀ e1 l
  have fst := idealPart_fst (A := A) r k x c (image A s)
  by_cases hs : Sound A k.1 x
  swap
  · rw [if_neg hs, if_neg hs, add_zero, mul_one]
    refine local_of_le α1 fst _ (K := .ofReal (ec ^ 3)) (fun _ => le_rfl) (fun v => (fst_apply _ v).le.trans le_self_add) ?_
      (up (by positivity) ((six (by norm_num)).trans (le_mul_of_one_le_left (by positivity) (by linarith))))
    rw [realPart_off r s k x c hs, idealPart_off r k x c _ hs]
    exact vals.map _
  rw [if_pos hs, if_pos hs, cutAt, excess]
  split_ifs with low
  · refine local_of_le α1 fst 0 (K := 0) (fun _ => zero_le) (fun v => ?_) (fun _ => zero_le)
      (by rw [ENNReal.zero_rpow_of_pos (by linarith)]; exact zero_le)
    rw [realPart_fst, mul_one, mul_comm]
    exact (vals v).trans le_add_self
  obtain ⟨t, C, o, i, hi, eo⟩ := hc
  have filter : AllLive.Filter (sampleInBall (o i)) := AllLive.Proof.choose_filter (c := fun j => sampleInBall (o j)) hi
  have L := lists (hiddenSet k.1)
  generalize ((hiddenSet k.1).orderEmbOfFin rfl : Fin h → Fin 3) = e at L
  have h3 : h ≤ 3 := (card_le_univ _).trans_eq (Fintype.card_fin 3)
  have pass (j : Fin h) : Γ.ρ.Passes (triple (update r Γ.u s) k.1 (e j)) := ck k.1 k.2 _
  have w1 := ((W Γ.ρ h).2.2 n').2.2.2.1
  have one := (O Γ.ρ κ F h n').2 Γ.D.kit δ.kit A _ _ k0 N.2.1.kit.2 hA filter pass
  have short (j : Fin h) := S _ _ _ (by have := F.wide; omega) (pass j) filter
  rw [← eo] at one short
  rw [realPart_eq A r s k x _ L hs]
  refine local_of_le α1 fst (kept Γ.ρ κ Γ.D.kit A _ _ n' e s) (K := .ofReal ((1 + δ.kit) * ec ^ h * Γ.ρ.weight h n' * ec ^ h))
    (kept_le _ _ _ _ _ _ _ _ _) (fun v => ?_) (fun b => ?_) ?_
  · refine (fst_split _ κ _ _ _ _ _ _ _ v).trans_le (add_le_add_right ((lost_le κ _ n' e (fun j => Local.joint_le J F.wide F.grid hA F.B_pos
      (short j)) v).trans ?_) _)
    rw [values_eq L, mul_left_comm, ← ENNReal.ofReal_pow (by linarith)]
    exact mul_le_mul_right (mul_le_mul_left (ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ e1 h3)) _) _
  · refine (kept_le_mul _ _ _ _ _ _ _ _ _ one b).trans ?_
    rw [ENNReal.ofReal_mul (q := ec ^ h) (by positivity), mul_assoc (ENNReal.ofReal _), ENNReal.ofReal_pow (by linarith)]
    exact mul_le_mul_right (ideal_le r s k x _ mv sh hA F.sizes.2.2.1 L rfl hs b) _
  · rw [add_sub_cancel, ← mul_rpow (by positivity) (by linarith)]
    refine up (by positivity) ?_
    rw [mul_right_comm, mul_assoc (1 + δ.kit), ← pow_add]
    gcongr
    omega
end Ogive.Three
