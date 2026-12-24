import Graupel.Proof.TwoUpHeldPlan
import Graupel.Proof.TwoUpMoreClose
import Graupel.Proof.UpHeldFit
open Common
namespace Graupel.Proof.Two.Up
export Graupel (Party ZQ)
end Graupel.Proof.Two.Up
namespace Graupel.Proof.Two.Up.Held
export Graupel.Proof.Up.Held (weigh weigh_small)
end Graupel.Proof.Two.Up.Held
noncomputable section
namespace Graupel.Proof.Two.Up.Held
open Classical Finset Function Graupel.Proof.Games
open Graupel.Proof.Two.Sign (Engine)
variable {E : Engine} {S : Setup E} {P : Finset Party} {n : ℕ}

structure Affine (v : (Party → S.Share) → Party → Fin n → ZQ) : Prop where
  (own : ∀ f g j, f j = g j → v f j = v g j) (add : ∀ f g j, v (f + g) j + v 0 j = v f j + v g j)
theorem phase_add (ct f g j) : S.phaseShare P (f + g) ct j + S.phaseShare P 0 ct j = S.phaseShare P f ct j + S.phaseShare P g ct j := by
  simp only [Setup.phaseShare, Pi.add_apply, smul_add, mul_add, Pi.zero_apply, smul_zero, mul_zero]; ring
theorem laneSum_add (m x y π) : S.laneSum m (x + y) π = S.laneSum m x π + S.laneSum m y π := by
  simp only [Setup.laneSum, lockDot, ringMul, columns_add, map_add, Pi.add_apply, mul_add, sum_add_distrib]
theorem affine_x (b k) : Affine (S.ofX P · b k) := ⟨fun _ _ _ h => Sums.ofX_congr h .., fun f g j => by
  simp only [Setup.ofX, ← map_add]; exact congrArg _ (funext fun _ => phase_add ..)⟩
theorem affine_l (ct) : Affine (S.ofL P · ct) := ⟨fun _ _ _ h => Sums.ofL_congr h .., fun f g j => funext fun _ => by
  simp only [Setup.ofL, Pi.add_apply]; rw [← Pi.add_apply, ← map_add, phase_add, map_add, Pi.add_apply]⟩
theorem affine_z (ct) : Affine (S.ofZ P · ct) := ⟨fun _ _ _ h => Sums.ofZ_congr h .., fun f g j => funext fun _ => by
  simp only [Setup.ofZ, Pi.add_apply]; rw [← Pi.add_apply, ← map_add, phase_add, map_add, Pi.add_apply]⟩
theorem affine_lock (m c) : Affine (S.ofLock P · m c) := ⟨fun _ _ _ h => Sums.ofLock_congr h .., fun f g j => funext fun π => by
  have one (ct k x) : S.laneSum (m k) (S.phaseShare P (f + g) ct j) x + S.laneSum (m k) (S.phaseShare P 0 ct j) x =
      S.laneSum (m k) (S.phaseShare P f ct j) x + S.laneSum (m k) (S.phaseShare P g ct j) x := by
    rw [← laneSum_add, phase_add, laneSum_add]
  simp only [Setup.ofLock, Pi.add_apply]
  rw [add_add_add_comm, one, ← sum_add_distrib, add_add_add_comm, ← sum_add_distrib]
  simp only [← mul_add, one]⟩
theorem moves_mono (k : SmudgeStep) {a b : ℕ} (h : a ≤ b) : (SmudgeStep.cap a k) ≤ (SmudgeStep.cap b k) := by
  cases k <;> first | exact le_rfl | exact mul_le_mul_of_nonneg_right (by exact_mod_cast Up.Sums.places_mono h) (sq_nonneg _)
theorem Fit.of {R : Rosters S} {r k X y} {v : (Party → S.Share) → Party → Fin n → ZQ} (fits : R.Fits) (a : Affine v) (off)
    (h : Sums.Fit (R.at r) P k (v fun j => R.targets.ell r j • X) y) :
    Fit (R.at r) R.most P k (v (R.share X r off)) (missing (R.at r) P v off) y := by
  obtain ⟨e, he, aims⟩ := h
  refine ⟨e, he.trans (moves_mono k (fits.most.1 r)), fun i => ?_⟩
  have zero (j) (m : j ∈ P ∩ R.bad r) : v (fun j => R.targets.ell r j • X) j i = v 0 j i := congrFun (a.own _ _ j (by
    rw [show R.targets.ell r j = 0 from (fits.each r).roster.ell_corrupt (r := 0) (mem_inter.1 m).2, zero_smul]; rfl)) i
  have add (j) : v (R.share X r off) j i = v (fun j => R.targets.ell r j • X) j i + v off j i - v 0 j i :=
    eq_sub_of_add_eq (congrFun (a.add _ off j) i)
  convert aims i using 1
  simp only [missing, add, Pi.sub_apply, Finset.sum_apply, sum_sub_distrib, sum_add_distrib]
  rw [← sum_inter_add_sum_sdiff P (R.bad r) fun j => v 0 j i,
    ← sum_inter_add_sum_sdiff P (R.bad r) fun j => v (fun j => R.targets.ell r j • X) j i, sum_congr rfl zero]
  ring
theorem fitted : Fitted := fun E S R κ r off P fits ex t => by
  have h := Sums.fitted E (R.at r) κ (fun k => ((R.at r).roster.away 0).coeff (k.val + 1) • S.whole κ) P (fits.each r)
    ⟨ex.1, ex.2, ex.3, ex.4, ex.5, ex.6⟩ t
  have e : (R.at r).share ((R.at r).whole κ) (fun k => ((R.at r).roster.away 0).coeff (k.val + 1) • S.whole κ) =
      fun j => R.targets.ell r j • S.whole κ := funext fun j => by
    have := (fits.each r).roster.share_add (S.whole κ) 0 j
    simp only [Pi.zero_apply, zero_add, smul_zero, sum_const_zero] at this
    exact this
  simp only [e] at h
  exact ⟨fun b k ok => ⟨.of fits (affine_x ..) off (h.1 b k ok).1, fun c hc j => ⟨.of fits (affine_l _) off ((h.1 b k ok).2 c hc j).1,
    fun m l' => .of fits (affine_lock ..) off (((h.1 b k ok).2 c hc j).2 m l')⟩⟩, fun c hc => .of fits (affine_z _) off (h.2 c hc)⟩

theorem weights_at (w : Fin 40 → Fin 3 → S.R →ₗ[ZQ] ZQ) (c : Fin 3 → S.Ct) (X : S.Share) (l : Fin 40) :
    Offsets.Weights.at ⟨fun l => ∑ r, w l r (c r).1, .pi fun l => ∑ r, w l r ∘ₗ .mulLeft ZQ (c r).2⟩ X l =
      ∑ r, w l r ((c r).1 + (c r).2 * X) := by
  simp only [Offsets.Weights.at, Pi.add_apply, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.comp_apply,
    LinearMap.mulLeft_apply, map_add, sum_add_distrib]
theorem weights_apply (R : Rosters S) (T ρ) (X : S.Share) (l : Fin 40) :
    (R.weights T ρ).at X l = ∑ r, weigh S (third (ρ l) r) ((R.zero T r).1 + (R.zero T r).2 * X) := by
  unfold Rosters.weights
  exact weights_at (fun l r => weigh S (third (ρ l) r)) (R.zero T) X l
theorem listed : Listed := fun E S R κ T ρ _ short ranged => by
  have one (l : Fin 40) : ∃ c : ℤ, (c : ZQ) = (R.weights T ρ).at (S.whole κ) l ∧ (c : ℝ) ^ 2 ≤ (2 ^ (30.91 : ℝ)) ^ 2 := by
    choose c h1 h2 using fun r => weigh_small (ρ := third (ρ l) r) (short.1 r) (by norm_num) (fun i => ranged l _) rfl
    refine ⟨∑ r, c r, by rw [weights_apply, Int.cast_sum]; exact sum_congr rfl fun r _ => h1 r, sq_le_sq' (abs_le.1 ?_).1 (abs_le.1 ?_).2⟩
    all_goals
      refine le_trans ?_ Flood.noises.2.2.2.2
      rw [Int.cast_sum, show (46080 : ℝ) = 3 * 15360 by norm_num, Real.sqrt_mul (by norm_num)]
      refine ((abs_sum_le_sum_abs ..).trans (sum_le_sum fun r _ => h2 r)).trans_eq ?_
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      linear_combination (-128 * √15360 * 42200) * Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  choose c hc hc' using one
  refine ⟨c, hc, (sum_le_sum fun i _ => hc' i).trans_eq ?_⟩
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; rfl
end Graupel.Proof.Two.Up.Held
