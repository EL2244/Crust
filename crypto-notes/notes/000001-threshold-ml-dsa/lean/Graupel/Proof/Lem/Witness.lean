import Graupel.Proof.GateWitNum
import Graupel.Proof.GateWitRun
import Graupel.Proof.Lem.Rejection
import Graupel.Proof.Lem.RejectionAbstract
open Graupel.Proof Graupel.Rejection Graupel.Rejection.Abstract Graupel.Witness
noncomputable section
namespace Graupel.Lem.Witness
open Classical Finset MeasureTheory ProbabilityTheory
open scoped ENNReal
set_option synthInstance.maxSize 2048

section
open Graupel.Lem.Rejection Graupel.Proof.Sign Graupel.Proof.Plan Graupel.Proof.Plan.Wit
theorem reached : Witness.Reached := by
  obtain ⟨s, hs, Γ, hΓ, c, -, h⟩ := Plan.Wit.reached
  refine ⟨s, hs, Γ, hΓ, c, fun b => ?_⟩
  rw [attempts_eq 1 2 0, real_eq]
  exact h ⟨1, 2, 0⟩ Rejection.bare _ _ _ b one_pos le_rfl
theorem openTestFails : OpenTestFails := fun P₀ g hg => by
  have h := open_fails (C := ⟨1, 1, 0⟩) (E := { certified with P0 := P₀, g := g }) one_pos one_pos zero_rounded fun l => by
    have : ∀ k, Engine.rounding { certified with P0 := P₀, g := g } 0 0 k = 0 := fun k => by
      show ((0 : ℤ) : ℝ) - gammaCentre 0 k = 0
      simp [centre_zero]
    simp only [this, mul_zero, sum_const_zero, Real.exp_zero, mul_one]
    exact (hg l).trans (by norm_num)
  simp only [Plan.Field, not_forall, not_le] at h
  obtain ⟨s, hs, Γ, hΓ, B, h⟩ := h
  refine ⟨s, hs, Γ, hΓ, B, ?_⟩
  have e (answer : Answer) :
      attempts 1 1 answer = completes ⟨1, 1, 0⟩ (opened { certified with P0 := P₀, g := g }) answer := by
    unfold attempts completes
    congr 1
    funext x s
    rcases x with nb | x
    · rfl
    · dsimp only
      rw [attemptsHost]
      cases h : s.1[x.no]? <;> (erw [h]; try rfl)
  rw [e, e, show (449 / 450 : ℝ) = 1 - 1 / 450 by norm_num]
  exact h
end

section
open Graupel.Lem.Abstract Mldsa.LawG Mldsa.LawG.Lb Graupel.Proof.Gate.Wit
open Graupel.Rejection.Abstract (rho)
theorem fairTests : FairTests := by
  obtain ⟨hc, ⟨U, hU⟩, ⟨Y⟩, hσ, -⟩ := sized
  obtain ⟨A, hA, b, Smax, zt, b0, b1, hS, hG⟩ := live Y U pairs
  refine ⟨Co, _, _, Y, U, pairs, along (renumber Co).symm A, hc, hU, hσ, fun j => (hA j true).1, b, Smax, zt, b0,
    by norm_num at b1 ⊢; exact b1, by norm_num at hS ⊢; exact hS, ?_⟩
  rw [show (16.8 : ℝ) = 84 / 5 by norm_num, show (0.5675 : ℝ) = 5675 / 10000 by norm_num,
    show (0.9602 : ℝ) = 9602 / 10000 by norm_num]
  exact gate_along _ (fun ξ => by rw [x_renumber, Equiv.symm_symm, Equiv.symm_apply_apply]) hG

theorem shift_seen {Ξ : Type} [Fintype Ξ] (Y : Layout Co (Fin 7)) (S : Source Ξ Co) : ∃ t D, MeasurableSet D ∧
    let A : Tests Y Unit Bool Ξ := fixed Y t (fun _ => 1 / 4) fun _ => 1 / 4
    .ofReal (2 ^ (0.115 : ℝ)) * process S rho A.simulated (.dirac ()) once (fun _ => measurable_const) 1 (After D) ^ (449 / 450 : ℝ) +
      .ofReal (2 ^ (-136.7 : ℝ)) < process S rho A (.dirac ()) once (fun _ => measurable_const) 1 (After D) := by
  obtain ⟨R, hR⟩ : ∃ R, ∀ ξ, |S.x ξ (Y.rep 0)| ≤ R := Finite.exists_le _
  have s0 : 0 ≤ √(1 - rho ^ 2) := Real.sqrt_nonneg _
  have s1 : √(1 - rho ^ 2) ≤ 1 := Real.sqrt_le_one.2 (by nlinarith)
  have hD : MeasurableSet {y : Co → ℝ | R + 10 ≤ y (Y.rep 0)} := measurableSet_le measurable_const (by fun_prop)
  refine ⟨2 * R + 20, _, hD, lt_of_le_of_lt (b := .ofReal (1 / 5)) ?_ (lt_of_lt_of_le (b := .ofReal (99 / 400)) ?_ ?_)⟩
  · have hi : process S rho (fixed Y (2 * R + 20) (fun _ => 1 / 4) fun _ => 1 / 4).simulated (.dirac ()) once
        (fun _ => measurable_const) 1 (After {y : Co → ℝ | R + 10 ≤ y (Y.rep 0)}) ≤ .ofReal (1 / 400) := by
      rw [sim_fixed, proc_seen Y _ _ (by norm_num) (by norm_num) hD, ← one_mul (ENNReal.ofReal (1 / 400)),
        ← total S, sum_mul]
      refine sum_le_sum fun ξ _ => mul_le_mul_right ?_ _
      rw [show (1 / 400 : ℝ) = 1 / 4 * (1 / 100) by norm_num, ENNReal.ofReal_mul (by norm_num)]
      refine mul_le_mul_right ((measure_mono fun z hz => ?_).trans (far (Y.rep 0))) _
      simp only [Set.mem_ofPred_eq, Abstract.restrict, Y.rep_mem, if_true, Pi.add_apply, Pi.single_eq_same, Pi.smul_apply, smul_eq_mul] at hz ⊢
      nlinarith [(abs_le.1 (hR (ξ ()))).2, le_abs_self (z (Y.rep 0)), abs_nonneg (z (Y.rep 0)),
        mul_le_mul_of_nonneg_left (le_abs_self (z (Y.rep 0))) s0]
    refine (add_le_add (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hi (by norm_num))) le_rfl).trans ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by norm_num), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have a : (2 : ℝ) ^ (0.115 : ℝ) ≤ 2 := (Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)).trans (Real.rpow_one 2).le
    have b : (1 / 400 : ℝ) ^ (449 / 450 : ℝ) ≤ 1 / 20 := by
      refine (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (show (1 / 2 : ℝ) ≤ _ by norm_num)).trans ?_
      rw [← Real.sqrt_eq_rpow]; exact Real.sqrt_le_iff.2 (by norm_num)
    have d : (2 : ℝ) ^ (-136.7 : ℝ) ≤ 2 ^ (-10 : ℤ) := by
      rw [← Real.rpow_intCast]; exact Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
    exact (add_le_add (mul_le_mul a b (by positivity) two_pos.le) d).trans (by norm_num)
  · exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)
  · rw [proc_seen Y _ _ (by norm_num) (by norm_num) hD, ← one_mul (ENNReal.ofReal _), ← total S, sum_mul]
    refine sum_le_sum fun ξ _ => mul_le_mul_right ?_ _
    rw [show (99 / 400 : ℝ) = 1 / 4 * (1 - 1 / 100) by norm_num, ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_sub _ (by norm_num), ENNReal.ofReal_one]
    refine mul_le_mul_right ((tsub_le_tsub_left (far (Y.rep 0)) 1).trans ?_) _
    rw [← prob_compl_eq_one_sub (measurableSet_le measurable_const (by fun_prop))]
    refine measure_mono fun z hz => ?_
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, Abstract.restrict, Y.rep_mem, if_true, Pi.add_apply, Pi.single_eq_same,
      Pi.smul_apply, smul_eq_mul] at hz ⊢
    nlinarith [(abs_le.1 (hR (ξ ()))).1, (abs_lt.1 hz).1, (abs_lt.1 hz).2]
theorem fixed_public {Ξ : Type} (Y : Layout Co (Fin 7)) (t : ℝ) :
    ∀ A : Tests Y Unit Bool Ξ, A = fixed Y t (fun _ => 1 / 4) (fun _ => 1 / 4) → A.pa = A.simulated.pa ∧ A.pr = A.simulated.pr := by
  rintro A rfl; rw [sim_fixed]; exact ⟨rfl, rfl⟩
theorem some_shift {Ξ : Type} [Fintype Ξ] (Y : Layout Co (Fin 7)) (S : Source Ξ Co) : ∃ A : Tests Y Unit Bool Ξ,
    A.pa = A.simulated.pa ∧ A.pr = A.simulated.pr ∧
    ∃ (ch : ∀ t, Past Unit Bool Co t → Move Unit (Fin 7) Unit) (hch : ∀ t, Measurable (ch t)) (E : Set (Past Unit Bool Co 1)),
      Legal ch ∧ (∀ h, #(used ch 1 h) ≤ 1) ∧ MeasurableSet E ∧
      .ofReal (2 ^ (0.115 : ℝ)) * process S rho A.simulated (.dirac ()) ch hch 1 E ^ (449 / 450 : ℝ) +
        .ofReal (2 ^ (-136.7 : ℝ)) < process S rho A (.dirac ()) ch hch 1 E := by
  obtain ⟨t, D, hD, h⟩ := shift_seen Y S
  have p := fixed_public (Ξ := Ξ) Y t _ rfl
  exact ⟨_, p.1, p.2, once, fun _ => measurable_const, After D, legal, capped, after_meas hD, h⟩
theorem pack (ι : Type) [Fintype ι] [DecidableEq ι] (Y : Layout ι (Fin 7)) (U : Matrix ι ι ℝ) (σ : Signs ι)
    (hc : Fintype.card ι = 20480) (hU : Flat U) (hσ : NearUniform σ) (h : ∃ A : Tests Y Unit Bool (Hidden ι),
    A.pa = A.simulated.pa ∧ A.pr = A.simulated.pr ∧
    ∃ (ch : ∀ t, Past Unit Bool ι t → Move Unit (Fin 7) Unit) (hch : ∀ t, Measurable (ch t)) (E : Set (Past Unit Bool ι 1)),
      Legal ch ∧ (∀ h, #(used ch 1 h) ≤ 1) ∧ MeasurableSet E ∧
      .ofReal (2 ^ (0.115 : ℝ)) * process (source U σ) rho A.simulated (.dirac ()) ch hch 1 E ^ (449 / 450 : ℝ) +
        .ofReal (2 ^ (-136.7 : ℝ)) < process (source U σ) rho A (.dirac ()) ch hch 1 E) : ShiftIsSeen :=
  let ⟨A, h⟩ := h; ⟨ι, _, _, Y, U, σ, A, hc, hU, hσ, h⟩
theorem shiftIsSeen : ShiftIsSeen := by
  obtain ⟨hc, ⟨U, hU⟩, ⟨Y⟩, hσ, -⟩ := sized
  exact pack Co Y U pairs hc hU hσ (some_shift Y (source U pairs))
end
end Graupel.Lem.Witness
