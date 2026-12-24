import Common.Hops.Proof.LawSim
import Graupel.Proof.Gauss.Core.Dom
import Graupel.Proof.TwoRoundWit
open Common.Hop Graupel.Proof Graupel.Proof.Hops Graupel.Witness
noncomputable section
namespace Graupel.Lem.Witness
open Classical Finset Graupel.Proof.Games Common Real
open Graupel (coined)
open Common.Hop (val)
open scoped ENNReal

theorem smudge_each_mem {α : Type} {n : ℕ} {p : Fin n → PMF α} {v} (h : v ∈ (each n p).support) (i) :
    v i ∈ (p i).support := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    obtain ⟨a, ha, h⟩ := (PMF.mem_support_bind_iff ..).1 h
    obtain ⟨w, hw, h⟩ := (PMF.mem_support_bind_iff ..).1 h
    cases (PMF.mem_support_pure_iff ..).1 h
    exact i.cases ha fun j => ih hw j

theorem avg_le_on {α : Type} (p : PMF α) {f : α → ℝ≥0∞} {c : ℝ≥0∞} (h : ∀ a ∈ p.support, f a ≤ c) : avg p f ≤ c := by
  calc avg p f ≤ ∑' a, p a * c := ENNReal.tsum_le_tsum fun a => by
        by_cases ha : a ∈ p.support
        · exact mul_le_mul' le_rfl (h a ha)
        · rw [(PMF.apply_eq_zero_iff p a).2 ha, zero_mul, zero_mul]
    _ = c := by rw [ENNReal.tsum_mul_right, p.tsum_coe, one_mul]
theorem avg_one_on {α : Type} (p : PMF α) {f : α → ℝ≥0∞} (h : ∀ a ∈ p.support, f a = 1) : avg p f = 1 := by
  calc avg p f = ∑' a, p a * 1 := tsum_congr fun a => by
        by_cases ha : a ∈ p.support
        · rw [h a ha]
        · rw [(PMF.apply_eq_zero_iff p a).2 ha, zero_mul, zero_mul]
    _ = 1 := by rw [ENNReal.tsum_mul_right, p.tsum_coe, one_mul]

theorem far_fits : farRequest.Fits (fun _ => (2 : ℝ) ^ 20) 1 := by
  refine ⟨le_rfl, le_rfl, le_rfl, ?_⟩
  change ∑ _i : Fin 1, (∑ _j : Fin 1, (0 : ℝ) - 1000) ^ 2 ≤ 2 ^ 20
  norm_num

theorem val_far (law : (x : SumRequest tableSampler) → PMF x.Value) :
    Hop.val (smudgeBox (fun _ => 2 ^ 20) 1 0 (fun x => x.elim) law) (fun b _ => if b then 1 else 0) farProgram ((), 0) =
      avg (law farRequest) fun v => if decide (∀ i, (v i).2 ≤ 500) then 1 else 0 := by
  rw [farProgram, val_ask]
  have ok : farRequest.Fits (fun _ => (2 : ℝ) ^ 20) 1 ∧ (0 : SmudgeStep → ℕ) farRequest.step < farRequest.step.count 0 :=
    ⟨far_fits, by simp [farRequest, SmudgeStep.count]⟩
  simp only [smudgeBox, if_pos ok]
  rw [Core.avg_map]
  refine congrArg _ (funext fun v => ?_)
  rw [val_ret]
  rfl

theorem out_small {d : ℤ} (h : |(d : ℝ)| < 2 ^ (59.9 : ℝ)) : roundGrid 55 0 d ≤ 32 := by
  have h60 : (2 : ℝ) ^ (59.9 : ℝ) ≤ 2 ^ (60 : ℕ) := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
  have hd : (d : ℝ) < 2 ^ 60 := ((abs_lt.1 h).2).trans_le h60
  unfold roundGrid
  simp only [Int.cast_zero, zero_div, Int.floor_zero, zero_add, EuclideanDomain.zero_mod]
  rw [Int.floor_le_iff, div_lt_iff₀ (by positivity)]
  push_cast
  linarith

theorem far_real_support : ∀ v ∈ (SumRequest.real farRequest).support, ∀ i, (v i).2 ≤ 500 := by
  intro v hv i
  have hi := smudge_each_mem hv i
  obtain ⟨w, hw, ew⟩ := (PMF.mem_support_map_iff ..).1 hi
  rw [← ew]
  change ∑ j : Fin 1, (w j).2 ≤ 500
  rw [Fin.sum_univ_one]
  have h0 := smudge_each_mem hw ⟨0, Nat.one_pos⟩
  obtain ⟨d, hd, e⟩ := (PMF.mem_support_map_iff ..).1 h0
  have size := Round.sizes NoiseDraw.two d hd
  rw [if_neg (by intro h; cases h)] at size
  have e2 : (w ⟨0, Nat.one_pos⟩).2 = roundGrid 55 0 d := (congrArg Prod.snd e).symm
  change (w ⟨0, Nat.one_pos⟩).2 ≤ 500
  rw [e2]
  exact (out_small size).trans (by norm_num)

theorem far_real : avg (SumRequest.real farRequest) (fun v => if decide (∀ i, (v i).2 ≤ 500) then 1 else 0) = 1 :=
  avg_one_on _ fun v hv => if_pos (decide_eq_true (far_real_support v hv))

theorem gauss_low {σ X : ℝ} (hσ : σ ≠ 0) (hX : 999.5 ≤ X) :
    avg (gauss σ X) (fun y : ℤ => if y ≤ 500 then 1 else 0) ≤ .ofReal (exp (-239600 / (2 * σ ^ 2))) := by
  have hθ := Gauss.theta_pos' hσ X
  have ratio (y : ℤ) (hy : y ≤ 500) :
      gauss σ X y ≤ .ofReal (exp (-239600 / (2 * σ ^ 2))) * gauss σ X (y + 400) := by
    rw [Gauss.gauss_apply hσ, Gauss.gauss_apply hσ, ← ENNReal.ofReal_mul (exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Gauss.rho, Gauss.rho, mul_div_assoc', ← exp_add]
    refine div_le_div_of_nonneg_right (exp_le_exp.2 ?_) hθ.le
    have hy' : (y : ℝ) ≤ 500 := by exact_mod_cast hy
    have s2 : 0 < 2 * σ ^ 2 := by positivity
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ s2.le
    push_cast
    nlinarith
  calc avg (gauss σ X) (fun y : ℤ => if y ≤ 500 then 1 else 0)
      ≤ ∑' y : ℤ, .ofReal (exp (-239600 / (2 * σ ^ 2))) * gauss σ X (y + 400) := ENNReal.tsum_le_tsum fun y => by
        dsimp only
        by_cases hy : y ≤ 500
        · rw [if_pos hy, mul_one]; exact ratio y hy
        · rw [if_neg hy, mul_zero]; exact bot_le
    _ = .ofReal (exp (-239600 / (2 * σ ^ 2))) * ∑' y : ℤ, gauss σ X (y + 400) := ENNReal.tsum_mul_left
    _ = .ofReal (exp (-239600 / (2 * σ ^ 2))) := by
        have re := (Equiv.addRight (400 : ℤ)).tsum_eq (fun z => gauss σ X z)
        simp only [Equiv.coe_addRight] at re
        rw [re, PMF.tsum_coe, mul_one]

theorem avg_each_one {α : Type} {n : ℕ} (P : Fin (n + 1) → PMF α) (F : α → ℝ≥0∞) :
    avg (each (n + 1) P) (fun v => F (v 0)) = avg (P 0) F := by
  have h : each (n + 1) P = (P 0).bind fun a => (each n fun j => P j.succ).bind fun w => PMF.pure (Fin.cons a w) := rfl
  rw [h, Core.avg_bind']
  refine congrArg _ (funext fun a => ?_)
  rw [Core.avg_bind']
  simp only [avg_pure, Fin.cons_zero]
  exact Core.avg_const _ _

theorem coin_off {e : ℤ} (h : e ∈ (roundCoin 55).support) : -(1 / 2 : ℝ) ≤ (e : ℝ) / 2 ^ 55 := by
  obtain ⟨i, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
  have hi : (i.val : ℤ) < 2 ^ 55 := by exact_mod_cast i.2
  rw [le_div_iff₀ (by positivity)]
  have : (2 : ℤ) ^ 55 / 2 - i.val ≥ -(2 ^ 54) := by norm_num at hi ⊢; omega
  have h' : ((2 ^ 55 / 2 - i.val : ℤ) : ℝ) ≥ -(2 ^ 54) := by exact_mod_cast this
  push_cast at h' ⊢
  linarith

theorem far_ideal : avg (SumRequest.ideal 1024 farRequest) (fun v => if decide (∀ i, (v i).2 ≤ 500) then 1 else 0) ≤
    .ofReal (exp (-29000)) := by
  let P : Fin 1 → PMF ((Fin 1 → ℤ) × ℤ) := fun _ => coined (each 1 fun _ => roundCoin 55) fun e =>
    idealSum 1024 .two (NoiseDraw.deviation .two) 1 (1000 + ∑ j, ((e j : ℤ) : ℝ) / 2 ^ 55)
  change avg (each 1 P) (fun v => if decide (∀ i, (v i).2 ≤ 500) then 1 else 0) ≤ _
  have σ0 : (2 : ℝ) ≤ NoiseDraw.deviation .two := (Round.table .two).1
  have σ1 : NoiseDraw.deviation .two ≤ 2.0018 := (Round.table .two).2.1
  have σne : NoiseDraw.deviation .two * √1 ≠ 0 := by rw [Real.sqrt_one, mul_one]; linarith
  have small : exp (-239600 / (2 * (NoiseDraw.deviation .two * √1) ^ 2)) ≤ exp (-29000) := by
    refine exp_le_exp.2 ?_
    rw [Real.sqrt_one, mul_one, neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity)]
    nlinarith
  calc avg (each 1 P) (fun v => if decide (∀ i, (v i).2 ≤ 500) then 1 else 0)
      ≤ avg (each 1 P) (fun v => if (v 0).2 ≤ 500 then 1 else 0) := ENNReal.tsum_le_tsum fun v => by
        refine mul_le_mul' le_rfl ?_
        dsimp only
        by_cases h : ∀ i, (v i).2 ≤ 500
        · rw [if_pos (decide_eq_true h), if_pos (h 0)]
        · rw [if_neg (show ¬ (decide (∀ i, (v i).2 ≤ 500) = true) by simpa using h)]; exact bot_le
    _ = avg (P 0) (fun a => if a.2 ≤ 500 then 1 else 0) := avg_each_one P (fun a => if a.2 ≤ 500 then 1 else 0)
    _ ≤ .ofReal (exp (-29000)) := by
        simp only [P, coined, Core.avg_bind']
        refine avg_le_on _ fun e he => ?_
        rw [Core.avg_map]
        have off := coin_off (smudge_each_mem he 0)
        have hX : 999.5 ≤ 1000 + ∑ j : Fin 1, ((e j : ℤ) : ℝ) / 2 ^ 55 := by rw [Fin.sum_univ_one]; linarith
        unfold idealSum
        rw [if_neg (by intro h; cases h), Nat.cast_one]
        exact (gauss_low σne hX).trans (ENNReal.ofReal_le_ofReal small)

theorem capsNeeded : CapsNeeded := by
  unfold CapsNeeded
  rw [val_far, val_far, far_real]
  have lt : ENNReal.ofReal 1.048 * ENNReal.ofReal (exp (-29000)) < 1 := by
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_one]
    refine (ENNReal.ofReal_lt_ofReal_iff one_pos).2 ?_
    have : exp (-29000 : ℝ) ≤ 1 / 2 := by
      rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
      linarith [add_one_le_exp (29000 : ℝ)]
    linarith
  exact ENNReal.rpow_lt_one ((mul_le_mul' le_rfl far_ideal).trans_lt lt) (by norm_num)

theorem smudgingAnswers : SmudgingAnswers := fun k T hT => by
  refine ⟨fun hk => ?_, fun hk x c hx => ?_⟩
  · obtain ⟨x, hs, hn, -, -, -, hfits⟩ := smudgingRuns k T hT
    refine ⟨x, hs, hn, hfits, ?_⟩
    have count : (0 : SmudgeStep → ℕ) x.step < x.step.count 0 := by
      rw [hs]; cases k <;> simp_all [SmudgeStep.count]
    have ok : x.Fits (SmudgeStep.cap T) T ∧ (0 : SmudgeStep → ℕ) x.step < x.step.count 0 := ⟨hfits, count⟩
    rw [val_ask]
    simp only [smudgeBox]
    rw [if_pos ok, Core.avg_map]
    simp only [val_ret, Option.isSome_some, if_true]
    exact Core.avg_const _ _
  · simp only [smudgeBox]
    rw [if_neg]
    rintro ⟨-, h⟩
    rw [hx, hk] at h
    simp [SmudgeStep.count] at h
end Graupel.Lem.Witness
