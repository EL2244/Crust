import Quantum.Witness.MoreBase
import Common.OracleGames.Proof.AlikeRule
import Common.OracleGames.Proof.WholeTop
import Common.Prog
import Common.Oracle
import Common.Laws
/-! # The controls for the norm, and the witnesses on fixed oracles -/
noncomputable section
namespace Quantum.More
open Classical Common Matrix
variable {Q α β : Type} {R : Q → Type} {S : Regs}

theorem sure_event (p : PMF Bool) : (p.toOuterMeasure {_a | True}).toReal = 1 := by
  rw [Set.ofPred_true, (PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (Set.subset_univ _)]; rfl
theorem needsNorm : NeedsNorm := by
  refine ⟨mass_point _, fun h => ?_⟩
  rw [Born, sure_event] at h
  simp [Tree.real, smul_mulVec, mass_smul, mass_point] at h
  norm_num at h
theorem needsUnit : NeedsUnit := by
  refine ⟨trivial, fun h => ?_⟩
  rw [Born, sure_event] at h
  simp only [Tree.real, if_true, mass_smul, mass_point] at h
  norm_num at h

theorem fixed_bind (g : (x : Q) → R x) (p : Prog Q R α) (f : α → Prog Q R β) :
    fixed g (p.bind f) = (fixed g p).bind fun a => fixed g (f a) := fixed_bind' g p f
theorem fixed_last (g : (x : Q) → R x) {t : ℝ} (h : 0 ≤ t ∧ t ≤ 1) (r : Bool) :
    fixed g (last t h (bit r)) true = if r then .ofReal t else 0 := by
  cases r <;> simp [last, bit, fixed, toss, tsum_fintype]
theorem usual_one {t : ℝ} (h : 0 ≤ t ∧ t ≤ 1) : (reads (one ()) t).Usual all (fun _ => bit) 1 1 0 :=
  reads_meets h ⟨(), rfl, rfl⟩

theorem played : Played := by
  have h : (0 : ℝ) ≤ 16 / 25 ∧ (16 / 25 : ℝ) ≤ 1 := by norm_num
  refine ⟨usual_one h, fun _ => ?_, ?_, ?_⟩
  · rw [reads_shadow _ h]
    refine .ask () fun r => ?_
    have e : (if bit r ≠ 0 then toss _ h else .pure 0) =
        (unif (Fin 25)).map fun i => if r && i.1 < 16 then (1 : Fin 2) else 0 := by
      cases r
      · simp [bit]; exact (PMF.map_const _ _).symm
      · have c16 : ENNReal.ofReal (16 / 25) = 16 * 25⁻¹ := by
          rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp [div_eq_mul_inv]
        have c9 : ENNReal.ofReal (1 - 16 / 25) = 9 * 25⁻¹ := by
          rw [show (1 - 16 / 25 : ℝ) = 9 / 25 by norm_num, ENNReal.ofReal_div_of_pos (by norm_num)]; simp [div_eq_mul_inv]
        ext o; fin_cases o <;> simp [bit, toss, tsum_fintype, Fin.sum_univ_succ, c16, c9] <;> ring
    show Alike _ (Prog.draw _ _)
    rw [e]
    refine .map _ _ fun i _ => ?_
    show Alike (.ret _) (.ret _)
    cases (r && decide (i.1 < 16)) <;> exact .ret _
  · rw [reads_shadow _ h]; refine (fixed_last _ h true).trans ?_
    rw [if_pos rfl, ENNReal.ofReal_div_of_pos (by norm_num)]; simp
  · rw [reads_shadow _ h]; exact fixed_last _ h false

/-- A program with uniform coins has rational chances on fixed answers. -/
theorem coins_rational (g : (x : Q) → R x) (c : Common.Coin.Prog Q R α) (a : α) : ∃ r : ℚ, (fixed g (ofCoins c) a).toReal = r := by
  induction c with
  | ret b => by_cases e : a = b <;> [exact ⟨1, by simp [ofCoins, fixed, e]⟩; exact ⟨0, by simp [ofCoins, fixed, e]⟩]
  | ask x k ih => exact ih (g x)
  | coin n k ih =>
    choose r hr using ih
    refine ⟨∑ i, ((n + 1 : ℚ))⁻¹ * r i, ?_⟩
    simp only [ofCoins, fixed, PMF.bind_apply, tsum_fintype]
    rw [ENNReal.toReal_sum fun i _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ENNReal.toReal_mul, hr]; simp [ENNReal.toReal_add]
theorem unplayed : Unplayed := by
  have s := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h : (0 : ℝ) ≤ √2 / 2 ∧ √2 / 2 ≤ (1 : ℝ) := ⟨by positivity, by nlinarith [Real.sqrt_nonneg 2]⟩
  refine ⟨usual_one h, fun ⟨c, hc⟩ => ?_⟩
  obtain ⟨r, hr⟩ := coins_rational (fun _ => true) (c ()) true
  rw [(hc ()).fixed_eq, reads_shadow _ h] at hr
  have e := (congrArg ENNReal.toReal (fixed_last (R := Bits Unit) (fun _ => true) h true)).symm.trans hr
  rw [if_pos rfl, ENNReal.toReal_ofReal h.1] at e
  exact irrational_sqrt_two ⟨2 * r, by push_cast; linarith⟩

theorem stemmed : Stemmed := by
  refine ⟨reads_meets unit ?_, ?_, ?_, fun h => ?_, fun g => ?_⟩
  · simp [Stems]
  · simp [Stems]
  · simp [Stems]
  · exact absurd (h.2.2 true).2.1 (by decide)
  · rw [reads_shadow _ unit]
    exact (congrArg (fun p : PMF Bool => p _) (fixed_last_bit g _)).trans (PMF.pure_apply_self _)
theorem chased : Chased := by
  refine ⟨bit_injective, reads_meets unit ⟨rfl, two_pos, fun a => plain_one a rfl⟩, fun h => ?_, fun g => ?_⟩
  · exact absurd (((h.2 ()).1 ()).2.2 true).2.1 (by decide)
  · rw [reads_shadow _ unit]
    exact (congrArg (fun p : PMF Bool => p _) (fixed_last_bit g _)).trans (PMF.pure_apply_self _)
end Quantum.More
