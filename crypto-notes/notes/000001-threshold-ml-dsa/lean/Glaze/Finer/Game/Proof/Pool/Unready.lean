import Glaze.Finer.Game.Proof.Pool.Late
import Glaze.Finer.Game.Proof.Pool.UnreadyGood
import Glaze.Finer.Game.Proof.Pool.UnreadyHit
import Glaze.Finer.Game.Proof.Pool.UnreadyWeak
-- A copy of `Glaze.Game.Proof.Pool.Unready` for cells of 11 bits and more signers.
/-! # A pool that is ready is sound -/
noncomputable section
namespace Glaze.Game.Hybrid
open Common hiding Vec
open Common.Threshold Classical Links
open scoped ENNReal
variable {Γ : Setting} {α : Type} (C : Finset (Party Γ.ρ))

theorem Links.rows_most {ρ : Row} (h : ρ ∈ rows) : ρ.N ≤ 25 := by
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
theorem Links.late_le (N : Γ.ρ.N ≤ 25) (Qa Qr : ℕ) {D : Prog (Mid Γ) Mid.Ans α} {m : ℕ} (paid : Paid cost D m)
    (K : Party Γ.ρ → Party Γ.ρ → B32) :
    mean (lawWith (lateFlat C Qa Qr true true true) D (start K)) (fun r => ind r.2.2.2.2.2.unready) ≤
      m * (2 * m / 2 ^ 512 + Γ.ρ.N / 2 ^ 256) + (Qr / (prime : ℝ≥0∞) ^ 3 + Qr / (prime : ℝ≥0∞) ^ 3) := by
  have a := lawWith_abs (h := full C Qa Qr) Prod.fst (full_noted C Qa Qr) D ((start K, {}), False)
  have b := lawWith_abs (h := noted C Qa Qr) (h' := lateFlat C Qa Qr true true true) Prod.fst
    (fun x s => (PMF.map_comp ..).trans (PMF.map_id _)) D (start K, {})
  have hit := hit_le C Qa Qr D K
  rw [← a, mean_map] at hit
  rw [← b, ← a, mean_map, mean_map]
  refine le_trans (mean_mono _ fun r hr => ?_) ((mean_add ..).le.trans (add_le_add (stale_le C N Qa Qr paid K)
    ((mean_add ..).le.trans (add_le_add hit (weak_le C N Qa Qr D K)))))
  refine (ind_mono fun un => ?_).trans ((ind_or_le ..).trans (add_le_add le_rfl (ind_or_le ..)))
  by_cases f : r.2.2
  · exact .inl f
  · exact .inr ((unready_cases C N Qa Qr D K r hr f un).imp_right fun w => ⟨f, w⟩)
theorem unready : Unready := by
  intro Γ C Qa Qr D m row _ paid
  have N := rows_most row
  refine (late_odds C (by omega) Qa Qr true true true paid fun _ => Iff.rfl).trans ?_
  have e : odds (lateRun C Qa Qr true true true D) (·.2.2.2.unready) ≤
      m * (2 * m / 2 ^ 512 + Γ.ρ.N / 2 ^ 256) + (Qr / (prime : ℝ) ^ 3 + Qr / (prime : ℝ) ^ 3) := by
    have p : (prime : ℝ≥0∞) ^ 3 ≠ 0 := pow_ne_zero _ (by norm_num)
    have f (n : ℕ) {d : ℝ≥0∞} (h : d ≠ 0) : (n : ℝ≥0∞) / d ≠ ⊤ := ENNReal.div_ne_top (by simp) h
    have f₁ : (2 * m / 2 ^ 512 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top (ENNReal.mul_ne_top (by simp) (by simp)) (by simp)
    have f₂ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top m) (ENNReal.add_ne_top.2 ⟨f₁, f Γ.ρ.N (d := 2 ^ 256) (by simp)⟩)
    have f₃ := ENNReal.add_ne_top.2 ⟨f Qr p, f Qr p⟩
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨f₂, f₃⟩)
      ((mean_lateRun C Qa Qr true true true D fun e => ind e.2.2.2.unready).le.trans (mean_le _ fun K _ => late_le C N Qa Qr paid K))
    rw [ENNReal.toReal_add f₂ f₃, ENNReal.toReal_add (f Qr p) (f Qr p), ENNReal.toReal_mul, ENNReal.toReal_add f₁ (f _ (by simp))] at this
    simpa only [odds, ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.toReal_ofNat] using this
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have le : (m : ℝ) ≤ calls Γ.ρ.N Qa m := by unfold calls; rw [add_assoc]; exact le_add_of_nonneg_right (by positivity)
  generalize calls Γ.ρ.N Qa m = Q at *
  have a : (m : ℝ) * (2 * m / 2 ^ 512) ≤ 7 * Q ^ 2 / 2 ^ 513 := by
    rw [show (m : ℝ) * (2 * m / 2 ^ 512) = 4 * m ^ 2 / 2 ^ 513 by
      rw [show (2 : ℝ) ^ 513 = 2 ^ 512 * 2 from pow_succ _ _]; generalize (2 : ℝ) ^ 512 = y; ring]; gcongr; norm_num
  have b : (m : ℝ) * (Γ.ρ.N / 2 ^ 256) + m / 2 ^ 256 ≤ (Γ.ρ.N + 1) * Q / 2 ^ 256 := by
    rw [show (m : ℝ) * (Γ.ρ.N / 2 ^ 256) + m / 2 ^ 256 = (Γ.ρ.N + 1) * m / 2 ^ 256 by ring]; gcongr
  rw [mul_add] at e
  rw [two_mul, add_div (Qr : ℝ)]
  linarith

end Glaze.Game.Hybrid
