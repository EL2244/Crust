import MoulinTables.Proof.Three
import MoulinTables.Proof.Tests.Total
import Common.KeyOnly.Proof.Swap

/-! # The form in three rounds meets its premises -/
noncomputable section
namespace MoulinTables
open Common Classical Real
open MoulinCores (bits)

theorem Tests.widest_le {m : ℕ} (h : m + 1 ≤ mostSeeds) : widest m ≤ 0.0294 := by
  have hm : (m : ℝ) + 1 ≤ 5200300 := by exact_mod_cast h
  have L : Row.three.circle = 2 ^ 17 / (8 / 3 * (516 * 8380417 / 2 ^ 17)) := by norm_num [Row.circle, Row.n, Row.v₁, Row.v₂, Row.step₁, Row.k₁, Row.k₂, q]
  have L0 : 0 < Row.three.circle := by rw [L]; norm_num
  have L1 : Row.three.circle ≤ 1.4899 := by rw [L]; norm_num
  have rt : √((m : ℝ) + 1) ≤ 2280.5 := sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  have P : (prime : ℝ) = 506115506930881 := by norm_num [prime, q]
  have ld : lead m ≤ Row.three.level / Row.three.circle + 0.005927 := by
    rw [lead, div_le_iff₀ (by norm_num)]
    refine (Int.ceil_lt_add_one _).le.trans ?_
    rw [P]
    linarith
  have := mul_le_mul_of_nonneg_left ld L0.le
  rw [mul_add, mul_div_cancel₀ _ L0.ne'] at this
  unfold widest margin
  linarith

theorem threeOk (hv : Verdict) (hk : KnownErrors) : ThreeOk := fun m hm =>
  { wide := Tests.widest_le hm
    small₁ := fun _ _ _ => by simp
    small₂ := fun v => by
      rw [← mean_ind]
      simp only [three]
      rw [PMF.monad_map_eq_map, mean_map, mean_unif_prod, mean_comm, ← mean_const (unif Dial) (ENNReal.ofReal (bits 340))]
      exact mean_mono _ fun e _ => (mean_ind ..).trans_le ((hk m).1 v e)
    verdict := fun s x r φ c D fit short _ small => by
      have all := hv m s c ⟨r, x, (fun i => (product x s i : Short)) - ∑ U, r.known U - r.reply, 0⟩ φ
        (D - statistic s ⟨r, x, (fun i => (product x s i : Short)) - ∑ U, r.known U - r.reply, 0⟩ c - ∑ U, (φ.known U).1 - widened φ.reply)
        hm fit short small (by simp only; abel)
      have eD : statistic s ⟨r, x, (fun i => (product x s i : Short)) - ∑ U, r.known U - r.reply, 0⟩ c + (Kit.mk φ
          (D - statistic s ⟨r, x, (fun i => (product x s i : Short)) - ∑ U, r.known U - r.reply, 0⟩ c - ∑ U, (φ.known U).1 - widened φ.reply, 0)
          0).mask = D := by
        simp only [Kit.mask]; abel
      simp only [eD] at all
      exact ⟨KeyOnly.measure_le_one .., all⟩ }

end MoulinTables
