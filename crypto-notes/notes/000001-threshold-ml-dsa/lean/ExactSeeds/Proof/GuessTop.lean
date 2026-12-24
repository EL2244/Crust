import ExactSeeds.Proof.GuessHides
/-! # The bound on a guess, for one message and for whole runs -/
noncomputable section
namespace ExactSeeds.Proof.Guess
open Classical ExactSeeds.Online
open Common.Regularity (fine)
open Common hiding law
open Finset hiding image
open LowerBounds.Exact (law fixedHash Plain muOf)
open scoped BigOperators ENNReal

theorem exists_worst {ι : Type} [Fintype ι] [DecidableEq ι] (b : ℕ) (F : (ι → ℤ) → ℝ≥0∞) :
    ∃ n, ∀ n' : ι → ℤ, (∀ k, 0 ≤ n' k ∧ n' k ≤ b) → F n' ≤ F n := by
  obtain ⟨n, -, h⟩ := exists_max_image (windows (0 : ι → ℤ) (b + 1)) F ⟨0, mem_windows fun i => by simp⟩
  exact ⟨n, fun n' hn => h n' (mem_windows fun i => by have := hn i; simp only [Pi.zero_apply]; omega)⟩

theorem terms_le {r X c : ℝ≥0∞} {L k : ℕ} {f w : ℝ} (f0 : 0 ≤ f) (w0 : 0 ≤ w) (hr : r ≤ L + 1) (hc : c ≤ 2⁻¹ ^ k)
    (hX : r * X ≤ X + .ofReal (f / 2)) (hw : X ≤ .ofReal w) : r * (c + X) ≤ .ofReal ((L + 1) / 2 ^ k + f / 2 + w) := by
  have e : ((L : ℝ≥0∞) + 1) * 2⁻¹ ^ k = .ofReal ((L + 1) / 2 ^ k) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat,
      ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one, div_eq_mul_inv,
      ENNReal.inv_pow]
  rw [ENNReal.ofReal_add (by positivity) w0, ENNReal.ofReal_add (by positivity) (by positivity), ← e, mul_add, add_assoc]
  exact add_le_add (mul_le_mul' hr hc) (hX.trans ((add_comm _ _).le.trans (add_le_add le_rfl hw)))

attribute [local irreducible] rate share big bigAll planLaw
/-- The plan of one message hides its signature, within the terms of one guess. -/
theorem hides (lt : LowTest) (H : Bytes → Out) (S : Setting) (L : ℕ) (a : Rho × Mat) (s : Pair) (k1 : size s.1 ≤ 4)
    (k2 : size s.2 ≤ 4) (msg : Bytes) :
    ∃ B, Hides S (image a.2 s) (planLaw H S L a (image a.2 s) (Stock.sign (fixedHash H) 55 (L + 1) a s) msg) B ∧
      ∑ w1, B w1 ≤ guessTerm S L a.2 := by
  let mu := muOf H a (image a.2 s) msg
  choose n hn using fun w1 : Tops => exists_worst (S.f * 1023) (big H S a.2 s mu w1)
  refine ⟨fun w1 => rate H L a.2 s mu * (share + big H S a.2 s mu w1 (n w1)), ⟨fun p hp => ?_, fun w1 m hm g hg => ?_⟩, ?_⟩
  · have z := mean_planLaw H S L a s msg (φ := fun p => ind (¬ (p.sig ≠ none → p.low = none ∧ p.nonce = none)))
      fun p h => ind_neg fun c => c fun d => absurd h d
    rw [mean_congr (nonce 5) (g' := fun _ => 0) fun y _ => ?_, mean_const, mul_zero, mean_ind_eq_zero] at z
    · exact not_not.1 (z p hp)
    · cases sigOn H a.2 s (muOf H a (image a.2 s) msg) y with
      | none => rfl
      | some σ => exact ind_neg fun c => c fun _ => ⟨rfl, rfl⟩
  · rw [mean_planLaw H S L a s msg fun p h => by rw [h]; exact mul_zero _]
    refine mul_le_mul' le_rfl ((one_top H S a.2 s mu lt k2 w1 m g hg).trans (add_le_add le_rfl (hn w1 m fun k => ?_)))
    exact_mod_cast hm k
  · rw [← mul_sum, sum_add_distrib, sum_big]
    exact terms_le (Common.Regularity.Main.meanFine.1 _) (wide_nonneg _ _) (rate_le H L a.2 s mu) sum_share
      (rate_mul_le H L mu k1 k2 (bigAll_le_signs H S a.2 s mu n)) (bigAll_le_wide H S a.2 s mu n)

theorem guessAmong_of (lt : LowTest) (run : GuessRun) (N : ℕ) : GuessAmong N := fun H S L a s P k1 k2 hP =>
  run H S L a _ _ _ N P (hides lt H S L a s k1 k2) hP
end ExactSeeds.Proof.Guess
