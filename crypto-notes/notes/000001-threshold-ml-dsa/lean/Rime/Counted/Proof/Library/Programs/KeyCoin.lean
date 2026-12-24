import Cost.Proof.BoxDraw
import Rime.Counted.Proof.Library.BoxGiven
import Rime.Counted.Proof.Library.Programs.BoxLeast
import Rime.Counted.Proof.Library.Programs.KeyLaw
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option exponentiation.threshold 1200
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8000
namespace Rime.Counted.Library.Programs.Key
open Classical Finset Shared.Games Shared.GamesRime Cost.Val Common Rime.Counted.Library.Programs.Box
open Cost.Data (code)
open Rime.Constants (coin)
variable {Q : Type} {R : Q → Type} {J : Port Q R} {E : Library} {δ : ENNReal} {c : Code} {p q : ℝ}

theorem coin_near (h0 : 0 ≤ q) (h1 : q ≤ p) (h2 : p ≤ 1) {e : ℝ} (he : p ≤ q + e) (s : Set Bool) :
    (coin p).toOuterMeasure s ≤ (coin q).toOuterMeasure s + .ofReal e := by
  simp only [PMF.toOuterMeasure_apply_fintype, Fintype.sum_bool, Set.indicator, coin_true h2, coin_true (h1.trans h2),
    coin_false h0 (h1.trans h2), coin_false (h0.trans h1) h2]
  split_ifs
  · rw [← ENNReal.ofReal_add (by linarith) (by linarith), ← ENNReal.ofReal_add h0 (by linarith)]
    exact le_add_right (ENNReal.ofReal_le_ofReal (by linarith))
  · simp only [add_zero]; exact (ENNReal.ofReal_le_ofReal he).trans ENNReal.ofReal_add_le
  · simp only [zero_add]; exact le_add_right (ENNReal.ofReal_le_ofReal (by linarith))
  · simp
theorem coin_below {N F : ℕ} [NeZero N] (h : F ≤ N) : (unif (Fin N)).map (fun u => decide (u.val < F)) = coin (F / N) := by
  have p : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  refine bool_ext ?_
  rw [coin_true ((div_le_one p).2 (by exact_mod_cast h)), PMF.map_apply, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_fin]
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  rw [show filter (fun u : Fin N => true = decide (u.val < F)) univ = filter (fun u : Fin N => u.val < F) univ by simp,
    Fin.card_filter_val_lt, min_eq_right h, ENNReal.ofReal_div_of_pos p, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  rfl
def cut (p : ℝ) : ℕ := ⌊p * (2 ^ 1100 : ℕ)⌋₊
theorem cut_le (h : p ≤ 1) : cut p ≤ 2 ^ 1100 := Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg _) h)
theorem cut_size (h : p ≤ 1) : (cut p).size + 1 ≤ 1102 := by
  have := Nat.size_le_size (cut_le h); rw [Nat.size_pow] at this; omega
theorem cut_near (hδ : 1 / 2 ^ 1000 ≤ δ) (h0 : 0 ≤ p) (h : p ≤ 1) (s : Set Bool) : (coin p).toOuterMeasure s ≤
    ((unif (Fin (2 ^ 1100))).map fun u => decide (u.val < cut p)).toOuterMeasure s + δ * (1 : ℕ) := by
  have P : (0 : ℝ) < (2 ^ 1100 : ℕ) := by positivity
  rw [coin_below (cut_le h)]
  refine (coin_near (e := 1 / (2 ^ 1100 : ℕ)) (by positivity) ((div_le_iff₀ P).2 (Nat.floor_le (by positivity))) h ?_ s).trans
    (add_le_add_right ?_ _)
  · rw [← add_div, le_div_iff₀ P]; exact (Nat.lt_floor_add_one _).le
  · rw [Nat.cast_one, mul_one, ENNReal.ofReal_div_of_pos P, ENNReal.ofReal_one, ENNReal.ofReal_natCast]
    refine le_trans (ENNReal.div_le_div_left ?_ _) hδ
    rw [Nat.cast_pow]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)
theorem flip_made : Made 1200 fun c => ∀ (E : Library) [Dice E] (δ : ENNReal), 1 / 2 ^ 1000 ≤ δ → ∀ (Q : Type) (R : Q → Type) (J : Port Q R)
    (p : ℝ) w, 0 ≤ p → p ≤ 1 → sized 1102 (cut p) w → _root_.Cost.Ex E δ J w (sample (coin p)) (sized 2) c 12000 := by
  apply Exists.intro; refine ⟨fun E _ δ hδ Q R J p w h0 h1 hw => ?_, ?_⟩
  · have : Has _ _ w := ⟨hw⟩
    have H : _root_.Cost.Ex E δ noCalls w ((fun u : Fin (2 ^ 1100) => decide (u.val < cut p)) <$> sample (unif _)) _ _ _ := inferInstance
    exact (H.stand (K := 1) (cut_near hδ h0 h1)).mono (fun _ _ => id) (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
end Rime.Counted.Library.Programs.Key
