import MoulinHelped.Adaptive.OnBytes.Quantum.Witness.Spec
import MoulinHelped.Adaptive.OnBytes.Quantum.Proof.Figure
/-! # The sizes of the step for ML-KEM -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Superposed.Witness
open Classical Common Finset Real
open _root_.Adaptive.Tables (Box)
set_option exponentiation.threshold 600
variable {G : Setup} {k : Kit G} {B B' c s : ℝ}

theorem root_le {a u : ℝ} (u0 : 0 ≤ u) (h : a ≤ u ^ 2) : √a ≤ u := sqrt_le_iff.2 ⟨u0, h⟩
theorem count_le : ((2 ^ 128 + calls (2 ^ 64) : ℕ) : ℝ) ≤ 1.0001 * 2 ^ 128 := by unfold calls; norm_num
theorem keys_le {m : ℝ} (h : places k ≤ m) : equalKeys k ≤ m ^ 2 / 2 ^ 256 := by
  have m0 : 0 ≤ places k := by unfold places; positivity
  unfold equalKeys
  exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
theorem keys_nonneg (k : Kit G) : 0 ≤ equalKeys k := by
  unfold equalKeys places
  rw [← Nat.cast_mul]
  generalize #k.pairs * k.r = m
  rcases m with _ | m
  · simp
  · push_cast; rw [add_sub_cancel_right]; positivity
theorem rate_le (b0 : 0 ≤ B') (b1 : B' ≤ 1) (h : equalKeys k ≤ 1 / 2 ^ 100) : let r := (seven B B').rate k (2 ^ 128) (2 ^ 32) (2 ^ 128 + calls (2 ^ 64))
    0 ≤ r ∧ r ≤ 12.1 / 2 ^ 256 := by
  have n := count_le
  have κ := keys_nonneg k
  have d : (0.999 : ℝ) ≤ 1 - (8 * ((2 ^ 32 : ℕ) : ℝ) * ((2 ^ 128 : ℕ) : ℝ) + ((2 ^ 128 + calls (2 ^ 64) : ℕ) : ℝ)) * (2 / 2 ^ 256) := by
    generalize ((2 ^ 128 + calls (2 ^ 64) : ℕ) : ℝ) = N at *
    have : (8 * ((2 ^ 32 : ℕ) : ℝ) * ((2 ^ 128 : ℕ) : ℝ) + N) * (2 / 2 ^ 256) ≤ (8 * 2 ^ 32 * 2 ^ 128 + 1.0001 * 2 ^ 128) * (2 / 2 ^ 256) := by
      rw [show ((2 ^ 32 : ℕ) : ℝ) = 2 ^ 32 by norm_num, show ((2 ^ 128 : ℕ) : ℝ) = 2 ^ 128 by norm_num]; gcongr
    exact le_trans (by norm_num) (sub_le_sub_left this 1)
  unfold Walk.rate Box.rate seven
  dsimp only
  generalize 1 - (8 * ((2 ^ 32 : ℕ) : ℝ) * ((2 ^ 128 : ℕ) : ℝ) + ((2 ^ 128 + calls (2 ^ 64) : ℕ) : ℝ)) * (2 / 2 ^ 256) = D at *
  have D0 : 0 < D := lt_of_lt_of_le (by norm_num) d
  refine ⟨by positivity, (div_le_iff₀ D0).2 ?_⟩
  have h' : equalKeys k ≤ 0.001 := h.trans (by norm_num)
  calc 2 / 2 ^ 256 * (2 * (2 + B') + equalKeys k) ≤ 2 / 2 ^ 256 * (2 * (2 + 1) + 0.001) := by gcongr
    _ ≤ 12.1 / 2 ^ 256 * 0.999 := by norm_num
    _ ≤ _ := by gcongr
theorem parts_le {m u v : ℝ} (b0 : 0 ≤ B') (b1 : B' ≤ 1) (c0 : 0 ≤ c) (hc : c ≤ 1 / 2 ^ 255) (hs : s ≤ 1 / 2 ^ 249) (hf : k.K.fail ≤ 1 / 2 ^ 174)
    (hm : places k ≤ m) (m1 : m ≤ 2 ^ 37) (u0 : 0 ≤ u) (v0 : 0 ≤ v) (hu : 2.0001 * 2 ^ 128 * (3 * m * (1 / 2 ^ 255)) ≤ u ^ 2)
    (hv : 2 ^ 128 * (3 * m * (1 / 2 ^ 255)) ≤ v ^ 2) : let w := seven B B'; let n := 2 ^ 128 + calls (2 ^ 64)
    w.root k c (2 ^ 128) (2 ^ 32) n ≤ 22.52 * √(B + equalKeys k) + (28 / 2 ^ 48 + 2 ^ 17 * (u + v)) ∧
    w.rest k c s (2 ^ 128) (2 ^ 32) n ≤ B + (m ^ 2 / 2 ^ 256 + 1.0001 * 2 ^ 128 * (12.1 / 2 ^ 256) + (u + v) ^ 2 + m * (1 / 2 ^ 174) +
      m * (3 * m + 1.0001 * 2 ^ 128) * (1 / 2 ^ 255) + m ^ 2 * (1 / 2 ^ 249)) := by
  intro w n
  have p0 : 0 ≤ places k := by unfold places; positivity
  have m0 := p0.trans hm
  have κ := keys_le hm
  obtain ⟨r0, r1⟩ := rate_le (B := B) b0 b1 (κ.trans (le_trans (by gcongr) (show ((2 : ℝ) ^ 37) ^ 2 / 2 ^ 256 ≤ _ by norm_num)))
  have N : (n : ℝ) ≤ 1.0001 * 2 ^ 128 := count_le
  have q : ((2 ^ 128 : ℕ) : ℝ) = 2 ^ 128 := by norm_num
  have t : √((((2 ^ 128 : ℕ) : ℝ) + n) * (3 * places k * c)) + √(((2 ^ 128 : ℕ) : ℝ) * (3 * places k * c)) ≤ u + v := by
    rw [q]
    refine add_le_add (root_le u0 (le_trans ?_ hu)) (root_le v0 (le_trans ?_ hv))
    · exact mul_le_mul (by linarith) (by gcongr) (by positivity) (by positivity)
    · gcongr
  have T : unused k c (2 ^ 128) n ≤ (u + v) ^ 2 := pow_le_pow_left₀ (by positivity) t 2
  constructor
  · have f := figure_holds (B + equalKeys k) (((2 ^ 128 : ℕ) : ℝ) * w.rate k (2 ^ 128) (2 ^ 32) n) (mul_nonneg (Nat.cast_nonneg _) r0)
    have a : √(2 ^ 32 * (((2 ^ 128 : ℕ) : ℝ) * w.rate k (2 ^ 128) (2 ^ 32) n)) ≤ 3.5 / 2 ^ 48 := by
      refine root_le (by positivity) (le_trans (b := 2 ^ 32 * (2 ^ 128 * (12.1 / 2 ^ 256))) ?_ (by norm_num))
      rw [q]; gcongr
    have b : √(((2 ^ 32 : ℕ) : ℝ) * unused k c (2 ^ 128) n) ≤ 2 ^ 16 * (u + v) := by
      refine root_le (by positivity) ?_
      rw [mul_pow, show ((2 ^ 32 : ℕ) : ℝ) = (2 ^ 16) ^ 2 by norm_num]; gcongr
    show 2 * Box.reach (log (2 ^ 32) / 14) 7 (2 ^ 32) (B + equalKeys k) _ + _ ≤ _
    have e : (28 : ℝ) / 2 ^ 48 = 8 * (3.5 / 2 ^ 48) := by norm_num
    rw [e, show (2 : ℝ) ^ 17 = 2 * 2 ^ 16 by norm_num]
    have key {x y z r a' b' : ℝ} (f : r ≤ 11.26 * x + 4 * a') (a : a' ≤ y) (b : b' ≤ 2 ^ 16 * z) : 2 * r + 2 * b' ≤ 22.52 * x + (8 * y + 2 * 2 ^ 16 * z) := by
      linarith
    exact key f a b
  · have f0 : 0 ≤ k.K.fail := ENNReal.toReal_nonneg
    have a : (n : ℝ) * w.rate k (2 ^ 128) (2 ^ 32) n ≤ 1.0001 * 2 ^ 128 * (12.1 / 2 ^ 256) := mul_le_mul N r1 r0 (by positivity)
    have b : places k * k.K.fail ≤ m * (1 / 2 ^ 174) := by gcongr
    have d : places k * (3 * places k + n) * c ≤ m * (3 * m + 1.0001 * 2 ^ 128) * (1 / 2 ^ 255) := by gcongr
    have e : places k ^ 2 * s ≤ m ^ 2 * (1 / 2 ^ 249) := (mul_le_mul_of_nonneg_left hs (by positivity)).trans (by gcongr)
    show B + equalKeys k + n * w.rate k (2 ^ 128) (2 ^ 32) n + unused k c (2 ^ 128) n + places k * k.K.fail + places k * (3 * places k + n) * c + places k ^ 2 * s ≤ _
    simp only [← add_assoc]
    exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add le_rfl κ) a) T) b) d) e
theorem sizes : Sizes := fun G k B B' c s b0 b1 c0 hc hs hf => by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have p := parts_le (B := B) (u := 1.733 / 2 ^ 56) (v := 1.225 / 2 ^ 56) b0 b1 c0 hc hs hf h (by norm_num) (by positivity) (by positivity) (by norm_num) (by norm_num)
    exact ⟨p.1.trans (add_le_add le_rfl (by norm_num)), p.2.trans (add_le_add le_rfl (by norm_num)), (keys_le h).trans (by norm_num)⟩
  · have p := parts_le (B := B) (u := 2.45 / 2 ^ 45) (v := 1.733 / 2 ^ 45) b0 b1 c0 hc hs hf h le_rfl (by positivity) (by positivity) (by norm_num) (by norm_num)
    exact ⟨p.1.trans (add_le_add le_rfl (by norm_num)), p.2.trans (add_le_add le_rfl (by norm_num)), (keys_le h).trans (by norm_num)⟩
end MoulinHelped.Adaptive.OnBytes.Superposed.Witness
