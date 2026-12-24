import MoulinMajority.Proof.Combined.Num
import MoulinMajority.WithoutKeyFile.Model.Bytes.Combined
import MoulinMajority.WithoutKeyFile.Proof.Combined.Terms
open MoulinMajority.OnBytes MoulinMajority.Reduction
noncomputable section
namespace MoulinMajority.WithoutKeyFile.OnBytes
open Classical Finset Shared.Games Moulin.Proof MoulinMajority.WithoutKeyFile _root_.Real
open Common (Gains)
set_option exponentiation.threshold 6000

structure Fine (v : Gains) (q d h : ℝ) : Prop where
  hideX : ∀ (N : ℕ) (μ : ℝ), max 0 (v.hideX 2 N μ) ≤ 2 * √(2 * d * q * μ)
  hideE : ∀ (N : ℕ) (μ : ℝ), 0 ≤ μ → max 0 (v.hideE 2 N μ) ≤ (N + 2 * h + 2 ^ 162) * μ
  collide : ∀ N : ℕ, N ≤ 2 ^ 171 + 2 ^ 130 → max 0 (v.collide 2 N (1 / 2 ^ 512)) ≤ 1 / 2 ^ 100
  freshX : ∀ N : ℕ, N ≤ 2 ^ 171 + 2 ^ 130 → max 0 (v.freshX 2 N 1 (1 / 2 ^ 512)) ≤ 1 / 2 ^ 160
  freshE : ∀ N : ℕ, N ≤ 2 ^ 171 + 2 ^ 130 → max 0 (v.freshE 2 N 1 (1 / 2 ^ 512)) ≤ 1 / 2 ^ 300
  search : ∀ N : ℕ, N ≤ 2 ^ 171 + 2 ^ 130 → max 0 (v.search 3 N (1 / 2 ^ 512)) ≤ 1 / 2 ^ 290
  odd : ∀ N : ℕ, N ≤ 2 ^ 171 + 2 ^ 130 → max 0 (v.search 2 N (1 / 2 ^ 310)) ≤ 1 / 2 ^ 93
  core : ∃ q d h : ℕ, q + h ≤ 2 ^ 190 ∧ ∀ C n0 n1 K D,
    coreBound C Chain.law21 ((((v.under (2 * ·) n0).under id 0).under (max · 1) 0).under id n1) K D ≤
      coreBound C Chain.law21 (Gains.quantum q d h) (K + n1 + n0) D
  signs : 0 ≤ q ∧ 0 ≤ d ∧ 0 ≤ h ∧ h ≤ 2 ^ 181

theorem price_fine {Q D N : ℝ} (q0 : 0 ≤ Q) (hq : Q ≤ 2 ^ 180) (hd : D ≤ 2 ^ 32) (n0 : 0 ≤ N) (hn : N ≤ 2 ^ 182) :
    Mix.price (3 * Q) (3 * D) N (1 / 2 ^ 512) ≤ 1 / 2 ^ 100 := by
  unfold Mix.price
  have a : √(2 * (3 * D) * (3 * Q)) ≤ 17 * 2 ^ 104 := root_le (by norm_num) <|
    calc 2 * (3 * D) * (3 * Q) ≤ 2 * (3 * 2 ^ 32) * (3 * 2 ^ 180) := by gcongr
      _ ≤ _ := by norm_num
  have b : √(6 * N) ≤ 2 ^ 93 := root_le (by norm_num) <|
    calc 6 * N ≤ 6 * 2 ^ 182 := by gcongr
      _ ≤ _ := by norm_num
  calc (8 * √(2 * (3 * D) * (3 * Q)) + √(6 * N)) ^ 2 * ((3 * Q + N) * (1 / 2 ^ 512))
      ≤ (8 * (17 * 2 ^ 104) + 2 ^ 93) ^ 2 * ((3 * 2 ^ 180 + 2 ^ 182) * (1 / 2 ^ 512)) := by gcongr
    _ ≤ 1 / 2 ^ 100 := by norm_num

theorem fine_mixed {q d h s : ℕ} (hq : q ≤ 2 ^ 180) (hd : d ≤ 2 ^ 32) (hh : h ≤ 2 ^ 180) (hs : s ≤ 2 ^ 161) :
    Fine (Mix.mixed q d (h + s)) q d h := by
  have q1 : (q : ℝ) ≤ 2 ^ 180 := by exact_mod_cast hq
  have d1 : (d : ℝ) ≤ 2 ^ 32 := by exact_mod_cast hd
  have h1 : (h : ℝ) ≤ 2 ^ 180 := by exact_mod_cast hh
  have s1 : (s : ℝ) ≤ 2 ^ 161 := by exact_mod_cast hs
  have q0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have d0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have h0 : (0 : ℝ) ≤ h := Nat.cast_nonneg _
  have s0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  refine ⟨fun N μ => ?_, fun N μ μ0 => max_le (by positivity) ?_, fun N hN => max_le (by positivity) ?_,
    fun N hN => max_le (by positivity) ?_, fun N hN => max_le (by positivity) ?_, fun N hN => max_le (by positivity) ?_,
    fun N hN => max_le (by positivity) ?_, ⟨2 * q, d, 2 * (h + s), by omega, fun C n0 n1 K D => (Byte.core_mixed C q d _ n0 n1 K D).le⟩, q0, d0, h0, h1.trans (by norm_num)⟩
  all_goals simp only [Mix.mixed, Gains.quantum, Nat.cast_ofNat, Nat.cast_one, Nat.cast_add, mul_one,
    show max (2 * 2 - 1 : ℝ) 0 = 3 by norm_num]
  all_goals have n0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  · exact max_le (by positivity) le_rfl
  · exact mul_le_mul_of_nonneg_right (by linarith [show (2 : ℝ) * 2 ^ 161 = 2 ^ 162 by norm_num]) μ0
  all_goals have n1 : (N : ℝ) ≤ 2 ^ 171 + 2 ^ 130 := by exact_mod_cast hN
  · exact price_fine q0 q1 d1 (by positivity) (by linarith [show ((2 : ℝ) ^ 171 + 2 ^ 130) + 2 * (2 ^ 180 + 2 ^ 161) ≤ 2 ^ 182 by norm_num])
  · refine root_le (by norm_num) ?_
    calc _ ≤ (2 * 2 ^ 180 + ((2 ^ 171 + 2 ^ 130) + 2 * (2 ^ 180 + 2 ^ 161))) * (1 / 2 ^ 512 : ℝ) := by gcongr
      _ ≤ _ := by norm_num
  · calc _ ≤ (2 * 2 ^ 180 + ((2 ^ 171 + 2 ^ 130) + 2 * (2 ^ 180 + 2 ^ 161))) * (1 / 2 ^ 512 : ℝ) := by gcongr
      _ ≤ _ := by norm_num
  · have a : √((N + 3 * (h + s)) * (1 / 2 ^ 512)) ≤ (1 / 2 ^ 150 : ℝ) := root_le (by norm_num) <|
      calc _ ≤ ((2 ^ 171 + 2 ^ 130) + 3 * (2 ^ 180 + 2 ^ 161)) * (1 / 2 ^ 512 : ℝ) := by gcongr
        _ ≤ _ := by norm_num
    have b : √(3 * d * q * (1 / 2 ^ 512)) ≤ (1 / 2 ^ 149 : ℝ) := root_le (by norm_num) <|
      calc _ ≤ 3 * 2 ^ 32 * 2 ^ 180 * (1 / 2 ^ 512 : ℝ) := by gcongr
        _ ≤ _ := by norm_num
    calc _ ≤ (1 / 2 ^ 150 + 2 * (1 / 2 ^ 149) : ℝ) ^ 2 := by gcongr
      _ ≤ _ := by norm_num
  · have a : √((N + 2 * (h + s)) * (1 / 2 ^ 310)) ≤ (1 / 2 ^ 64 : ℝ) := root_le (by norm_num) <|
      calc _ ≤ ((2 ^ 171 + 2 ^ 130) + 2 * (2 ^ 180 + 2 ^ 161)) * (1 / 2 ^ 310 : ℝ) := by gcongr
        _ ≤ _ := by norm_num
    have b : √(2 * d * q * (1 / 2 ^ 310)) ≤ (1 / 2 ^ 48 : ℝ) := root_le (by norm_num) <|
      calc _ ≤ 2 * 2 ^ 32 * 2 ^ 180 * (1 / 2 ^ 310 : ℝ) := by gcongr
        _ ≤ _ := by norm_num
    calc _ ≤ (1 / 2 ^ 64 + 2 * (1 / 2 ^ 48) : ℝ) ^ 2 := by gcongr
      _ ≤ _ := by norm_num

theorem fine_counted {h s : ℕ} (hh : h ≤ 2 ^ 180) (hs : s ≤ 2 ^ 161) : Fine (Gains.counted (h + s)) (0 : ℕ) (0 : ℕ) h := by
  have h1 : (h : ℝ) ≤ 2 ^ 180 := by exact_mod_cast hh
  have s1 : (s : ℝ) ≤ 2 ^ 161 := by exact_mod_cast hs
  have h0 : (0 : ℝ) ≤ h := Nat.cast_nonneg _
  have s0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  refine ⟨fun N μ => max_le (by positivity) ?_, fun N μ μ0 => max_le (by positivity) ?_, fun N hN => max_le (by positivity) ?_,
    fun N hN => max_le (by positivity) ?_, fun N hN => max_le (by positivity) ?_, fun N hN => max_le (by positivity) ?_,
    fun N hN => max_le (by positivity) ?_, ⟨2 * (h + s), 0, 0, by omega, fun C n0 n1 K D => Byte.core_counted C _ n0 n1 K D⟩, Nat.cast_nonneg _, Nat.cast_nonneg _, h0,
    h1.trans (by norm_num)⟩
  all_goals simp only [Gains.counted, Nat.cast_ofNat, Nat.cast_one, Nat.cast_add, mul_one]
  all_goals have n0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  · positivity
  · exact mul_le_mul_of_nonneg_right (by linarith [show (2 : ℝ) * 2 ^ 161 = 2 ^ 162 by norm_num]) μ0
  all_goals have n1 : (N : ℝ) ≤ 2 ^ 171 + 2 ^ 130 := by exact_mod_cast hN
  · have c : (2 * (h + s) + N : ℝ) ≤ 2 ^ 182 := by linarith [show (2 : ℝ) * (2 ^ 180 + 2 ^ 161) + (2 ^ 171 + 2 ^ 130) ≤ 2 ^ 182 by norm_num]
    exact (Byte.pair_small (by positivity) c).trans (by norm_num)
  · positivity
  · calc _ ≤ (2 * (2 ^ 180 + 2 ^ 161) + (2 ^ 171 + 2 ^ 130)) * (1 / 2 ^ 512 : ℝ) := by gcongr
      _ ≤ _ := by norm_num
  · calc _ ≤ (3 * (2 ^ 180 + 2 ^ 161) + (2 ^ 171 + 2 ^ 130)) * (1 / 2 ^ 512 : ℝ) := by gcongr
      _ ≤ _ := by norm_num
  · calc _ ≤ (2 * (2 ^ 180 + 2 ^ 161) + (2 ^ 171 + 2 ^ 130)) * (1 / 2 ^ 310 : ℝ) := by gcongr
      _ ≤ _ := by norm_num

variable {v : Gains} {q d h : ℝ}
theorem Fine.outer (t : Fine v q d h) {N : ℕ} (hN : N ≤ 2 ^ 171 + 2 ^ 130) :
    max 0 (v.freshX 2 N 1 (1 / 2 ^ 512)) + (max 0 (v.hideX 2 N (2 / 2 ^ 256)) + 3 * max 0 (v.hideX 2 N ((N : ℝ) / 2 ^ 512))) ≤
      2.001 * √(d * q / 2 ^ 254) + 1 / 2 ^ 160 := by
  obtain ⟨q0, d0, -⟩ := t.signs
  have n1 : (N : ℝ) ≤ 2 ^ 171 + 2 ^ 130 := by exact_mod_cast hN
  have a := t.hideX N (2 / 2 ^ 256)
  have b := t.hideX N (N / 2 ^ 512)
  rw [show 2 * d * q * (2 / 2 ^ 256) = d * q / 2 ^ 254 by ring] at a
  have c : √(2 * d * q * (N / 2 ^ 512)) ≤ 1 / 6000 * √(d * q / 2 ^ 254) := root_le (by positivity) <| by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    calc _ = d * q * (2 * N / 2 ^ 512) := by ring
      _ ≤ d * q * (2 * (2 ^ 171 + 2 ^ 130) / 2 ^ 512) := by gcongr
      _ ≤ d * q * ((1 / 6000) ^ 2 / 2 ^ 254) := mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
      _ = _ := by ring
  linarith [t.freshX N hN]
theorem Fine.inner (t : Fine v q d h) {N : ℕ} (hN : N ≤ 2 ^ 171 + 2 ^ 130) :
    max 0 (v.freshE 2 N 1 (1 / 2 ^ 512)) + 1 / 2 ^ 256 + (max 0 (v.hideE 2 N (2 / 2 ^ 256)) + 3 * max 0 (v.hideE 2 N ((N : ℝ) / 2 ^ 512)) +
      max 0 (v.collide 2 N (1 / 2 ^ 512)) + 3 * (N : ℝ) / 2 ^ 256 + 3 * (N : ℝ) ^ 2 / 2 ^ 512) ≤ h / 2 ^ 254 + 21 / 2 ^ 87 := by
  obtain ⟨-, -, h0, h1⟩ := t.signs
  have n0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have n1 : (N : ℝ) ≤ 2 ^ 171 + 2 ^ 130 := by exact_mod_cast hN
  have a := (t.hideE N (2 / 2 ^ 256) (by positivity)).trans
    (show _ ≤ ((2 ^ 171 + 2 ^ 130) + 2 * h + 2 ^ 162) * (2 / 2 ^ 256 : ℝ) by gcongr)
  have b := (t.hideE N (N / 2 ^ 512) (by positivity)).trans
    (show _ ≤ ((2 ^ 171 + 2 ^ 130) + 2 * 2 ^ 181 + 2 ^ 162) * ((2 ^ 171 + 2 ^ 130) / 2 ^ 512 : ℝ) by gcongr)
  have c : 3 * (N : ℝ) / 2 ^ 256 ≤ 3 * (2 ^ 171 + 2 ^ 130) / 2 ^ 256 := by gcongr
  have e : 3 * (N : ℝ) ^ 2 / 2 ^ 512 ≤ 3 * (2 ^ 171 + 2 ^ 130) ^ 2 / 2 ^ 512 := by gcongr
  rw [show ((2 ^ 171 + 2 ^ 130) + 2 * h + 2 ^ 162) * (2 / 2 ^ 256 : ℝ) = h / 2 ^ 254 + ((2 ^ 171 + 2 ^ 130) + 2 ^ 162) * (2 / 2 ^ 256) by ring] at a
  have num : (1 : ℝ) / 2 ^ 300 + 1 / 2 ^ 256 + ((2 ^ 171 + 2 ^ 130) + 2 ^ 162) * (2 / 2 ^ 256) +
      3 * (((2 ^ 171 + 2 ^ 130) + 2 * 2 ^ 181 + 2 ^ 162) * ((2 ^ 171 + 2 ^ 130) / 2 ^ 512)) + 1 / 2 ^ 100 + 3 * (2 ^ 171 + 2 ^ 130) / 2 ^ 256 +
      3 * (2 ^ 171 + 2 ^ 130) ^ 2 / 2 ^ 512 ≤ 21 / 2 ^ 87 := by norm_num
  linarith [t.freshE N hN, t.collide N hN]
theorem Fine.slack (t : Fine v q d h) {N : ℕ} (hN : N ≤ 2 ^ 171 + 2 ^ 130) :
    max 0 (v.collide 2 N (1 / 2 ^ 512)) + (N : ℝ) ^ 2 / 2 ^ 513 ≤ 1 / 2 ^ 99 := by
  have n1 : (N : ℝ) ≤ 2 ^ 171 + 2 ^ 130 := by exact_mod_cast hN
  have e : (N : ℝ) ^ 2 / 2 ^ 513 ≤ (2 ^ 171 + 2 ^ 130) ^ 2 / 2 ^ 513 := by gcongr
  linarith [t.collide N hN, show (1 : ℝ) / 2 ^ 100 + (2 ^ 171 + 2 ^ 130) ^ 2 / 2 ^ 513 ≤ 1 / 2 ^ 99 by norm_num]
variable {G : Setup} {k : Kit G}
theorem Fine.forging (t : Fine v q d h) {A : ByteAdversary G Win} {M : ℕ} {Y : ℝ} (hnb : G.maxRuns ≤ 2 ^ 64) (hR : G.maxKeys ≤ 2 ^ 23)
    (hB : G.maxBatches ≤ 2 ^ 64) (hN : G.maxAttempts ≤ 2 ^ 60) (hM : M ≤ 2 ^ 81) (hY : Solved k A Y) :
    Approvals.forging k 4096 v M A ≤ 1 / 2 ^ 89 + lattice G Y + 1 / 2 ^ 100 :=
  add_le_add (bound_of_core t.core hnb hR hB hN hM hY) (by
    rw [Byte.staged_collide]; exact (le_max_right ..).trans (t.collide _ (by omega)))
theorem kem_small {M : ℕ} (c : Caps k M) :
    (k.m : ℝ) * #{h | k.host h = h} * (k.K.fail + k.m * (#{h | k.host h = h} + 1) * k.K.clash) ≤ 1 / 2 ^ 114 := by
  have m : (k.m : ℝ) ≤ 2 ^ 39 := by have : k.m ≤ 2 ^ 39 := by unfold Caps at c; tauto
                                    exact_mod_cast this
  have H : (#{h | k.host h = h} : ℝ) ≤ 2 ^ 20 := by have : #{h | k.host h = h} ≤ 2 ^ 20 := by unfold Caps at c; tauto
                                                    exact_mod_cast this
  have f : k.K.fail ≤ 1 / 2 ^ 174 := by unfold Caps at c; tauto
  have e : k.K.clash ≤ 1 / 2 ^ 255 := by unfold Caps at c; tauto
  have f0 : 0 ≤ k.K.fail := ENNReal.toReal_nonneg
  have e0 : 0 ≤ k.K.clash := ENNReal.toReal_nonneg
  calc _ ≤ (2 : ℝ) ^ 39 * 2 ^ 20 * (1 / 2 ^ 174 + 2 ^ 39 * (2 ^ 20 + 1) * (1 / 2 ^ 255)) := by gcongr
    _ ≤ _ := by norm_num
end MoulinMajority.WithoutKeyFile.OnBytes
