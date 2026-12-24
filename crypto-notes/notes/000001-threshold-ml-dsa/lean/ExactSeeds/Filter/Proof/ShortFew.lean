import ExactSeeds.Proof.KeptFew
/-! # The means of the two parts of the Fourier sum, for a shorter range of the nonce

The steps are those of `ExactSeeds/Proof/KeptFew`, for each width `W` from `2^20 - 96` to `2^20`, with the shares doubled. -/
noncomputable section
set_option exponentiation.threshold 6000
namespace ExactSeeds.Filter.Proof.Short
open Classical Finset Common Common.Regularity Common.Regularity.Num Common.Regularity.Slots Common.Regularity.Windows
open ExactSeeds.Proof.Kept hiding share level share_nonneg choose_level pow_le_level level_low level_mid level_le sum_share envY shape_envY envY_from envY_near sumsY few many fewMean manyMean
open scoped BigOperators
attribute [local irreducible] ideal slots total power

/-- The sum of moduli over the frequencies that live in at most 128 slots. -/
def few (W : ℕ) (A : Mat) : ℝ := pair 1 128 (dir W) (mix chi (dir 522752)) A
/-- The weighted sum of squares over the other frequencies. -/
def many (W : ℕ) (A : Mat) : ℝ := pair 129 256 (fun x => dir W x ^ 2) (mix (1 / 2 ^ 22) fun x => dir 522752 x ^ 2) A
/-- The bound on all frequencies that live in `s` slots. -/
def share (s : ℕ) : ℝ := if s = 3 ∨ s = 4 then 0.74 / 2 ^ 198 else if s ≤ 9 then 1 / 2 ^ 204 else 1 / 2 ^ 212
/-- The bound on the frequencies that live in one set of `s` slots. -/
def level (s : ℕ) : ℝ := if s ≤ 64 then s.factorial / 256 ^ s * share s else share s / 2 ^ 256

theorem share_nonneg (s : ℕ) : 0 ≤ share s := by unfold share; split_ifs <;> positivity

theorem choose_level (s : ℕ) : Nat.choose 256 s * level s ≤ share s := by
  have := share_nonneg s
  unfold level
  split_ifs
  · have c : (Nat.choose 256 s : ℝ) ≤ (256 : ℕ) ^ s / s.factorial := Nat.choose_le_pow_div s 256
    have f : (0 : ℝ) < s.factorial := by exact_mod_cast s.factorial_pos
    refine (mul_le_mul_of_nonneg_right c (by positivity)).trans_eq ?_
    push_cast
    field_simp
  · have c : (Nat.choose 256 s : ℝ) ≤ 2 ^ 256 := by exact_mod_cast Nat.choose_le_two_pow 256 s
    exact (mul_le_mul_of_nonneg_right c (by positivity)).trans_eq (by field_simp)

theorem pow_le_level {X : ℝ} {s s₀ : ℕ} (hs : s₀ ≤ s) (h10 : 10 ≤ s) (h64 : s ≤ 64) (X0 : 0 ≤ X) (X1 : 256 * X ≤ 1)
    (h : (256 * X) ^ s₀ ≤ s₀.factorial / 2 ^ 212) : X ^ s ≤ level s := by
  have f : (s₀.factorial : ℝ) ≤ s.factorial := by exact_mod_cast Nat.factorial_le hs
  rw [level, if_pos h64, share, if_neg (by omega), if_neg (by omega), mul_one_div, div_right_comm,
    le_div_iff₀ (by positivity), ← mul_pow, mul_comm]
  exact ((pow_le_pow_of_le_one (by positivity) X1 hs).trans h).trans (by gcongr)

variable {W : ℕ} (hW : 1048480 ≤ W ∧ W ≤ 1048576)
include hW
theorem shape_envY : Shape (dir W) := shape_dir (by omega) (by unfold q; omega)
theorem envY_from {r : ℕ} (r0 : 0 < r) (r1 : r ≤ 10000) {d : ℝ} (hd : 8380417 / (3.1415 * 1048480 * r) ≤ d)
    (x : Fq) (h : r ≤ x.valMinAbs.natAbs) : dir W x ≤ d := by
  have w : (1048480 : ℝ) ≤ W := by exact_mod_cast hW.1
  refine (dir_le_beyond dirichlet (W := W) (by omega) (by unfold q; omega) r0 r1 h).trans (le_trans ?_ hd)
  gcongr
theorem envY_near (x : Fq) (h : x.valMinAbs.natAbs ≤ 5) : dir W x ≤ lobe 253300000000000 2077200000000 x.valMinAbs.natAbs / 10 ^ 16 := by
  have h' : (x.valMinAbs.natAbs : ℝ) ≤ 5 := by exact_mod_cast h
  have w : (1048480 : ℝ) ≤ W := by exact_mod_cast hW.1
  have w' : (W : ℝ) ≤ 1048576 := by exact_mod_cast hW.2
  have n0 : (0 : ℝ) ≤ x.valMinAbs.natAbs := Nat.cast_nonneg _
  have a := dir_le_near dirichlet (W := W) (x := x) (by omega) (by unfold q; omega) (by nlinarith [mul_le_mul w' h' n0 (by norm_num)]) (by omega)
  refine le_trans ?_ (le_lobe _ _ _)
  refine a.trans ?_
  generalize (x.valMinAbs.natAbs : ℝ) = n at *
  have b : (3.1415 * 1048480 * n / 8380417 : ℝ) ^ 2 ≤ (3.1415 * W * n / 8380417) ^ 2 := by gcongr
  have c : (3.1416 * W * n / 8380417 : ℝ) ^ 4 ≤ (3.1416 * 1048576 * n / 8380417) ^ 4 := by gcongr
  push_cast
  nlinarith [sq_nonneg n, sq_nonneg (n ^ 2)]
theorem high_Y : power (dir W) 85 ≤ 1.25 ∧ power (dir W) 64 ≤ 1.41 ∧ power (dir W) 32 ≤ 1.99 ∧ power (dir W) 19 ≤ 2.55 := by
  have g := power_le_lobe (shape_envY hW) (N := 5) (by norm_num) (envY_near hW)
    (fun x h => envY_from hW (r := 6) (by norm_num) (by norm_num) (by norm_num) x h)
    (fun x h => envY_from hW (r := 21) (by norm_num) (by norm_num) (by norm_num) x h)
  exact ⟨(g 85 12 (by decide +kernel) (by norm_num)).trans (by norm_num), (g 64 20 (by decide +kernel) (by norm_num)).trans (by norm_num),
    (g 32 49 (by decide +kernel) (by norm_num)).trans (by norm_num), (g 19 77 (by decide +kernel) (by norm_num)).trans (by norm_num)⟩
theorem sumsY : power (dir W) 4 ≤ 5.329 ∧ power (dir W) 2 ≤ 7.993 := by
  obtain ⟨-, a, b, -⟩ := dirichlet W (by omega) (by unfold q; omega)
  have w : (1048480 : ℝ) ≤ W := by exact_mod_cast hW.1
  rw [a, b, div_le_iff₀ (by positivity), div_le_iff₀ (by positivity), show (q : ℝ) = 8380417 by norm_num [q]]
  exact ⟨by nlinarith [mul_le_mul_of_nonneg_left w (sq_nonneg (W : ℝ)), mul_le_mul w w (by norm_num) (by positivity)], by linarith⟩

theorem level_low (J : Finset (Fin 256)) (h1 : 1 ≤ #J) (h4 : #J ≤ 4) :
    (total (dir W) J / q ^ #J) ^ 2 * (total ExactSeeds.Proof.Kept.envW J ^ 6 - 1) ≤ level #J := by
  obtain ⟨-, f85, f64, -, -⟩ := ExactSeeds.Proof.Kept.high_powers
  obtain ⟨g85, g64, -, -⟩ := high_Y hW
  have G := shape_envY hW
  have F := ExactSeeds.Proof.Kept.shape_envW
  have one {a : ℝ} (ha : 0 ≤ a) : 1 ≤ 1 + a := le_add_of_nonneg_right ha
  obtain c | c | c | c : #J = 1 ∨ #J = 2 ∨ #J = 3 ∨ #J = 4 := by omega
  · have hy := total_le G c (by norm_num) (by norm_num) g85
    obtain ⟨i, rfl⟩ := card_eq_one.1 c
    refine (ExactSeeds.Proof.Kept.few_le G F hy (one (by positivity)) (oneSlot ExactSeeds.Proof.Kept.envW 0.0045 i F
      (envW_from (by norm_num) (by norm_num) (by norm_num)))).trans ?_
    rw [card_singleton]
    norm_num [q, level, share]
  · refine (ExactSeeds.Proof.Kept.few_le G F (total_le G c (by norm_num) (by norm_num) g85) (one (by positivity))
      (ExactSeeds.Proof.Kept.large_le F fewSlots.1 (c := 0.82) (δ := 0.0072) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (envW_from (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) f85 c)).trans ?_
    rw [c]
    norm_num [q, level, share]
  · refine (ExactSeeds.Proof.Kept.few_le G F (ExactSeeds.Proof.Kept.large_le G fewSlots.2.1 (c := 0.8) (δ := 0.0006) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (envY_from hW (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) g85 c)
      (one (by positivity)) (ExactSeeds.Proof.Kept.large_le F fewSlots.2.1 (c := 0.81) (δ := 0.003532) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (envW_from (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
        (by norm_num) f85 c)).trans ?_
    rw [c]
    norm_num [q, level, share, Nat.factorial]
  · refine (ExactSeeds.Proof.Kept.few_le G F (ExactSeeds.Proof.Kept.large_le G fewSlots.2.2 (c := 0.74) (δ := 0.0045) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (envY_from hW (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) g64 c)
      (one (by positivity)) (ExactSeeds.Proof.Kept.large_le F fewSlots.2.2 (c := 0.75) (δ := 0.011445) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (envW_from (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
        (by norm_num) f64 c)).trans ?_
    rw [c]
    norm_num [q, level, share, Nat.factorial]

theorem level_mid (J : Finset (Fin 256)) (h5 : 5 ≤ #J) (h9 : #J ≤ 9) :
    (total (dir W) J / q ^ #J) ^ 2 * (total ExactSeeds.Proof.Kept.envW J ^ 6 - 1) ≤ level #J := by
  obtain ⟨-, -, -, f32, f19⟩ := ExactSeeds.Proof.Kept.high_powers
  obtain ⟨-, -, g32, g19⟩ := high_Y hW
  have G := shape_envY hW
  have F := ExactSeeds.Proof.Kept.shape_envW
  have one {a : ℝ} (ha : 0 ≤ a) : 1 ≤ 1 + a := le_add_of_nonneg_right ha
  obtain c | c | c | c | c : #J = 5 ∨ #J = 6 ∨ #J = 7 ∨ #J = 8 ∨ #J = 9 := by omega
  · refine (ExactSeeds.Proof.Kept.few_le G F (total_le G c (by norm_num) (by norm_num) g32) (one (by positivity))
      (ExactSeeds.Proof.Kept.large_le F large_five (c := 0.57) (δ := 0.0045) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (envW_from (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) f32 c)).trans ?_
    rw [c]
    norm_num [q, level, share, Nat.factorial]
  · refine (ExactSeeds.Proof.Kept.few_le G F (total_le G c (by norm_num) (by norm_num) g32) (one (by positivity))
      (ExactSeeds.Proof.Kept.large_le F large_six (c := 0.56) (δ := 0.0065) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (envW_from (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) f32 c)).trans ?_
    rw [c]
    norm_num [q, level, share, Nat.factorial]
  · refine (ExactSeeds.Proof.Kept.few_le G F (total_le G c (by norm_num) (by norm_num) g32) (one (by positivity))
      (ExactSeeds.Proof.Kept.large_le F large_seven (c := 0.55) (δ := 0.0117) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (envW_from (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) f32 c)).trans ?_
    rw [c]
    norm_num [q, level, share, Nat.factorial]
  · refine (ExactSeeds.Proof.Kept.plain_le G F (by norm_num) (by omega) g32 f32).trans ?_
    rw [c]
    norm_num [q, level, share, Nat.factorial]
  · refine (ExactSeeds.Proof.Kept.plain_le G F (by norm_num) (by omega) g19 f19).trans ?_
    rw [c]
    norm_num [q, level, share, Nat.factorial]

theorem level_le (J : Finset (Fin 256)) (h1 : 1 ≤ #J) (h128 : #J ≤ 128) :
    (total (dir W) J / q ^ #J) ^ 2 * (total ExactSeeds.Proof.Kept.envW J ^ 6 - 1) ≤ level #J := by
  obtain ⟨-, -, -, -, f19⟩ := ExactSeeds.Proof.Kept.high_powers
  obtain ⟨-, -, -, g19⟩ := high_Y hW
  obtain ⟨g4, g2⟩ := sumsY hW
  obtain ⟨f4, f3, f2⟩ := ExactSeeds.Proof.Kept.low_powers
  have G := shape_envY hW
  have F := ExactSeeds.Proof.Kept.shape_envW
  by_cases c4 : #J ≤ 4
  · exact level_low hW J h1 c4
  by_cases c9 : #J ≤ 9
  · exact level_mid hW J (by omega) c9
  by_cases c13 : #J ≤ 13
  · exact (ExactSeeds.Proof.Kept.plain_le G F (by norm_num) (by omega) g19 f19).trans (pow_le_level (s₀ := 10) (by omega) (by omega) (by omega)
      (by positivity) (by norm_num [q]) (by norm_num [q, Nat.factorial]))
  by_cases c64 : #J ≤ 64
  · exact (ExactSeeds.Proof.Kept.plain_le G F (by norm_num) (by omega) g4 f4).trans (pow_le_level (s₀ := 14) (by omega) (by omega) c64
      (by positivity) (by norm_num [q]) (by norm_num [q, Nat.factorial]))
  rw [level, if_neg c64, share, if_neg (by omega), if_neg c9]
  by_cases c85 : #J ≤ 85
  · exact (ExactSeeds.Proof.Kept.plain_le G F (by norm_num) (by omega) ((power_anti G (show 2 ≤ 3 by norm_num)).trans g2) f3).trans
      ((pow_le_pow_of_le_one (by positivity) (by norm_num [q]) (show 65 ≤ #J by omega)).trans (by norm_num [q]))
  · exact (ExactSeeds.Proof.Kept.plain_le G F (by norm_num) (by omega) g2 f2).trans
      ((pow_le_pow_of_le_one (by positivity) (by norm_num [q]) (show 86 ≤ #J by omega)).trans (by norm_num [q]))

omit hW in
theorem sum_share : ∑ s ∈ Icc 1 128, share s ≤ 1.8 / 2 ^ 198 := by
  have rest : ∑ s ∈ Ioc 9 128, share s ≤ #(Ioc 9 128) • (1 / 2 ^ 212 : ℝ) := sum_le_card_nsmul _ _ _ fun s hs => by
    have := (mem_Ioc.1 hs).1
    rw [share, if_neg (by omega), if_neg (by omega)]
  rw [show Icc 1 128 = Ioc 0 128 from by ext s; simp only [mem_Icc, mem_Ioc]; omega,
    ← sum_Ioc_consecutive _ (Nat.zero_le 9) (show 9 ≤ 128 by norm_num)]
  refine (add_le_add le_rfl rest).trans ?_
  simp only [sum_Ioc_succ_top (Nat.zero_le _), Ioc_self, sum_empty, share, Nat.card_Ioc]
  norm_num

theorem fewMean : 𝔼 A, few W A ≤ 1.8 / 2 ^ 198 :=
  ((ExactSeeds.Proof.Kept.pairMean 1 128 (dir W) ExactSeeds.Proof.Kept.envW level (shape_envY hW) ExactSeeds.Proof.Kept.shape_envW (level_le hW)).trans (sum_le_sum fun s _ => choose_level s)).trans sum_share

theorem manyMean : (∀ A, 0 ≤ many W A) ∧ 𝔼 A, many W A ≤ 1 / 2 ^ 1674 := by
  have G := ExactSeeds.Proof.Kept.shape_sq (shape_envY hW)
  have F := ExactSeeds.Proof.Kept.shape_sqW
  refine ⟨ExactSeeds.Proof.Kept.pair_nonneg G F, (ExactSeeds.Proof.Kept.pairMean 129 256 _ _ (fun _ => (7.993 ^ 2 * 18.031 ^ 6 / q ^ 2) ^ 129) G F
    fun J h1 h2 => ?_).trans ?_⟩
  · exact (ExactSeeds.Proof.Kept.plain_le G F one_pos (by omega) (le_trans (le_of_eq (by simp only [power, pow_one])) (sumsY hW).2) ExactSeeds.Proof.Kept.square_powers.2).trans
      (pow_le_pow_of_le_one (by positivity) (by norm_num [q]) h1)
  · have c : ∑ s ∈ Icc 129 256, (Nat.choose 256 s : ℝ) ≤ 2 ^ 256 := by
      have : ∑ s ∈ Icc 129 256, Nat.choose 256 s ≤ 2 ^ 256 := by
        rw [← Nat.sum_range_choose]
        exact sum_le_sum_of_subset fun s hs => mem_range.2 (by have := (mem_Icc.1 hs).2; omega)
      exact_mod_cast this
    rw [← sum_mul]
    exact (mul_le_mul_of_nonneg_right c (by positivity)).trans (by norm_num [q])

end ExactSeeds.Filter.Proof.Short
