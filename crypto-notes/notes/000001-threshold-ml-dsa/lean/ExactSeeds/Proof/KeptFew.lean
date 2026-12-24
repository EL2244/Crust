import ExactSeeds.Proof.KeptPair
import ExactSeeds.Proof.KeptPowers
/-! # The means of the two parts of the Fourier sum

In the sum of moduli the frequencies that live in three or four slots carry the bound. In the sum of squares each slot
gives a factor under `2^-14.9`. -/
noncomputable section
set_option exponentiation.threshold 6000
namespace ExactSeeds.Proof.Kept
open Classical Finset Common Common.Regularity Common.Regularity.Num Common.Regularity.Slots Common.Regularity.Windows
open scoped BigOperators
attribute [local irreducible] ideal slots total power

theorem large_seven : Large 7 1153 3 :=
  Few.large (d := 16) (n := 16) (B := 1152) rfl (by decide) (by decide) (by norm_num) (by norm_num [q, Nat.factorial])
    fun _ _ => by omega

/-- The bound on all frequencies that live in `s` slots. -/
def share (s : ℕ) : ℝ := if s = 3 ∨ s = 4 then 0.37 / 2 ^ 198 else if s ≤ 9 then 1 / 2 ^ 205 else 1 / 2 ^ 213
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
    (h : (256 * X) ^ s₀ ≤ s₀.factorial / 2 ^ 213) : X ^ s ≤ level s := by
  have f : (s₀.factorial : ℝ) ≤ s.factorial := by exact_mod_cast Nat.factorial_le hs
  rw [level, if_pos h64, share, if_neg (by omega), if_neg (by omega), mul_one_div, div_right_comm,
    le_div_iff₀ (by positivity), ← mul_pow, mul_comm]
  exact ((pow_le_pow_of_le_one (by positivity) X1 hs).trans h).trans (by gcongr)

theorem level_low (J : Finset (Fin 256)) (h1 : 1 ≤ #J) (h4 : #J ≤ 4) :
    (total envY J / q ^ #J) ^ 2 * (total envW J ^ 6 - 1) ≤ level #J := by
  obtain ⟨⟨g85, g64, -, -⟩, f85, f64, -, -⟩ := high_powers
  have G := shape_envY
  have F := shape_envW
  have one {a : ℝ} (ha : 0 ≤ a) : 1 ≤ 1 + a := le_add_of_nonneg_right ha
  obtain c | c | c | c : #J = 1 ∨ #J = 2 ∨ #J = 3 ∨ #J = 4 := by omega
  · have hy := total_le G c (by norm_num) (by norm_num) g85
    obtain ⟨i, rfl⟩ := card_eq_one.1 c
    refine (few_le G F hy (one (by positivity)) (oneSlot envW 0.0045 i F
      (envW_from (by norm_num) (by norm_num) (by norm_num)))).trans ?_
    rw [card_singleton]
    norm_num [q, level, share]
  · refine (few_le G F (total_le G c (by norm_num) (by norm_num) g85) (one (by positivity))
      (large_le F fewSlots.1 (c := 0.82) (δ := 0.0072) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (envW_from (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) f85 c)).trans ?_
    rw [c]
    norm_num [q, level, share]
  · refine (few_le G F (large_le G fewSlots.2.1 (c := 0.8) (δ := 0.0006) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (envY_from (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) g85 c)
      (one (by positivity)) (large_le F fewSlots.2.1 (c := 0.81) (δ := 0.003532) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (envW_from (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
        (by norm_num) f85 c)).trans ?_
    rw [c]
    norm_num [q, level, share, Nat.factorial]
  · refine (few_le G F (large_le G fewSlots.2.2 (c := 0.74) (δ := 0.0045) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (envY_from (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) g64 c)
      (one (by positivity)) (large_le F fewSlots.2.2 (c := 0.75) (δ := 0.011445) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (envW_from (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
        (by norm_num) f64 c)).trans ?_
    rw [c]
    norm_num [q, level, share, Nat.factorial]

theorem level_mid (J : Finset (Fin 256)) (h5 : 5 ≤ #J) (h9 : #J ≤ 9) :
    (total envY J / q ^ #J) ^ 2 * (total envW J ^ 6 - 1) ≤ level #J := by
  obtain ⟨⟨-, -, g32, g19⟩, -, -, f32, f19⟩ := high_powers
  have G := shape_envY
  have F := shape_envW
  have one {a : ℝ} (ha : 0 ≤ a) : 1 ≤ 1 + a := le_add_of_nonneg_right ha
  obtain c | c | c | c | c : #J = 5 ∨ #J = 6 ∨ #J = 7 ∨ #J = 8 ∨ #J = 9 := by omega
  · refine (few_le G F (total_le G c (by norm_num) (by norm_num) g32) (one (by positivity))
      (large_le F large_five (c := 0.57) (δ := 0.0045) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (envW_from (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) f32 c)).trans ?_
    rw [c]
    norm_num [q, level, share, Nat.factorial]
  · refine (few_le G F (total_le G c (by norm_num) (by norm_num) g32) (one (by positivity))
      (large_le F large_six (c := 0.56) (δ := 0.0065) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (envW_from (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) f32 c)).trans ?_
    rw [c]
    norm_num [q, level, share, Nat.factorial]
  · refine (few_le G F (total_le G c (by norm_num) (by norm_num) g32) (one (by positivity))
      (large_le F large_seven (c := 0.55) (δ := 0.0117) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (envW_from (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) f32 c)).trans ?_
    rw [c]
    norm_num [q, level, share, Nat.factorial]
  · refine (plain_le G F (by norm_num) (by omega) g32 f32).trans ?_
    rw [c]
    norm_num [q, level, share, Nat.factorial]
  · refine (plain_le G F (by norm_num) (by omega) g19 f19).trans ?_
    rw [c]
    norm_num [q, level, share, Nat.factorial]

theorem level_le (J : Finset (Fin 256)) (h1 : 1 ≤ #J) (h128 : #J ≤ 128) :
    (total envY J / q ^ #J) ^ 2 * (total envW J ^ 6 - 1) ≤ level #J := by
  obtain ⟨⟨-, -, -, g19⟩, -, -, -, f19⟩ := high_powers
  obtain ⟨g4, g2⟩ := sumsY
  obtain ⟨f4, f3, f2⟩ := low_powers
  have G := shape_envY
  have F := shape_envW
  by_cases c4 : #J ≤ 4
  · exact level_low J h1 c4
  by_cases c9 : #J ≤ 9
  · exact level_mid J (by omega) c9
  by_cases c13 : #J ≤ 13
  · exact (plain_le G F (by norm_num) (by omega) g19 f19).trans (pow_le_level (s₀ := 10) (by omega) (by omega) (by omega)
      (by positivity) (by norm_num [q]) (by norm_num [q, Nat.factorial]))
  by_cases c64 : #J ≤ 64
  · exact (plain_le G F (by norm_num) (by omega) g4 f4).trans (pow_le_level (s₀ := 14) (by omega) (by omega) c64
      (by positivity) (by norm_num [q]) (by norm_num [q, Nat.factorial]))
  rw [level, if_neg c64, share, if_neg (by omega), if_neg c9]
  by_cases c85 : #J ≤ 85
  · exact (plain_le G F (by norm_num) (by omega) ((power_anti G (show 2 ≤ 3 by norm_num)).trans g2) f3).trans
      ((pow_le_pow_of_le_one (by positivity) (by norm_num [q]) (show 65 ≤ #J by omega)).trans (by norm_num [q]))
  · exact (plain_le G F (by norm_num) (by omega) g2 f2).trans
      ((pow_le_pow_of_le_one (by positivity) (by norm_num [q]) (show 86 ≤ #J by omega)).trans (by norm_num [q]))

theorem sum_share : ∑ s ∈ Icc 1 128, share s ≤ 0.9 / 2 ^ 198 := by
  have rest : ∑ s ∈ Ioc 9 128, share s ≤ #(Ioc 9 128) • (1 / 2 ^ 213 : ℝ) := sum_le_card_nsmul _ _ _ fun s hs => by
    have := (mem_Ioc.1 hs).1
    rw [share, if_neg (by omega), if_neg (by omega)]
  rw [show Icc 1 128 = Ioc 0 128 from by ext s; simp only [mem_Icc, mem_Ioc]; omega,
    ← sum_Ioc_consecutive _ (Nat.zero_le 9) (show 9 ≤ 128 by norm_num)]
  refine (add_le_add le_rfl rest).trans ?_
  simp only [sum_Ioc_succ_top (Nat.zero_le _), Ioc_self, sum_empty, share, Nat.card_Ioc]
  norm_num

theorem fewMean : FewMean :=
  ((pairMean 1 128 envY envW level shape_envY shape_envW level_le).trans
    (sum_le_sum fun s _ => choose_level s)).trans sum_share

theorem few_nonneg (A : Mat) : 0 ≤ few A := pair_nonneg shape_envY shape_envW A

theorem manyMean : ManyMean := by
  have G := shape_sq shape_envY
  have F := shape_sqW
  refine ⟨pair_nonneg G F, (pairMean 129 256 _ _ (fun _ => (7.993 ^ 2 * 18.031 ^ 6 / q ^ 2) ^ 129) G F
    fun J h1 h2 => ?_).trans ?_⟩
  · exact (plain_le G F one_pos (by omega) square_powers.1 square_powers.2).trans
      (pow_le_pow_of_le_one (by positivity) (by norm_num [q]) h1)
  · have c : ∑ s ∈ Icc 129 256, (Nat.choose 256 s : ℝ) ≤ 2 ^ 256 := by
      have : ∑ s ∈ Icc 129 256, Nat.choose 256 s ≤ 2 ^ 256 := by
        rw [← Nat.sum_range_choose]
        exact sum_le_sum_of_subset fun s hs => mem_range.2 (by have := (mem_Icc.1 hs).2; omega)
      exact_mod_cast this
    rw [← sum_mul]
    exact (mul_le_mul_of_nonneg_right c (by positivity)).trans (by norm_num [q])

end ExactSeeds.Proof.Kept
