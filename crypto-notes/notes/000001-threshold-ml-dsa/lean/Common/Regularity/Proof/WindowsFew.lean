import Common.Regularity.Proof.WindowsLow
import Common.Regularity.Proof.Few
/-! # The frequencies that live in at most 85 slots

Each number of slots adds at most 2^-213 to the mean of the sum of moduli. -/
noncomputable section
set_option exponentiation.threshold 6000
namespace Common.Regularity.Windows
open Classical Finset _root_.Common.Regularity.Num _root_.Common.Regularity.Slots
open scoped BigOperators
attribute [local irreducible] ideal slots total power

theorem few_le {psiY psiW : Fq → ℝ} (hY : Shape psiY) (hW : Shape psiW) {J : Finset (Fin 256)} {s : ℕ} {y T : ℝ}
    (hy : total psiY J ≤ y) (T1 : 1 ≤ T) (hT : total psiW J ≤ T) :
    (total psiY J / q ^ s) ^ 5 * (total psiW J ^ 6 - 1) ≤ (y / q ^ s) ^ 5 * (T ^ 6 - 1) := by
  have y0 := total_nonneg hY J
  have f0 := total_nonneg hW J
  have p : 0 ≤ T ^ 6 - 1 := sub_nonneg.2 (one_le_pow₀ T1)
  generalize total psiY J = a at *
  generalize total psiW J = b at *
  calc (a / q ^ s) ^ 5 * (b ^ 6 - 1) ≤ (a / q ^ s) ^ 5 * (T ^ 6 - 1) := by gcongr
    _ ≤ _ := by gcongr

theorem both_le {psiY psiW : Fq → ℝ} (hY : Shape psiY) (hW : Shape psiW) {J : Finset (Fin 256)} {s : ℕ} {y w : ℝ}
    (hy : total psiY J ≤ y) (hw : total psiW J ≤ w) :
    (total psiY J / q ^ s) ^ 5 * (total psiW J ^ 6 - 1) ≤ (y / q ^ s) ^ 5 * w ^ 6 := by
  have y0 := total_nonneg hY J
  have f0 := total_nonneg hW J
  generalize total psiY J = a at *
  generalize total psiW J = b at *
  have := y0.trans hy
  calc (a / q ^ s) ^ 5 * (b ^ 6 - 1) ≤ (a / q ^ s) ^ 5 * b ^ 6 := by gcongr; linarith
    _ ≤ _ := by gcongr

theorem total_le {psi : Fq → ℝ} (hs : Shape psi) {J : Finset (Fin 256)} {s m : ℕ} (hJ : #J = s) (hm : 0 < m)
    (hms : m * s ≤ 256) {y : ℝ} (hy : power psi m ≤ y) : total psi J ≤ y ^ s :=
  (blocks psi J m hs hm (hJ ▸ hms)).trans (hJ ▸ pow_le_pow_left₀ (power_nonneg hs m) hy _)

theorem many_le {psiY psiW : Fq → ℝ} (hY : Shape psiY) (hW : Shape psiW) {J : Finset (Fin 256)} {m : ℕ} (hm : 0 < m)
    (hms : m * #J ≤ 256) {y w : ℝ} (hy : power psiY m ≤ y) (hw : power psiW m ≤ w) :
    (total psiY J / q ^ #J) ^ 5 * (total psiW J ^ 6 - 1) ≤ (y ^ 5 * w ^ 6 / q ^ 5) ^ #J := by
  refine (both_le hY hW (total_le hY rfl hm hms hy) (total_le hW rfl hm hms hw)).trans_eq ?_
  generalize (q : ℝ) = Q
  simp only [div_pow, mul_pow, ← pow_mul, mul_comm #J]
  ring

theorem large_le {psi : Fq → ℝ} (hs : Shape psi) {s r b : ℕ} (large : Large s r b) (r0 : 0 < r) {c δ w : ℝ}
    (c0 : 0 ≤ c) (c1 : c ≤ 1) (δ0 : 0 ≤ δ) (δ1 : δ ≤ 1) (hδ : ∀ x : Fq, r ≤ x.valMinAbs.natAbs → psi x ≤ δ * c)
    (hms : 42 * s ≤ 256) (hw : power psi 42 ≤ w) {J : Finset (Fin 256)} (hJ : #J = s) :
    total psi J ≤ 1 + δ ^ b * (w + q * c ^ 42) ^ s := by
  have p0 := power_nonneg hs 42
  refine (Fine.total_le_large hs large r0 c0 c1 δ0 δ1 hδ (by norm_num) hms hJ).trans ?_
  generalize power psi 42 = p at *
  gcongr

theorem largeFive : Large 5 8457 4 :=
  Few.large (d := 16) (n := 16) (B := 8456) rfl (by decide) (by decide) (by norm_num) (by norm_num [q, Nat.factorial])
    fun _ _ => by omega
theorem largeSix : Large 6 3123 3 :=
  Few.large (d := 16) (n := 16) (B := 3122) rfl (by decide) (by decide) (by norm_num) (by norm_num [q, Nat.factorial])
    fun _ _ => by omega

/-- The bound on the vectors that live in one set of s slots. -/
def level (s : ℕ) : ℝ := if s ≤ 64 then s.factorial / 256 ^ s / 2 ^ 213 else 1 / 2 ^ 469

theorem pow_le_level {X : ℝ} {s s₀ : ℕ} (hs : s₀ ≤ s) (h64 : s ≤ 64) (X0 : 0 ≤ X) (X1 : 256 * X ≤ 1)
    (h : (256 * X) ^ s₀ ≤ s₀.factorial / 2 ^ 213) : X ^ s ≤ level s := by
  have f : (s₀.factorial : ℝ) ≤ s.factorial := by exact_mod_cast Nat.factorial_le hs
  rw [level, if_pos h64, div_right_comm, le_div_iff₀ (by positivity), ← mul_pow, mul_comm]
  exact ((pow_le_pow_of_le_one (by positivity) X1 hs).trans h).trans (by gcongr)

theorem choose_level (s : ℕ) : Nat.choose 256 s * level s ≤ (1 / 2 ^ 213 : ℝ) := by
  unfold level
  split_ifs
  · have c : (Nat.choose 256 s : ℝ) ≤ (256 : ℕ) ^ s / s.factorial := Nat.choose_le_pow_div s 256
    have f : (0 : ℝ) < s.factorial := by exact_mod_cast s.factorial_pos
    refine (mul_le_mul_of_nonneg_right c (by positivity)).trans_eq ?_
    push_cast
    field_simp
  · have c : (Nat.choose 256 s : ℝ) ≤ 2 ^ 256 := by exact_mod_cast Nat.choose_le_two_pow 256 s
    exact (mul_le_mul_of_nonneg_right c (by positivity)).trans (by norm_num)

theorem level_le (D : Dirichlet) (J : Finset (Fin 256)) (h1 : 1 ≤ #J) (h85 : #J ≤ 85) :
    (total gz J / q ^ #J) ^ 5 * (total fr J ^ 6 - 1) ≤ level #J := by
  obtain ⟨⟨g42, g32, g16⟩, f42, f32, f16⟩ := high_powers D
  obtain ⟨⟨g4, g3⟩, f4, f3⟩ := low_powers D
  have G := shape_gz D
  have F := shape_fr D
  have one {a : ℝ} (ha : 0 ≤ a) : 1 ≤ 1 + a := le_add_of_nonneg_right ha
  by_cases c6 : #J ≤ 6
  · have plain {s : ℕ} (e : #J = s) := total_le G e (by norm_num) (show 42 * s ≤ 256 by omega) g42
    obtain c | c | c | c | c | c : #J = 1 ∨ #J = 2 ∨ #J = 3 ∨ #J = 4 ∨ #J = 5 ∨ #J = 6 := by omega
    · have hy := plain c
      obtain ⟨i, rfl⟩ := card_eq_one.1 c
      refine (few_le G F hy (one (by positivity)) (oneSlot fr 0.192 i F
        (fr_from D (by norm_num) (by norm_num) (by norm_num)))).trans ?_
      rw [card_singleton]
      norm_num [q, level]
    · refine (few_le G F (large_le G fewSlots.1 (c := 0.74) (δ := 0.127) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (gz_from D (by norm_num) (by norm_num) (by norm_num)) (by norm_num) g42 c)
        (one (by positivity)) (large_le F fewSlots.1 (c := 0.76) (δ := 0.37) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (fr_from D (by norm_num) (by norm_num) (by norm_num)) (by norm_num) f42 c)).trans ?_
      rw [c]
      norm_num [q, level]
    · refine (few_le G F (plain c) (one (by positivity)) (large_le F fewSlots.2.1 (c := 0.74) (δ := 0.1214)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (fr_from D (by norm_num) (by norm_num) (by norm_num)) (by norm_num) f42 c)).trans ?_
      rw [c]
      norm_num [q, level, Nat.factorial]
    · refine (few_le G F (large_le G fewSlots.2.2 (c := 0.7) (δ := 0.1963) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (gz_from D (by norm_num) (by norm_num) (by norm_num)) (by norm_num) g42 c)
        (one (by positivity)) (large_le F fewSlots.2.2 (c := 0.72) (δ := 0.632) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (fr_from D (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
        f42 c)).trans ?_
      rw [c]
      norm_num [q, level, Nat.factorial]
    · refine (few_le G F (plain c) (one (by positivity)) (large_le F largeFive (c := 0.7) (δ := 0.101)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (fr_from D (by norm_num) (by norm_num) (by norm_num)) (by norm_num) f42 c)).trans ?_
      rw [c]
      norm_num [q, level, Nat.factorial]
    · refine (few_le G F (plain c) (one (by positivity)) (large_le F largeSix (c := 0.7) (δ := 0.195)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (fr_from D (by norm_num) (by norm_num) (by norm_num)) (by norm_num) f42 c)).trans ?_
      rw [c]
      norm_num [q, level, Nat.factorial]
  by_cases c8 : #J ≤ 8
  · exact (many_le G F (by norm_num) (by omega) g32 f32).trans (pow_le_level (s₀ := 7) (by omega) (by omega)
      (by positivity) (by norm_num [q]) (by norm_num [q, Nat.factorial]))
  by_cases c16 : #J ≤ 16
  · exact (many_le G F (by norm_num) (by omega) g16 f16).trans (pow_le_level (s₀ := 9) (by omega) (by omega)
      (by positivity) (by norm_num [q]) (by norm_num [q, Nat.factorial]))
  by_cases c64 : #J ≤ 64
  · exact (many_le G F (by norm_num) (by omega) g4 f4).trans (pow_le_level (s₀ := 17) (by omega) c64
      (by positivity) (by norm_num [q]) (by norm_num [q, Nat.factorial]))
  · rw [level, if_neg c64]
    exact (many_le G F (by norm_num) (by omega) g3 f3).trans ((pow_le_pow_of_le_one (by positivity) (by norm_num [q])
      (show 65 ≤ #J by omega)).trans (by norm_num [q]))

theorem mean_few (D : Dirichlet) (P : PartMean) : 𝔼 A, part 1 85 gz fr A ≤ 85 / 2 ^ 213 := by
  refine (P 1 85 gz fr level (shape_gz D) (shape_fr D) one_pos (level_le D)).trans ?_
  refine (sum_le_card_nsmul _ _ _ fun s _ => choose_level s).trans_eq ?_
  rw [Nat.card_Icc]
  norm_num

end Common.Regularity.Windows
