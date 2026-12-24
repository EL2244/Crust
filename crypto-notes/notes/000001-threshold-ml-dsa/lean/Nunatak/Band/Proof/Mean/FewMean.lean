import Nunatak.Band.Proof.Mean.FewEnv
import Nunatak.Band.Proof.Mean.RunsGrid
import Common.Regularity.Proof.WindowsPart
import Common.Regularity.Proof.Few
/-! # Means of parts of the Fourier sum for few slots

A part over a range of slot counts splits at any count. For one slot count, a bound of the form `1 + X` on each of the two
sums over the ideal gives the mean by one check on rational numbers. For a range of slot counts, a power sum at one whole
exponent bounds the sum over the ideal by blocks, and one check on whole numbers for each count gives the mean. The
checks compare with the exact binomial coefficient `C(256, s) = 256!/(s! (256 - s)!)`. -/
noncomputable section
namespace Nunatak.Band.Mean
open Classical Finset Common Common.Regularity Common.Regularity.Windows
open scoped BigOperators
attribute [local irreducible] total ideal slots

/-- A part splits at any slot count. -/
theorem part_split {a b c : ℕ} (hab : a ≤ b + 1) (hbc : b ≤ c) (psiY psiW : Fq → ℝ) (A : Mat) :
    part a c psiY psiW A = part a b psiY psiW A + part (b + 1) c psiY psiW A := by
  have e1 : (freqs a c).filter (fun v => #(slots v) ≤ b) = freqs a b := by
    ext v; simp only [mem_filter, mem_freqs]
    exact ⟨fun ⟨⟨h0, h1, _⟩, h3⟩ => ⟨h0, h1, h3⟩, fun ⟨h0, h1, h3⟩ => ⟨⟨h0, h1, by omega⟩, h3⟩⟩
  have e2 : (freqs a c).filter (fun v => ¬ #(slots v) ≤ b) = freqs (b + 1) c := by
    ext v; simp only [mem_filter, mem_freqs]
    exact ⟨fun ⟨⟨h0, _, h2⟩, h3⟩ => ⟨h0, by omega, h2⟩, fun ⟨h0, h1, h2⟩ => ⟨⟨h0, by omega, h2⟩, by omega⟩⟩
  simp only [part]
  rw [← sum_filter_add_sum_filter_not (freqs a c) (fun v => #(slots v) ≤ b), e1, e2]

theorem mean_split {psiY psiW : Fq → ℝ} {a b c : ℕ} (hab : a ≤ b + 1) (hbc : b ≤ c) {X Y : ℝ}
    (h1 : 𝔼 A, part a b psiY psiW A ≤ X) (h2 : 𝔼 A, part (b + 1) c psiY psiW A ≤ Y) :
    𝔼 A, part a c psiY psiW A ≤ X + Y := by
  simp only [part_split hab hbc, expect_add_distrib]
  exact add_le_add h1 h2

theorem choose_mul_factorial (s : ℕ) : (Nat.descFactorial 256 s : ℝ) = Nat.choose 256 s * Nat.factorial s := by
  rw [Nat.descFactorial_eq_factorial_mul_choose]; push_cast; ring

/-- The last step of both checks: a bound whose product with the binomial coefficient and `2^E` is at most `q^(5 s)`. -/
theorem le_of_check {s E : ℕ} (s1 : s ≤ 256) {X : ℝ} (h : Nat.descFactorial 256 s * X * 2 ^ E ≤ 8380417 ^ (5 * s) * Nat.factorial s) :
    X / 8380417 ^ (5 * s) ≤ 1 / (Nat.choose 256 s * 2 ^ E) := by
  rw [choose_mul_factorial] at h
  have f0 : (0 : ℝ) < Nat.factorial s := by exact_mod_cast Nat.factorial_pos s
  have k : (Nat.choose 256 s * X * 2 ^ E) * Nat.factorial s ≤ 8380417 ^ (5 * s) * Nat.factorial s :=
    le_of_eq_of_le (by ring) h
  have k2 := le_of_mul_le_mul_right k f0
  have cp : (0 : ℝ) < Nat.choose 256 s := by exact_mod_cast Nat.choose_pos s1
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  linarith

/-- The mean of the part of one slot count, from bounds `1 + X` on the two sums over the ideal. -/
theorem mean_one (P : PartMean) {psiY psiW : Fq → ℝ} (hY : Shape psiY) (hW : Shape psiW) {s : ℕ} (s0 : 0 < s)
    (s1 : s ≤ 256) {XY XW : ℚ} (X0 : 0 ≤ XW) (tY : ∀ J : Finset (Fin 256), #J = s → total psiY J ≤ 1 + XY)
    (tW : ∀ J : Finset (Fin 256), #J = s → total psiW J ≤ 1 + XW) (E : ℕ)
    (check : (Nat.descFactorial 256 s : ℚ) * ((1 + XY) ^ 5 * ((1 + XW) ^ 6 - 1)) * 2 ^ E ≤
      8380417 ^ (5 * s) * Nat.factorial s) :
    𝔼 A, part s s psiY psiW A ≤ 1 / 2 ^ E := by
  have c0 : 0 < Nat.choose 256 s := Nat.choose_pos s1
  have cp : (0 : ℝ) < Nat.choose 256 s := by exact_mod_cast c0
  refine (P s s psiY psiW (fun _ => 1 / (Nat.choose 256 s * 2 ^ E)) hY hW s0 fun J ha hb => ?_).trans ?_
  · have hJ : #J = s := le_antisymm hb ha
    have x0 : (0 : ℝ) ≤ XW := by exact_mod_cast X0
    refine (few_le hY hW (tY J hJ) (le_add_of_nonneg_right x0) (tW J hJ)).trans ?_
    have ch : (Nat.descFactorial 256 s : ℝ) * ((1 + (XY : ℝ)) ^ 5 * ((1 + (XW : ℝ)) ^ 6 - 1)) * 2 ^ E ≤
        8380417 ^ (5 * s) * Nat.factorial s := by exact_mod_cast check
    have eq : ((q : ℕ) : ℝ) = 8380417 := by norm_num [q]
    rw [hJ, eq, div_pow, ← pow_mul, mul_comm s 5, div_mul_eq_mul_div]
    exact le_of_check s1 ch
  · rw [Finset.Icc_self, sum_singleton, mul_one_div, ← div_div, div_self cp.ne']

/-- The check for each slot count s from lo to hi with one whole exponent, on whole numbers. -/
def FitsBlocks (lo hi D E TY TW : ℕ) : Bool :=
  (List.range' lo (hi + 1 - lo)).all fun s => decide (TY ^ (5 * s) * TW ^ (6 * s) * Nat.descFactorial 256 s * 2 ^ E ≤
    8380417 ^ (5 * s) * D ^ (11 * s) * Nat.factorial s)

/-- The mean of a part over slot counts lo to hi, with blocks of one whole exponent m and `m hi ≤ 256`. -/
theorem mean_blocks (P : PartMean) {psiY psiW : Fq → ℝ} (hY : Shape psiY) (hW : Shape psiW) {m lo hi D E TY TW : ℕ}
    (m0 : 0 < m) (lo0 : 0 < lo) (hm : m * hi ≤ 256) (D0 : 0 < D) (bY : power psiY m ≤ TY / D)
    (bW : power psiW m ≤ TW / D) (fits : FitsBlocks lo hi D E TY TW = true) :
    𝔼 A, part lo hi psiY psiW A ≤ (hi + 1 - lo : ℕ) / 2 ^ E := by
  refine (P lo hi psiY psiW (fun s => 1 / (Nat.choose 256 s * 2 ^ E)) hY hW lo0 fun J ha hb => ?_).trans ?_
  · have s256 : #J ≤ 256 := (card_le_univ J).trans_eq (Fintype.card_fin 256)
    have hms : m * #J ≤ 256 := (Nat.mul_le_mul_left m hb).trans hm
    refine (both_le hY hW (total_le hY rfl m0 hms bY) (total_le hW rfl m0 hms bW)).trans ?_
    have f := of_decide_eq_true ((List.all_eq_true.1 fits) #J (List.mem_range'_1.2 ⟨ha, by omega⟩))
    have f' : (TY : ℝ) ^ (5 * #J) * TW ^ (6 * #J) * Nat.descFactorial 256 #J * 2 ^ E ≤
        8380417 ^ (5 * #J) * D ^ (11 * #J) * Nat.factorial #J := by exact_mod_cast f
    have eq : ((q : ℕ) : ℝ) = 8380417 := by norm_num [q]
    have Dp : (0 : ℝ) < D := by exact_mod_cast D0
    rw [eq, show ((TY / D : ℝ) ^ #J / 8380417 ^ #J) ^ 5 * ((TW / D : ℝ) ^ #J) ^ 6 =
      (TY ^ (5 * #J) * TW ^ (6 * #J) / D ^ (11 * #J)) / 8380417 ^ (5 * #J) by
        rw [div_pow, ← pow_mul, ← pow_mul, ← pow_mul, div_pow, div_pow, show 11 * #J = #J * 5 + #J * 6 by ring, pow_add,
          mul_comm 5 #J, mul_comm 6 #J]
        ring]
    refine le_of_check s256 ?_
    rw [show (Nat.descFactorial 256 #J : ℝ) * (TY ^ (5 * #J) * TW ^ (6 * #J) / D ^ (11 * #J)) * 2 ^ E =
      (TY ^ (5 * #J) * TW ^ (6 * #J) * Nat.descFactorial 256 #J * 2 ^ E) / D ^ (11 * #J) by ring,
      div_le_iff₀ (by positivity)]
    linarith
  · refine (sum_le_card_nsmul _ _ (1 / 2 ^ E) fun s hs => ?_).trans_eq (by rw [Nat.card_Icc, nsmul_eq_mul]; ring)
    have s1 : s ≤ 256 := (mem_Icc.1 hs).2.trans (by nlinarith)
    have cp : (0 : ℝ) < Nat.choose 256 s := by exact_mod_cast Nat.choose_pos s1
    rw [mul_one_div, ← div_div, div_self cp.ne']

/-- The sum over the ideal of s slots, from a lower bound on the number of large coefficients. -/
theorem total_large_le {psi : Fq → ℝ} (hs : Shape psi) {s r b m : ℕ} (large : Large s r b) (r0 : 0 < r) (m0 : 0 < m)
    (hms : m * s ≤ 256) {c δ β P : ℚ} (c0 : 0 ≤ c) (c1 : c ≤ 1) (δ0 : 0 ≤ δ) (δ1 : δ ≤ 1)
    (hβ : ∀ x : Fq, r ≤ x.valMinAbs.natAbs → psi x ≤ β) (hβc : β ≤ δ * c) (hP : power psi m ≤ P)
    (J : Finset (Fin 256)) (hJ : #J = s) : total psi J ≤ 1 + ((δ ^ b * (P + 8380417 * c ^ m) ^ s : ℚ) : ℝ) := by
  have hβc' : (β : ℝ) ≤ δ * c := by exact_mod_cast hβc
  have h := Fine.total_le_large hs large r0 (c := c) (δ := δ) (by exact_mod_cast c0) (by exact_mod_cast c1)
    (by exact_mod_cast δ0) (by exact_mod_cast δ1) (fun x hx => (hβ x hx).trans hβc') m0 hms hJ
  refine h.trans ?_
  have eq : ((q : ℕ) : ℝ) = 8380417 := by norm_num [q]
  rw [eq]
  push_cast
  have := Num.power_nonneg hs m
  have d0 : (0 : ℝ) ≤ δ := by exact_mod_cast δ0
  have c0' : (0 : ℝ) ≤ c := by exact_mod_cast c0
  have h1 : power psi m + 8380417 * (c : ℝ) ^ m ≤ P + 8380417 * c ^ m := by linarith
  have h2 := pow_le_pow_left₀ (add_nonneg this (mul_nonneg (by norm_num) (pow_nonneg c0' m))) h1 s
  linarith [mul_le_mul_of_nonneg_left h2 (pow_nonneg d0 b)]

/-- The sum over the ideal of one slot. -/
theorem total_one_le {psi : Fq → ℝ} (hs : Shape psi) {δ : ℚ} (hδ : ∀ x : Fq, 2047 ≤ x.valMinAbs.natAbs → psi x ≤ δ)
    (J : Finset (Fin 256)) (hJ : #J = 1) : total psi J ≤ 1 + ((8380417 * δ ^ 128 : ℚ) : ℝ) := by
  obtain ⟨i, rfl⟩ := card_eq_one.1 hJ
  have h := oneSlot psi δ i hs hδ
  have eq : ((q : ℕ) : ℝ) = 8380417 := by norm_num [q]
  rw [eq] at h
  push_cast
  exact h

/-- Each nonzero element of the ideal of 7 slots has at least 3 coefficients of size 1153 or more. -/
theorem largeSeven : Large 7 1153 3 :=
  Few.large (d := 16) (n := 16) (B := 1152) rfl (by decide) (by decide) (by norm_num) (by norm_num [q, Nat.factorial])
    fun _ _ => by omega

end Nunatak.Band.Mean
