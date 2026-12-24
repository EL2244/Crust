import LowerBounds.Rounds.Proof.Fresh
import LowerBounds.Rounds.Proof.Verifier
import LowerBounds.Rounds.Proof.BalanceCount
/-! Small tools for the bound on one oracle: the birthday bound as a function of the chance to end on a list, and facts on
chances that do not depend on how a finite type is enumerated. -/
noncomputable section
namespace LowerBounds.Rounds
open Classical Function Finset LowerBounds.Oracle Fips204

/-- The lower bound of `FreshBirthday` at ML-DSA-65's balance, as a function of the chance `e` that a session ends on its
list, for `Q` calls of the set-up and a session. -/
def birthdayBound (K L P B N Q : ℝ) (m n : ℕ) (e : ℝ) : ℝ :=
  (1 - 1 / 1000) / B / ((1 + 1 / 1000) / B) * (1 - (1 - m * K * ((1 + 1 / 1000) / B) / P) ^ n) *
      (e - (m + n + 1) * Q / N - (m - 1) * K * L * ((1 + 1 / 1000) / B) / 2) / K -
    (m + n) * (m + n + Q + m * L) / N

/-- The bound is at most one, once the rate of a match is at most one. -/
theorem birthdayBound_le_one {K L P B N Q e : ℝ} {m n : ℕ} (hK : 1 ≤ K) (hL : 0 ≤ L) (hP : 0 < P) (hB : 0 < B)
    (hN : 0 < N) (hQ : 0 ≤ Q) (hm : 1 ≤ m) (he : e ≤ 1) (hr : m * K * ((1 + 1 / 1000) / B) ≤ P) :
    birthdayBound K L P B N Q m n e ≤ 1 := by
  unfold birthdayBound
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hα0 : (0 : ℝ) ≤ 1 - m * K * ((1 + 1 / 1000) / B) / P := by rw [sub_nonneg, div_le_one hP]; exact hr
  have hα1 : (1 : ℝ) - m * K * ((1 + 1 / 1000) / B) / P ≤ 1 := sub_le_self _ (by positivity)
  have hpow0 := pow_nonneg hα0 n
  have hpow1 := pow_le_one₀ hα0 hα1 (n := n)
  have r : (1 - 1 / 1000) / B / ((1 + 1 / 1000) / B) = 999 / 1001 := by field_simp; norm_num
  rw [r]
  have c0 : (0 : ℝ) ≤ 999 / 1001 * (1 - (1 - m * K * ((1 + 1 / 1000) / B) / P) ^ n) :=
    mul_nonneg (by norm_num) (by linarith)
  have c1 : (999 : ℝ) / 1001 * (1 - (1 - m * K * ((1 + 1 / 1000) / B) / P) ^ n) ≤ 1 := by nlinarith
  have t0 : (0 : ℝ) ≤ (m + n) * (m + n + Q + m * L) / N := by positivity
  have s0 : (0 : ℝ) ≤ (m - 1) * K * L * ((1 + 1 / 1000) / B) / 2 := by
    have : (0 : ℝ) ≤ m - 1 := by linarith
    positivity
  have s1 : (0 : ℝ) ≤ (m + n + 1) * Q / N := by positivity
  set d := (e - (m + n + 1) * Q / N - (m - 1) * K * L * ((1 + 1 / 1000) / B) / 2) / K with hd
  have d1 : d ≤ 1 := by rw [hd, div_le_one (by linarith)]; linarith
  rw [mul_div_assoc]
  rcases le_total 0 d with h | h
  · nlinarith
  · nlinarith

/-- The birthday bound is affine in the chance to end on a list. -/
theorem birthdayBound_affine (K L P B N Q : ℝ) (m n : ℕ) (e : ℝ) :
    birthdayBound K L P B N Q m n e = birthdayBound K L P B N Q m n 0 +
      (1 - 1 / 1000) / B / ((1 + 1 / 1000) / B) * (1 - (1 - m * K * ((1 + 1 / 1000) / B) / P) ^ n) / K * e := by
  unfold birthdayBound; ring

theorem pr_le_one {α : Type} [Fintype α] (E : α → Prop) : pr E ≤ 1 := by
  unfold pr
  rcases Nat.eq_zero_or_pos (Fintype.card α) with h | h
  · simp [h]
  · rw [div_le_one (by exact_mod_cast h)]; exact_mod_cast card_filter_le _ _

/-- A product of an indicator and a value at most one is at least the value less the indicator of the complement. -/
theorem ind_mul_ge {p : Prop} {x : ℝ} (hx : x ≤ 1) : x - ind (¬p) ≤ ind p * x := by
  by_cases h : p
  · rw [ind_pos h, ind_neg (not_not.2 h)]; simp
  · rw [ind_neg h, ind_pos h]; linarith

theorem card_str64 : Fintype.card (Str 64) = 256 ^ 64 := by simp [Str, card_vector]

theorem Whole.ends_le_one {Ω S V M W Y C Z Cl : Type} [Fintype Ω] [Fintype M] [Fintype W] [Fintype Y] {Q K L : ℕ}
    {A : Whole Ω S V M W Y C Z Q} (Λ : A.Lister K L) (T : Convert V W C Z Cl) : Whole.ends Λ T ≤ 1 := pr_le_one _

/-- A chance does not depend on the way in which the finite type is enumerated. -/
theorem pr_inst {α : Type} (i j : Fintype α) (E : α → Prop) : @pr α i E = @pr α j E := by
  rw [Subsingleton.elim i j]

theorem Whole.success_eq {Ω S V M W Y C Z Cl : Type} [Fintype Ω] [Fintype M] [Fintype W] [Fintype Y] [Fintype Cl]
    {Q K L : ℕ} {A : Whole Ω S V M W Y C Z Q} (Λ : A.Lister K L) (T : Convert V W C Z Cl) (m m' : ℕ)
    (i : Fintype ((Fin m ⊕ Fin m' → M) × (Fin m' → Cl) × Ω × (M → W → Y))) :
    Whole.success Λ T m m' = @pr _ i fun x => A.Wins (Whole.birthday Λ T x.1 x.2.1) x.2.2.1 x.2.2.2 :=
  pr_inst _ _ _

theorem sib_congr {X X' : Xof} (b : Bound) (rho : Bytes) (h : ∀ n, X.h rho n = X'.h rho n) :
    sampleInBall ml65 X b rho = sampleInBall ml65 X' b rho := by
  unfold sampleInBall; simp only [h]

end LowerBounds.Rounds
