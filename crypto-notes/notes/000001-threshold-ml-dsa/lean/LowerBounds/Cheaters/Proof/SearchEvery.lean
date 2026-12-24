import LowerBounds.Cheaters.Proof.Search
/-! # Proof that every rule needs half the sessions of uniform draws -/
noncomputable section
namespace LowerBounds.Cheaters
open Classical Common Finset
open scoped ENNReal

/-- The sets of `j` spoilers that miss a given signer set. -/
theorem clean_count (N T j : ℕ) (S : SignerSet N T) :
    ∑ J : SignerSet N j, (if Disjoint S.1 J.1 then (1 : ℝ≥0∞) else 0) = (N - T).choose j := by
  rw [Finset.sum_boole, filter_congr fun J _ => disjoint_comm, card_clean, S.2]

theorem survives_le_one {N T : ℕ} (rule : Rule N T) (J : Finset (Fin N)) (n : ℕ) (h : List (Finset (Fin N))) :
    survives rule J n h true ≤ 1 := PMF.coe_le_one _ _

/-- The main count: after `n` sessions at most `n C(N - T, j)` of the spoiler sets have been ruled out, in the mean. -/
theorem count_survives (N T j : ℕ) (rule : Rule N T) (n : ℕ) (h : List (Finset (Fin N))) :
    (Fintype.card (SignerSet N j) : ℝ≥0∞) ≤ n * (N - T).choose j + ∑ J : SignerSet N j, survives rule J.1 n h true := by
  induction n generalizing h with
  | zero => simp [survives]
  | succ n ih =>
    simp only [survives, PMF.bind_apply, tsum_fintype]
    rw [Finset.sum_comm]
    set M := (Fintype.card (SignerSet N j) : ℝ≥0∞)
    set a := (((N - T).choose j : ℕ) : ℝ≥0∞) with ha
    set f : SignerSet N T → SignerSet N j → ℝ≥0∞ := fun S J =>
      (if Disjoint S.1 J.1 then PMF.pure false else survives rule J.1 n (S.1 :: h)) true with hf
    have hS : ∀ S : SignerSet N T, M ≤ (n + 1 : ℝ≥0∞) * a + ∑ J, f S J := by
      intro S
      have hsplit : ∑ J : SignerSet N j, survives rule J.1 n (S.1 :: h) true ≤
          ∑ J, f S J + ∑ J : SignerSet N j, (if Disjoint S.1 J.1 then (1 : ℝ≥0∞) else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun J _ => ?_
        by_cases hd : Disjoint S.1 J.1
        · simp only [hf, hd, if_true]; simpa using survives_le_one rule J.1 n (S.1 :: h)
        · simp [hf, hd]
      calc M ≤ n * a + ∑ J : SignerSet N j, survives rule J.1 n (S.1 :: h) true := ih _
        _ ≤ n * a + (∑ J, f S J + a) := by gcongr; exact hsplit.trans (by rw [clean_count])
        _ = (n + 1 : ℝ≥0∞) * a + ∑ J, f S J := by ring
    have hsum : ∑ S : SignerSet N T, rule h S = 1 := by
      have := PMF.tsum_coe (rule h); rwa [tsum_fintype] at this
    calc M = ∑ S, rule h S * M := by rw [← Finset.sum_mul, hsum, one_mul]
      _ ≤ ∑ S, rule h S * ((n + 1 : ℝ≥0∞) * a + ∑ J, f S J) := by gcongr with S; exact hS S
      _ = ((n + 1 : ℕ) : ℝ≥0∞) * a + ∑ S, ∑ J, rule h S * f S J := by
          simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsum, one_mul, Finset.mul_sum]; push_cast; rfl

/-- The sum of `m - n a` over the terms that are not negative. -/
theorem steps_sum (a r : ℕ) (hr : r ≤ a) (q : ℕ) :
    (q * a + r) * (q * a + r + a) ≤ 2 * a * ∑ n ∈ range (q + 1), (q * a + r - n * a) := by
  have h : ∀ q, 2 * ∑ n ∈ range (q + 1), (q * a + r - n * a) = (q + 1) * (q * a + 2 * r) := fun q => by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Finset.sum_range_succ', mul_add, sum_congr rfl (g := fun n => q * a + r - n * a) fun n _ => by
        rw [show (q + 1) * a + r = q * a + r + a by ring, show (n + 1) * a = n * a + a by ring, Nat.add_sub_add_right], ih]
      simp only [zero_mul, Nat.sub_zero]; ring
  rw [mul_right_comm, h]
  nlinarith [Nat.mul_le_mul_left r hr]

theorem everyRule_holds : EveryRule := by
  intro N T j hT rule
  have hne := signerSet_nonempty (le_of_add_le_right hT)
  set a := (N - T).choose j with ha
  have ha0 : 0 < a := Nat.choose_pos (by omega)
  have ha' : (a : ℝ≥0∞) ≠ 0 := by exact_mod_cast ha0.ne'
  have hm0 : (N.choose j : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.choose_pos (le_of_add_le_right hT)).ne'
  rw [mean_unif]
  unfold meanSessions
  have hswap : ∑ J : SignerSet N j, ∑' n, survives rule J.1 n [] true =
      ∑' n, ∑ J : SignerSet N j, survives rule J.1 n [] true := by
    have := ENNReal.tsum_comm (f := fun (J : SignerSet N j) n => survives rule J.1 n [] true)
    simpa only [tsum_fintype] using this
  have hc := fun n => count_survives N T j rule n []
  rw [hswap]
  rw [card_signerSet] at hc ⊢
  set m := N.choose j
  set X := ∑' n, ∑ J : SignerSet N j, survives rule J.1 n [] true
  have h1 : ((∑ n ∈ range (m / a + 1), (m - n * a) : ℕ) : ℝ≥0∞) ≤ X := by
    rw [Nat.cast_sum]
    refine (sum_le_sum fun n _ => ?_).trans (ENNReal.sum_le_tsum _)
    rw [ENNReal.natCast_sub, Nat.cast_mul]
    exact tsub_le_iff_left.2 (hc n)
  have h2 := steps_sum a (m % a) (Nat.mod_lt m ha0).le (m / a)
  rw [Nat.div_add_mod' m a] at h2
  have h3 : (m : ℝ≥0∞) * (m + a) ≤ 2 * a * X := le_trans (by exact_mod_cast h2) (mul_le_mul_right h1 _)
  rw [ENNReal.le_div_iff_mul_le (.inl hm0) (.inl (by simp)), ← ENNReal.mul_le_mul_iff_right (a := 2 * a)
    (mul_ne_zero two_ne_zero ha') (ENNReal.mul_ne_top (by simp) (by simp))]
  refine le_trans (le_of_eq ?_) h3
  have e1 : (a : ℝ≥0∞) * (m / a) = m := ENNReal.mul_div_cancel ha' (by simp)
  have e2 : ∀ x : ℝ≥0∞, 2 * (x / 2) = x := fun x => ENNReal.mul_div_cancel two_ne_zero (by simp)
  calc 2 * (a : ℝ≥0∞) * ((m / a + 1) / 2 * m) = m * (a * (2 * ((m / a + 1) / 2))) := by ring
    _ = m * (m + a) := by rw [e2, mul_add, e1, mul_one]

end LowerBounds.Cheaters
