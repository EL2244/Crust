import DealtWrap.LowFirst.Proof.Join
import DealtWrap.LowFirst.Proof.Counts
import DealtWrap.Main
import DealtWrap.Protocol.Proof.SecondKey
/-! # The bound on the protocol -/
noncomputable section
namespace DealtWrap.LowFirst
open Common Finset Classical Function DealtWrap.Protocol
open Gyre.Online (le_one_ne_top wins_le_one)
open scoped ENNReal BigOperators
variable {S : Setting}

theorem reduces_of (st : ∀ (S : Setting) (x : Call S), Answers x) : Reduces := by
  intro S H expandA strong B n m v w
  set N := reads n m
  let bad (rho : Rho) (s : Pair) : ℝ≥0∞ := ind (S.loads ∧ Second (expandA rho) s)
  have main : (mean (unif Rho) fun rho => mean Stock.key fun s => mean (sharing S s) fun p =>
      realVal strong B ⟨H, (rho, expandA rho), s, p⟩) ≤ (mean (unif Rho) fun rho => mean Stock.key fun s => mean (unif _) fun p =>
      idealVal strong B ⟨H, (rho, expandA rho), s, p⟩) + N * δ S N + mean (unif Rho) fun rho => mean Stock.key (bad rho) := by
    rw [← mean_add_const, ← mean_add]
    refine mean_mono _ fun rho _ => ?_
    rw [← mean_add_const, ← mean_add]
    refine mean_mono _ fun s hs => ?_
    by_cases b : S.loads ∧ Second (expandA rho) s
    · refine (mean_le_one _ fun p => mean_le_one _ fun r => mul_le_one' (PMF.coe_le_one _ _) (ind_le_one _)).trans (le_add_left ?_)
      exact (ind_pos b).ge
    · refine le_add_right ((mean_mono _ fun p hp => realVal_le strong B (st S) w ⟨H, (rho, expandA rho), s, p⟩
        ⟨v, Stock.key_short hs, fun l c => b ⟨l, c⟩, joins v hp⟩).trans_eq ?_)
      rw [mean_add_const]
      exact congrArg (· + _) ((mean_congr _ fun p _ => idealVal_leaked H strong B _ s p).trans ((leaked_uniform v s fun l =>
        idealVal strong B ⟨H, (rho, expandA rho), s, fun i => (l i).getD 0⟩).trans
          (mean_congr _ fun p _ => (idealVal_leaked H strong B _ s p).symm)))
  have fin : (mean (unif Rho) fun rho => mean Stock.key fun s => mean (unif _) fun p =>
      idealVal strong B ⟨H, (rho, expandA rho), s, p⟩) ≠ ⊤ := mean_ne_top _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ =>
    mean_le_one _ fun _ => wins_le_one ..
  have last : (mean (unif Rho) fun rho => mean Stock.key (bad rho)).toReal = if S.loads then second expandA else 0 := by
    split_ifs with l
    · simp only [bad, l, true_and, mean_ind]
      rw [mean_unif, second, expect_eq_sum_div_card, ENNReal.toReal_div, ENNReal.toReal_sum fun _ _ => event_ne_top _ _,
        ENNReal.toReal_natCast, card_univ]
    · simp [bad, l, ind]
  rw [real_eq, ideal_eq, machinery, ← last]
  have := toReal_le_add (ENNReal.add_ne_top.2 ⟨fin, (slack_real N).1⟩) (mean_ne_top _ fun _ => mean_ind_le_one _ _) main
  rw [ENNReal.toReal_add fin (slack_real N).1] at this
  linarith [(slack_real (S := S) N).2]

theorem unforgeable_of (h : Reduces) : Unforgeable := by
  intro S H expandA B n m L N v w hL hN
  have a := Main.unforgeable H expandA N L _ (starts w hN) hL
  have b := h S H expandA false B n m v w
  have c := h S H expandA true B n m v w
  dsimp only at a ⊢
  exact ⟨by linarith [a.1], by linarith [a.2]⟩
theorem asks : Asks := fun S H E B n m L pk w => Main.asks _ L _ _ (fun pk => (starts w le_rfl pk).of_le fun x => by
  rcases x with _ | (_ | _ | _) <;> simp [Form.Ask.signs, Form.Ask.draws]) pk
theorem uniformExpand_of (h : Unforgeable) : UniformExpand := by
  intro S H B n m L N v w hL hN
  have two : 𝔼 E : Rho → Mat, (if S.loads then second E else 0) ≤ 1 / 2 ^ 3000 := by
    split_ifs
    · exact secondMean
    · rw [Fintype.expect_const]; exact div_nonneg zero_le_one (pow_nonneg zero_le_two _)
  have fin : 𝔼 E : Rho → Mat, 𝔼 rho, min 1 (1.02 * Regularity.fine (E rho)) ≤ 1 / 2 ^ 394 := by
    rw [expect_comm, expect_congr rfl fun rho _ => Gyre.Online.expect_seed (fun A => min 1 (1.02 * Regularity.fine A)) rho,
      expect_const univ_nonempty]
    exact Main.small.2.2
  have fin' := mul_le_mul_of_nonneg_left fin (Nat.cast_nonneg (α := ℝ) N)
  have gs : (if S.loads then 1 / (q : ℝ) ^ 9 else 1 / (M : ℝ) ^ 11) ≤ 1 / (q : ℝ) ^ 9 := by
    split_ifs
    · rfl
    · exact one_div_le_one_div_of_le (by norm_num [q]) (by norm_num [q])
  have gs' := mul_le_mul_of_nonneg_left gs (Nat.cast_nonneg (α := ℝ) (reads n m))
  have a := expect_le_expect (s := univ) fun E _ => (h S H E (B E) n m L N v (w E) hL hN).1
  have b := expect_le_expect (s := univ) fun E _ => (h S H E (B E) n m L N v (w E) hL hN).2
  simp only [machinery, expect_add_distrib, Fintype.expect_const, ← mul_expect] at a b ⊢
  rw [mul_one_div] at fin'
  generalize (1 : ℝ) / 2 ^ 3000 = z at *
  generalize (N : ℝ) / 2 ^ 394 = z' at *
  exact ⟨by linarith, by linarith⟩
end DealtWrap.LowFirst
