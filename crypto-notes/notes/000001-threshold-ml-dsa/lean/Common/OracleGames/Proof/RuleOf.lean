import Common.OracleGames.Proof.Chains
import Common.OracleGames.Statement.Rules
import Common.OracleGames.Proof.RelayTop
import Common.OracleGames.Proof.ReprogramTop
import Common.Prog
import Common.Oracle
/-! # The rules for programs with q calls, from the bounds of the games -/
noncomputable section
namespace Common
open Classical
variable {Q α : Type} {R : Q → Type}

theorem Hide.calls_playerLaw {o : Q → Bool} {p : Prog Q R α} {q : ℕ} (h : Law.Calls o p q) :
    Law.Calls (fun x => !x matches .send _) (Hide.playerLaw o p) q := by
  induction p generalizing q with
  | ret _ => trivial
  | draw p k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih =>
    obtain ⟨a, b⟩ := h
    unfold Hide.playerLaw
    cases e : o x <;> simp only [e] at a b
    · exact ⟨Nat.zero_le _, fun r => ih r (b r)⟩
    · exact ⟨a, fun r => ih r (b r)⟩
theorem Hide.calls_player {o : Q → Bool} {p : Coin.Prog Q R α} {q : ℕ} (h : p.Calls o q) :
    Law.Calls (fun x => !x matches .send _) (Hide.player o p) q := Hide.calls_playerLaw (calls_ofCoins h)
theorem counted_of (hide : Hide.Counted) (search : Search.Counted) (collide : Collide.Counted) (factor : SmallRange.Counted) :
    Counted := by
  have one (Q X α : Type) (R : Q → Type) (Y : X → Type) (D : Hide.Player R Y α) (q : ℕ) (μ : ℝ)
      (h : Law.Calls (fun x => !x matches .send _) D q) : Hide.Resists D μ 0 (q * μ) := fun Z V C out ok hid => by
    have := (hide Q X Z α R Y V C D out q ok h).trans <| (Finset.sum_le_sum fun i _ => hid _).trans (b := ∑ _i ∈ Finset.range q, μ) le_rfl
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
    exact chains.1 _ _ _ (by linarith [(abs_le.1 this).2])
  refine ⟨one, fun Q α R o p q k n ε h => ⟨Hide.calls_playerLaw h, ?_, ?_, fun e => ?_⟩,
    fun Q R o p q k n m M P h => ⟨fun e => ?_, fun e => ?_⟩⟩
  · intro Q' X R' Y W fits
    simpa using one _ _ _ _ _ _ (k * q + n) ε (relayed.1 _ _ _ _ _ _ _ _ _ _ _ _ _ fits h)
  · intro W X Z Y V Γ ε' H ok mean fits
    refine (search W X Z Y V Γ ε' _ (k * q + n) ok fun w => Law.calls_map.2 (relayed.1 _ _ _ _ _ _ _ _ _ _ _ _ _ (fits w) h)).trans ?_
    rw [ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul' (le_of_eq ?_) mean
    rw [← ENNReal.ofReal_natCast]; push_cast; rfl
  · intro W X T Y ω μ f H spread fits
    simpa using collide W X T Y ω μ f ε _ (k * q + n) e spread fun w =>
      Law.calls_map.2 (relayed.1 _ _ _ _ _ _ _ _ _ _ _ _ _ (fits w) h)
  · intro X S Y _ _ W fits _ mass
    have := (Reprogram.countedMean X S Y _ (k * q + n) (relayed.1 _ _ _ _ _ _ _ _ _ _ _ _ _ fits h)).trans (mul_le_mul' le_rfl mass)
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at this
    simpa using this
  · intro X P Y Z _ _ _ _ s W hM fits
    have b := factor X P Y Z s _ (k * q + n) (relayed.1 _ _ _ _ _ _ _ _ _ _ _ _ _ fits h)
    have nn : (0 : ℝ) ≤ ((k * q + n : ℕ) : ℝ) * (((k * q + n : ℕ) : ℝ) - 1) / 2 := by
      rcases Nat.eq_zero_or_pos (k * q + n) with z | z
      · simp [z]
      · have : (1 : ℝ) ≤ ((k * q + n : ℕ) : ℝ) := by exact_mod_cast z
        exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
    have c := b.trans (div_le_div_of_nonneg_left nn (by exact_mod_cast e) (by exact_mod_cast hM : (M : ℝ) ≤ _))
    push_cast at c
    exact ⟨chains.1 _ _ _ (by linarith [(abs_le.1 c).2]), chains.1 _ _ _ (by linarith [(abs_le.1 c).1])⟩
end Common
