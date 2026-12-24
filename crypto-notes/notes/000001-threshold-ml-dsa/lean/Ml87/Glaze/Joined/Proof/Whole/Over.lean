import Ml87.Glaze.Joined.Proof.Whole.Boarded
import Ml87.Glaze.Joined.Statement.Dealt
-- A copy of `Glaze.Joined.Proof.Whole.Over` at the constants of ML-DSA-87.
/-! # Theorem A over the ideal session, from its parts -/
noncomputable section
namespace Glaze.Game.Joined
open Common hiding Vec
open Common.Threshold Common.KeyOnly JointTest Real
open Finset hiding image
open Joins (root_le le_root)
set_option exponentiation.threshold 1100

theorem factor_le (hT : TrialFigures) {n : Numbers} (qa : n.Qa ≤ 2 ^ 72) : trialFactor n.tests ≤ 1.0052 := by
  have t : (n.tests : ℝ) ≤ 9 * 2 ^ 72 := by exact_mod_cast (max_le (by norm_num) (Nat.mul_le_mul_left 9 qa) : n.tests ≤ 9 * 2 ^ 72)
  have p := le_root (x := 82.8) (y := 1.74 * 2 ^ 82) 5 414 (by norm_num) (by norm_num) (by norm_num)
  refine (hT.2.2 _).trans ((exp_le_exp.2 (le_trans (b := 9 * 2 ^ 72 / (1.74 * 2 ^ 82)) (by gcongr) (by norm_num : _ ≤ (0.0051 : ℝ)))).trans ?_)
  have := (abs_le.1 (Real.exp_bound (x := 0.0051) (by norm_num [abs_of_pos]) (n := 2) (by norm_num))).2
  simp only [sum_range_succ, range_zero, sum_empty, abs_of_pos (show (0 : ℝ) < 0.0051 by norm_num)] at this
  norm_num [Nat.factorial] at this ⊢
  linarith
theorem loss_le (n : Numbers) : trialLoss n.tests ≤ 2⁻¹ ^ 215 := by
  have t : (2 ^ 11 : ℝ) ≤ n.tests := by exact_mod_cast (le_max_left .. : 2 ^ 11 ≤ n.tests)
  refine (exp_le_exp.2 (show _ ≤ -((215 : ℕ) * 1 : ℝ) by push_cast; linarith)).trans ?_
  rw [exp_neg, exp_nat_mul, inv_pow]
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ zero_le_two (by linarith [add_one_le_exp 1]) _)
theorem small_sum {Q₁ Q₂ Q₃ Q₄ Q k a F l x x' y z : ℝ} (h₁ : 0 ≤ Q₁ ∧ Q₁ ≤ Q) (h₂ : 0 ≤ Q₂ ∧ Q₂ ≤ Q) (h₃ : 0 ≤ Q₃ ∧ Q₃ ≤ Q) (h₄ : 0 ≤ Q₄ ∧ Q₄ ≤ Q)
    (lo : 2 ^ 23 ≤ Q) (hi : Q ≤ 2 ^ 180) (hk : 0 ≤ k ∧ k ≤ 675) (ha : 0 ≤ a) (hF : 0 ≤ F ∧ F ≤ 1.0052) (hl : l ≤ 2⁻¹ ^ 215) (x0 : 0 ≤ 1 / x)
    (p₁ : 1 / x + 1 / 2 ^ 198 ≤ 1 / x') (hy : 0 ≤ y ∧ y ≤ a / 2 ^ 170) (p₂ : 9.17 / 2 ^ 161 ≤ 1 / z) :
    Q₄ ^ 2 / 2 ^ 512 + (Q₁ / x + 2 * Q₁ ^ 2 / 2 ^ 384 + Q₁ / 2 ^ 1000) + (l + F * (Q₂ ^ 2 / 2 ^ 384 + 8 * Q₂ ^ 2 / 2 ^ 513 + k * Q₂ / 2 ^ 256 + y + 9.1 * a / 2 ^ 161 + 2⁻¹ ^ 215 +
      Q₃ ^ 2 / 2 ^ 508 + 46 * Q₃ / 2 ^ 256)) ≤ Q / x' + a / z := by
  have Q0 : 0 ≤ Q := h₁.1.trans h₁.2
  have sq {s : ℝ} (h : 0 ≤ s ∧ s ≤ Q) : s ^ 2 ≤ 2 ^ 180 * Q := by rw [sq]; exact mul_le_mul (h.2.trans hi) h.2 h.1 (by positivity)
  have s₁ := sq h₁; have s₂ := sq h₂; have s₃ := sq h₃; have s₄ := sq h₄
  have kk : k * Q₂ ≤ 675 * Q := (mul_le_mul_of_nonneg_right hk.2 h₂.1).trans (by linarith [h₂.2])
  have inner : Q₂ ^ 2 / 2 ^ 384 + 8 * Q₂ ^ 2 / 2 ^ 513 + k * Q₂ / 2 ^ 256 + y + 9.1 * a / 2 ^ 161 + 2⁻¹ ^ 215 + Q₃ ^ 2 / 2 ^ 508 + 46 * Q₃ / 2 ^ 256 ≤
      Q / 2 ^ 203 + 9.11 * a / 2 ^ 161 := by
    have := hy.2
    simp only [div_eq_mul_inv] at *
    norm_num at *
    nlinarith [h₃.2]
  have pos : 0 ≤ Q / 2 ^ 203 + 9.11 * a / 2 ^ 161 := by positivity
  have t₀ := (mul_le_mul_of_nonneg_left inner hF.1).trans (mul_le_mul_of_nonneg_right hF.2 pos)
  have t₁ := mul_le_mul_of_nonneg_left p₁ Q0
  have t₂ := mul_le_mul_of_nonneg_left p₂ ha
  have t₄ := mul_le_mul_of_nonneg_right h₁.2 x0
  refine le_trans (add_le_add_right (add_le_add hl t₀) _) ?_
  simp only [div_eq_mul_inv, one_mul, mul_add] at *
  generalize x⁻¹ = x at *; generalize x'⁻¹ = x' at *; generalize z⁻¹ = z at *
  norm_num at *
  nlinarith [h₁.2]
theorem in_print (hT : TrialFigures) {Γ : Setting} {n : Numbers} (sp : Γ.Specified n) (cap : n.total ≤ 2 ^ 180) (x : ℝ) :
    nameLoss n + proofLoss n.unnamed Γ.ρ.N + n.unnamed.extracted.delayed.boarded Γ.ρ x ≤ n.inPrint x := by
  have nar := OnLines.narrow sp.lines
  have N := nar.2.2
  have ch : Γ.ρ.N.choose 2 ≤ 300 := (Nat.choose_le_choose 2 N).trans (by decide)
  have one := Joins.one_le_rate sp.dealer.rate
  have c₁ : argumentCalls n.unnamed.q (2 ^ 5 * n.unnamed.qM) (Γ.ρ.N * n.unnamed.Qa) ≤ n.total := by
    have := Nat.mul_le_mul_right n.Qa N
    simp only [argumentCalls, Numbers.total, Numbers.unnamed]; omega
  have c₂ : n.unnamed.extracted.delayed.q + 2 ^ 10 * (n.unnamed.extracted.delayed.qM + 32) + n.Qa * Γ.ρ.N ^ 2 ≤ n.total := by
    have := Nat.mul_le_mul_left n.Qa (Nat.pow_le_pow_left N 2)
    simp only [Numbers.delayed, Numbers.extracted, Numbers.unnamed, Numbers.total]; omega
  have c₃ : n.unnamed.extracted.delayed.realized.calls ≤ n.total := by
    simp only [Numbers.delayed, Numbers.extracted, Numbers.unnamed, Numbers.realized, Numbers.calls, Numbers.total]; omega
  have c₄ : 2 ^ 23 ≤ n.total ∧ n.q + 2 * n.qM ≤ n.total := by unfold Numbers.total; omega
  have F := factor_le hT sp.caps.1
  have F0 : 0 ≤ trialFactor n.tests := (exp_pos _).le
  replace c₁ := (Nat.cast_le (α := ℝ)).2 c₁
  replace c₂ := (Nat.cast_le (α := ℝ)).2 c₂
  replace c₃ := (Nat.cast_le (α := ℝ)).2 c₃
  have c₅ := (Nat.cast_le (α := ℝ)).2 c₄.2
  replace c₄ := (Nat.cast_le (α := ℝ)).2 c₄.1
  replace cap := (Nat.cast_le (α := ℝ)).2 cap
  have N' : (Γ.ρ.N : ℝ) ≤ 25 := by exact_mod_cast N
  have T' : (Γ.ρ.T : ℝ) ≤ 25 := by exact_mod_cast ((by decide +kernel : ∀ ρ ∈ keys, ρ.T ≤ 25) _ sp.lines.1)
  have ch' : (Γ.ρ.N.choose 2 : ℝ) ≤ 300 := by exact_mod_cast ch
  push_cast at c₂ c₄ c₅ cap
  have p₁ : (1 : ℝ) / 2 ^ (192.6 : ℝ) + 1 / 2 ^ 198 ≤ 1 / 2 ^ (192.5 : ℝ) := by
    have a := le_root (x := 192.6) (y := 1.5157 * 2 ^ 192) 5 963 (by norm_num) (by norm_num) (by norm_num)
    have b := root_le (x := 192.5) (y := 1.4143 * 2 ^ 192) 2 385 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact le_trans (b := 1 / (1.5157 * 2 ^ 192) + 1 / 2 ^ 198) (by gcongr) (le_trans (b := 1 / (1.4143 * 2 ^ 192)) (by norm_num) (by gcongr))
  have p₂ : (9.17 : ℝ) / 2 ^ 161 ≤ 1 / 2 ^ (157.8 : ℝ) :=
    le_trans (b := 1 / (1.7412 * 2 ^ 157)) (by norm_num) (by
      gcongr; exact root_le (x := 157.8) 5 789 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have p₃ : (1.0052 : ℝ) * 2 ^ (0.52 : ℝ) ≤ 2 ^ (0.528 : ℝ) := by
    rw [show (0.528 : ℝ) = 0.008 + 0.52 by norm_num, rpow_add two_pos]
    gcongr
    have := rpow_le_rpow_of_exponent_le one_le_two (show (1 / 128 : ℝ) ≤ 0.008 by norm_num)
    exact (le_root (x := 1 / 128) (y := 1.0052) 128 1 (by norm_num) (by norm_num) (by norm_num)).trans this
  have a0 : (0 : ℝ) ≤ n.Qa := Nat.cast_nonneg _
  have y : 0 ≤ (Γ.ρ.T : ℝ) * n.Qa / (2 * (prime : ℝ) ^ 4) ∧ (Γ.ρ.T : ℝ) * n.Qa / (2 * (prime : ℝ) ^ 4) ≤ n.Qa / 2 ^ 170 :=
    ⟨by positivity, le_trans (b := 25 * n.Qa / (2 * (prime : ℝ) ^ 4)) (by gcongr) (by
      rw [div_le_div_iff₀ (by norm_num [prime]) (by positivity)]; norm_num [prime]; nlinarith)⟩
  have s := small_sum (k := 3 * Γ.ρ.N + 2 * Γ.ρ.N.choose 2) ⟨Nat.cast_nonneg _, c₁⟩ ⟨by positivity, c₂⟩ ⟨Nat.cast_nonneg _, c₃⟩ ⟨by positivity, c₅⟩ (by linarith) (by linarith)
    ⟨by positivity, by linarith⟩ a0 ⟨F0, F⟩ (loss_le n) (by positivity) p₁ y p₂
  have m := max_le_max_left ((2 : ℝ)⁻¹ ^ 192) (add_le_add_right (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (add_nonneg (Nat.cast_nonneg _) (pow_nonneg zero_le_two 114)) (add_le_add_left c₃ (2 ^ 114)) 2) (pow_nonneg zero_le_two 513)) (x + n.Qa * n.spill))
  have m0 : (0 : ℝ) ≤ max (2⁻¹ ^ 192) (x + n.Qa * n.spill + ((n.unnamed.extracted.delayed.realized.calls : ℝ) + 2 ^ 114) ^ 2 / 2 ^ 513) := le_max_of_le_left (by positivity)
  have big : trialFactor n.tests * (2 ^ (0.52 : ℝ) * n.R * max (2⁻¹ ^ 192) (x + n.Qa * n.spill + ((n.unnamed.extracted.delayed.realized.calls : ℝ) + 2 ^ 114) ^ 2 / 2 ^ 513)) ≤
      2 ^ (0.528 : ℝ) * n.R * max (2⁻¹ ^ 192) (x + n.Qa * n.spill + ((n.total : ℝ) + 2 ^ 114) ^ 2 / 2 ^ 513) := by
    have R0 := zero_le_one.trans one
    rw [← mul_assoc, ← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right F (by positivity)).trans p₃) R0) m m0 (by positivity)
  refine le_trans (le_of_eq ?_) (add_le_add s big)
  simp only [Numbers.boarded, nameLoss, proofLoss, argumentLoss, poolLoss, Numbers.tests]
  simp only [Numbers.delayed, Numbers.extracted, Numbers.unnamed]
  push_cast
  ring
attribute [local irreducible] solver in
theorem overSession_of (hB : ToBoard) (hO : EarlyOrder) (hE : Early) (hW : Boarded) (hT : TrialFigures) : OverSession := by
  intro Γ oneKey d n C U j A sp sub c cap B
  obtain ⟨a₁, c₁⟩ := hB Γ _ oneKey d n C A sp.lines sp.dealer sp.rotation rfl (hO Γ) (few_of sp.lines.1 sub) c
  obtain ⟨a₂, c₂⟩ := hE Γ realTest n.unnamed.extracted C (lowered n C A)
  have c₃ : n.unnamed.extracted.delayed.realized.calls ≤ n.total := by
    simp only [Numbers.delayed, Numbers.extracted, Numbers.unnamed, Numbers.realized, Numbers.calls, Numbers.total]; omega
  obtain ⟨a₃, c₄⟩ := hW Γ n.unnamed.extracted.delayed C U j _ ⟨sp.lines, sp.rotation, sp.dealer, sp.covers, sp.figures, sp.caps⟩ sub (c₂ c₁) (c₃.trans cap)
  simp only [B, solverOver]
  refine ⟨?_, fun o k => Law.calls_mono (c₄ o k) (by rw [show n.unnamed.extracted.delayed.Qa = n.Qa from rfl]; omega)⟩
  have same {S : Session Γ} (n n' : Numbers) (A : Adversary (scheme₂ Γ realTest S) (Forgery (types Γ))) (e : n.Qa = n'.Qa) (e' : n.Qs = n'.Qs) :
      advantage₂ n C A = advantage₂ n' C A := by unfold advantage₂; rw [e, e']
  have sum {w a s m p b i : ℝ} (h₁ : w ≤ a + (s + m + p)) (h₂ : a ≤ b) (h₃ : m + p + b ≤ i) : w ≤ s + i := by linarith
  exact sum a₁ (((same n n.unnamed.extracted _ rfl rfl).trans (a₂.trans (same _ n.unnamed.extracted.delayed _ rfl rfl))).trans_le a₃) (in_print hT sp cap _)
theorem specified (hL : ListSound) (hN : SpecNearHaar) (hF : Figured) (hH : Heavy.Specifies) {ρ : Row} (row : ρ ∈ keys) {L : Listing ρ} (ok : L.Checks) (cut more) {R : ℝ} {Qa Qs : ℕ} (q qM : ℕ)
    (rate : ((deal ρ).toOuterMeasure {x | (L.written cut more).Δ.pass x}).toReal * R = 1) (qa : Qa ≤ 2 ^ 72) (qs : Qs ≤ 2 ^ 64) :
    (L.written cut more).Specified (.proved R Qa Qs q qM) := by
  obtain ⟨on, -, sound, -⟩ := hL ρ row L ok cut more fun t => Heavy.sampler (lineAt ρ t) (2 ^ 19)
  exact ⟨on, hN, sound R rate, hH ρ row L ok cut more _ _ _ _ le_rfl (hF _ hN) (by norm_num [Numbers.proved]) (by norm_num [Numbers.proved]), ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, qa, qs⟩
theorem closed_of (h : OverSession) (hL : ListSound) (hN : SpecNearHaar) (hF : Figured) (hH : Heavy.Specifies) : Closed := by
  intro ρ row L ok cut more Γ oneKey d R Qa Qs q qM C U j A n rate sub c qa qs cap
  exact (h Γ oneKey d n C U j A (specified hL hN hF hH row ok cut more q qM rate qa qs) sub c cap).1
/-- The loss for seeds and the bound in print, at the caps. -/
theorem at_caps {n : Numbers} {d N : ℕ} (x : ℝ) (one : 1 ≤ n.R) (hN : N ≤ 25) (hd : d ≤ 2 ^ 100) (cap : n.total ≤ 2 ^ 128) (qa : n.Qa ≤ 2 ^ 72) (spill : n.spill = 2⁻¹ ^ 272) :
    seedLoss n d N ≤ n.R / 2 ^ 127 + (1 - 1 / n.R) ^ d ∧ n.inPrint x ≤ 0.708 / 2 ^ 64 + 2 ^ (0.528 : ℝ) * n.R * max (2⁻¹ ^ 192) (x + 2⁻¹ ^ 199) := by
  have s : n.q + d * 2 ^ (N + 2) ≤ 2 ^ 129 := by
    have := Nat.mul_le_mul hd (Nat.pow_le_pow_right two_pos (Nat.add_le_add_right hN 2))
    unfold Numbers.total at cap; omega
  replace s : (n.q + d * 2 ^ (N + 2) : ℝ) ≤ 2 ^ 129 := by exact_mod_cast s
  replace cap : (n.total : ℝ) ≤ 2 ^ 128 := by exact_mod_cast cap
  replace qa : (n.Qa : ℝ) ≤ 2 ^ 72 := by exact_mod_cast qa
  have a := le_root (x := 192.5) (y := 1.4142 * 2 ^ 192) 2 385 (by norm_num) (by norm_num) (by norm_num)
  have b : (2 : ℝ) ^ 157 ≤ 2 ^ (157.8 : ℝ) := by rw [← rpow_natCast]; exact rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
  have small : (n.total / 2 ^ (192.5 : ℝ) + n.Qa / 2 ^ (157.8 : ℝ) : ℝ) ≤ 0.708 / 2 ^ 64 :=
    le_trans (b := 2 ^ 128 / (1.4142 * 2 ^ 192) + 2 ^ 72 / 2 ^ 157) (by gcongr) (by norm_num)
  have seeds : n.R * (n.q + d * 2 ^ (N + 2)) / 2 ^ 256 ≤ n.R / 2 ^ 127 :=
    le_trans (b := n.R * 2 ^ 129 / 2 ^ 256) (by gcongr) (le_of_eq (by ring))
  have inner : x + n.Qa * n.spill + (n.total + 2 ^ 114) ^ 2 / 2 ^ 513 ≤ x + 2⁻¹ ^ 199 := by
    have t : (n.total + 2 ^ 114 : ℝ) ^ 2 ≤ (2 ^ 128 + 2 ^ 114) ^ 2 := pow_le_pow_left₀ (add_nonneg (Nat.cast_nonneg _) (pow_nonneg zero_le_two _)) (add_le_add_left cap _) 2
    rw [spill, add_assoc]
    exact add_le_add_right (le_trans (add_le_add (mul_le_mul_of_nonneg_right qa (pow_nonneg (by norm_num) _)) (div_le_div_of_nonneg_right t (pow_nonneg zero_le_two _))) (by norm_num)) _
  exact ⟨add_le_add_left seeds _, add_le_add small (mul_le_mul_of_nonneg_left (max_le_max_left _ inner) (mul_nonneg (rpow_nonneg zero_le_two _) (zero_le_one.trans one)))⟩
theorem inNumbers_of (h : Closed) : InNumbers := by
  intro ρ row L ok cut more Γ oneKey d R Qa Qs q qM C U j A n rate sub c qa qs cap hd
  have := h ρ row L ok cut more oneKey d R Qa Qs q qM C U j A rate sub c qa qs (cap.trans (by norm_num))
  have k := at_caps (n := n) (hardness U (solverOver n C U j A)) (Joins.one_le_rate rate) ((by decide +kernel : ∀ ρ ∈ keys, ρ.N ≤ 25) _ row) hd cap qa rfl
  have sum {w s i a f v : ℝ} (h₁ : w ≤ s + i) (h₂ : s ≤ a + f) (h₃ : i ≤ 0.708 / 2 ^ 64 + v) : w ≤ 1 / 2 ^ 64 + a + f + v := by
    have : (0.708 / 2 ^ 64 : ℝ) ≤ 1 / 2 ^ 64 := by norm_num
    linarith
  exact sum this k.1 k.2

end Glaze.Game.Joined
