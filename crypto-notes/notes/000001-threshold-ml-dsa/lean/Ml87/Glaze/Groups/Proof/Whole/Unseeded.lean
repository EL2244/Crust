import Ml87.Glaze.Centred.Pingo.Scores.Proof.Twist.Top
import Ml87.Glaze.Groups.Proof.Board
import Ml87.Glaze.Groups.Proof.Check.Main
import Ml87.Glaze.Groups.Proof.Draws.Join
import Ml87.Glaze.Groups.Proof.Engine.Layout
import Ml87.Glaze.Groups.Proof.Engine.Main
import Ml87.Glaze.Groups.Proof.Figures.Wide
import Ml87.Glaze.Groups.Proof.Heavy.Main
import Ml87.Glaze.Groups.Statement.Unseeded
-- A copy of `Glaze.Joined.Proof.Whole.Unseeded` for keys on small groups.
/-! # The bound with a dealer that draws directly, from its parts -/
noncomputable section
namespace Glaze.Game.Joined.Unseeded
open Common hiding Vec
open Common.Threshold Common.KeyOnly JointTest Real
open Finset hiding image
open Joins (root_le le_root)
set_option exponentiation.threshold 1100

theorem small_sum {Q₁ Q₂ Q₃ Q₄ Q k a F l x x' y z : ℝ} (h₁ : 0 ≤ Q₁ ∧ Q₁ ≤ Q) (h₂ : 0 ≤ Q₂ ∧ Q₂ ≤ Q) (h₃ : 0 ≤ Q₃ ∧ Q₃ ≤ Q) (h₄ : 0 ≤ Q₄ ∧ Q₄ ≤ Q)
    (lo : 2 ^ 23 ≤ Q) (hk : 0 ≤ k ∧ k ≤ 675) (ha : 0 ≤ a) (hF : 0 ≤ F ∧ F ≤ 1.0052) (hl : l ≤ 2⁻¹ ^ 215) (x0 : 0 ≤ 1 / x)
    (p₁ : 1 / x + 1 / 2 ^ 198 ≤ 1 / x') (hy : 0 ≤ y ∧ y ≤ a / 2 ^ 170) (p₂ : 9.17 / 2 ^ 161 ≤ 1 / z) :
    Q₄ ^ 2 / 2 ^ 512 + (Q₁ / x + 2 * Q₁ ^ 2 / 2 ^ 384 + Q₁ / 2 ^ 1000) + (l + F * (Q₂ ^ 2 / 2 ^ 384 + 8 * Q₂ ^ 2 / 2 ^ 513 + k * Q₂ / 2 ^ 256 + y + 9.1 * a / 2 ^ 161 + 2⁻¹ ^ 215 +
      Q₃ ^ 2 / 2 ^ 508 + 46 * Q₃ / 2 ^ 256)) ≤ Q / x' + a / z + 3.1 * Q ^ 2 / 2 ^ 384 := by
  have Q0 : 0 ≤ Q := h₁.1.trans h₁.2
  have sq {s : ℝ} (h : 0 ≤ s ∧ s ≤ Q) : s ^ 2 ≤ Q ^ 2 := pow_le_pow_left₀ h.1 h.2 2
  have s₁ := sq h₁; have s₂ := sq h₂; have s₃ := sq h₃; have s₄ := sq h₄
  have kk : k * Q₂ ≤ 675 * Q := (mul_le_mul_of_nonneg_right hk.2 h₂.1).trans (by linarith [h₂.2])
  have inner : Q₂ ^ 2 / 2 ^ 384 + 8 * Q₂ ^ 2 / 2 ^ 513 + k * Q₂ / 2 ^ 256 + y + 9.1 * a / 2 ^ 161 + 2⁻¹ ^ 215 + Q₃ ^ 2 / 2 ^ 508 + 46 * Q₃ / 2 ^ 256 ≤
      Q / 2 ^ 203 + 9.11 * a / 2 ^ 161 + 1.01 * Q ^ 2 / 2 ^ 384 := by
    have := hy.2
    simp only [div_eq_mul_inv] at *
    norm_num at *
    nlinarith [h₃.2, sq_nonneg Q]
  have pos : 0 ≤ Q / 2 ^ 203 + 9.11 * a / 2 ^ 161 + 1.01 * Q ^ 2 / 2 ^ 384 := by positivity
  have t₀ := (mul_le_mul_of_nonneg_left inner hF.1).trans (mul_le_mul_of_nonneg_right hF.2 pos)
  have t₁ := mul_le_mul_of_nonneg_left p₁ Q0
  have t₂ := mul_le_mul_of_nonneg_left p₂ ha
  have t₄ := mul_le_mul_of_nonneg_right h₁.2 x0
  refine le_trans (add_le_add_right (add_le_add hl t₀) _) ?_
  simp only [div_eq_mul_inv, one_mul, mul_add] at *
  generalize x⁻¹ = x at *; generalize x'⁻¹ = x' at *; generalize z⁻¹ = z at *
  norm_num at *
  nlinarith [h₁.2, sq_nonneg Q]
theorem in_print (hT : TrialFigures) {Γ : Setting} {n : Numbers} (sp : Γ.Specified n) (x : ℝ) :
    nameLoss n + proofLoss n.unnamed Γ.ρ.N + n.unnamed.extracted.delayed.boarded Γ.ρ x ≤ wide n x := by
  have nar := OnLines.narrow sp.lines
  have N := nar.2.2
  have ch : Γ.ρ.N.choose 2 ≤ 300 := (Nat.choose_le_choose 2 N).trans (by decide)
  have one := rate_ge sp.dealer.rate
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
  have N' : (Γ.ρ.N : ℝ) ≤ 25 := by exact_mod_cast N
  have T' : (Γ.ρ.T : ℝ) ≤ 25 := by exact_mod_cast ((by decide +kernel : ∀ ρ ∈ keys, ρ.T ≤ 25) _ sp.lines.1)
  have ch' : (Γ.ρ.N.choose 2 : ℝ) ≤ 300 := by exact_mod_cast ch
  push_cast at c₂ c₄ c₅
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
  have s := small_sum (k := 3 * Γ.ρ.N + 2 * Γ.ρ.N.choose 2) ⟨Nat.cast_nonneg _, c₁⟩ ⟨by positivity, c₂⟩ ⟨Nat.cast_nonneg _, c₃⟩ ⟨by positivity, c₅⟩ (by linarith)
    ⟨by positivity, by linarith⟩ a0 ⟨F0, F⟩ (loss_le n) (by positivity) p₁ y p₂
  have m := max_le_max_left ((2 : ℝ)⁻¹ ^ 192) (add_le_add_right (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (add_nonneg (Nat.cast_nonneg _) (pow_nonneg zero_le_two 114)) (add_le_add_left c₃ (2 ^ 114)) 2) (pow_nonneg zero_le_two 513)) (x + n.Qa * n.spill))
  have m0 : (0 : ℝ) ≤ max (2⁻¹ ^ 192) (x + n.Qa * n.spill + ((n.unnamed.extracted.delayed.realized.calls : ℝ) + 2 ^ 114) ^ 2 / 2 ^ 513) := le_max_of_le_left (by positivity)
  have big : trialFactor n.tests * (2 ^ (0.52 : ℝ) * n.R * max (2⁻¹ ^ 192) (x + n.Qa * n.spill + ((n.unnamed.extracted.delayed.realized.calls : ℝ) + 2 ^ 114) ^ 2 / 2 ^ 513)) ≤
      2 ^ (0.528 : ℝ) * n.R * max (2⁻¹ ^ 192) (x + n.Qa * n.spill + ((n.total : ℝ) + 2 ^ 114) ^ 2 / 2 ^ 513) := by
    have R0 := zero_le_one.trans one
    rw [← mul_assoc, ← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right F (by positivity)).trans p₃) R0) m m0 (by positivity)
  refine le_trans (le_of_eq ?_) ((add_le_add s big).trans_eq (add_right_comm ..))
  simp only [Numbers.boarded, nameLoss, proofLoss, argumentLoss, poolLoss, Numbers.tests]
  simp only [Numbers.delayed, Numbers.extracted, Numbers.unnamed]
  push_cast
  ring
theorem boarded {Γ : Setting} {n : Numbers} {C} {U : PieceSet Γ.ρ} (j) {A : Adversary (scheme₂ Γ realTest (late Γ)) (Forgery (types Γ))}
    (sp : Γ.Specified n) (sub : C ⊆ U.1) (cnt : Counted₂ n A) (cap : n.realized.calls ≤ 2 ^ 256) : let B := solver n C U j A
    advantage₂ n C A ≤ n.boarded Γ.ρ (hardness U B) ∧ ∀ o k, Law.Calls (fun _ => true) (B o k) (n.realized.calls + 2 ^ 34 * n.Qa) := by
  intro B
  have fit : Γ.Fits n.realized := sp.fits figured Rip.rippled ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨z, t, f, r, α, l⟩ := sp.figures
  have nar := OnLines.narrow sp.lines
  have tests : Γ.Tests C n.Qa n.tests := fun S s h => (recastCounts.2 Γ C n.Qa sp.lines S s h).trans (Nat.mul_le_mul_right _ (le_max_right ..))
  have a₃ := ideally Γ _ C n n.tests A tests
  obtain ⟨a₂, c₂⟩ := realizes Γ idealTest C n (recast A) sp.lines sp.dealer (few_of sp.lines.1 sub) (recastCounts.1 _ _ _ _ _ _ cnt)
  have a₁ := toKeyOnly Γ n.realized C U j _ fit sub c₂
  have one := rate_ge sp.dealer.rate
  have caps : Qty.Wide.Caps n.realized := ⟨⟨z, t, f, by rw [show n.realized.rare = _ from r]; positivity, by rw [show n.realized.rare = _ from r]; norm_num⟩,
    ⟨α, l, one, (sp.covers 0).1⟩, sp.caps.1, sp.caps.2, cap⟩
  have rd := Qty.Wide.reading caps nar.2.1 _ (keyOnly_nonneg (shownDeal U) B)
  have up := ends _ sp.lines.1 U B
  have R0 : (0 : ℝ) ≤ 2 ^ (0.52 : ℝ) * n.R := mul_nonneg (by positivity) (zero_le_one.trans one)
  have mx := mul_le_mul_of_nonneg_left (max_le_max_left (2⁻¹ ^ 192 : ℝ)
    (add_le_add_left (add_le_add_left up (n.Qa * n.spill)) (((n.realized.calls : ℝ) + 2 ^ 114) ^ 2 / 2 ^ 513))) R0
  refine ⟨a₃.trans ((add_comm ..).trans_le (add_le_add_right (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le) _)), fun o k => ?_⟩
  · exact (a₂.trans (add_le_add_left (a₁.trans (rd.trans (add_le_add_right mx _))) _)).trans_eq (by simp only [Numbers.realized]; ring)
  · refine Law.calls_mono (forgerCounts Γ n.realized C U j _ fit sub c₂ o k) (Nat.add_le_add_left (Nat.mul_le_mul_right _ ?_) _)
    rw [show n.realized.L = _ from l]; norm_num
theorem deaf {Γ : Setting} {S : Session Γ} (Qa Qs : ℕ) : (model₇ (argued Γ S) Qa Qs).Deaf := by
  refine ⟨fun _ _ x => ?_, fun w i run x => ?_, fun _ _ => Iff.rfl⟩
  · rcases x with (_ | _ | _ | _ | _) | _ <;> rfl
  have e : requests w.voided = requests w := Refused.filterMap_voided _ (fun _ _ _ _ _ _ _ => rfl) w
  have e' : responses w.voided = responses w := Refused.filterMap_voided _ (fun _ _ _ _ _ _ _ => rfl) w
  simp only [model₇]
  rw [e, e']
  rcases x with (_ | _ | _ | _ | _) | _ <;> rfl
attribute [local irreducible] solver in
theorem onEngine : OnEngine := by
  intro ρ row L ok more Γ r R Qa Qs q qM C U j A n rate sub c qa qs cap n' A' B
  have sp := specified listSound Pingo.Scores.Twist.specNearHaar figured Heavy.specifies row ok more q qM rate qa qs
  have a₀ : strict n C A = advantage₇ n C ((scheme₇ _).swap.run A) := Ml87.Glaze.Swap.exact (deaf ..) ..
  obtain ⟨a₁, c₁⟩ := names Γ (argued Γ _) C n ((scheme₇ _).swap.run A) fun x => ⟨Refused.swap_law (fun _ _ _ => rfl) (c x).1, Refused.swap_law (fun _ _ _ => rfl) (c x).2⟩
  rw [sameCaps] at a₁
  obtain ⟨a₂, c₂⟩ := argues Γ _ C n.unnamed _ sp.lines sp.dealer (nearHaarTamed _ sp.rotation) rfl (OnEngine.ordered Γ C r) c₁
  obtain ⟨a₃, c₃⟩ := OnEngine.toSession Γ realTest C r n' A' sp.lines (few_of sp.lines.1 sub)
  have calls := total_calls n
  obtain ⟨a₄, c₄⟩ := boarded (n := n'.delayed) j ⟨sp.lines, sp.rotation, sp.dealer, sp.covers, sp.figures, sp.caps⟩ sub (c₃ c₂) (calls.trans cap)
  refine ⟨?_, fun o k => Law.calls_mono (c₄ o k) (Nat.add_le_add_right calls _)⟩
  have p := in_print trialFigures sp (hardness U B)
  have n₀ : 0 ≤ nameLoss n := by unfold nameLoss; positivity
  have sum {w v u m p t e f k a b i : ℝ} (h₀ : w ≤ v + m) (h₁ : v ≤ u + p) (h₂ : u ≤ t + e + f * (k + a)) (h₃ : a ≤ b) (h₄ : m + p + b ≤ i) (h₅ : 1 ≤ f) (h₆ : 0 ≤ m) (h₇ : 0 ≤ p) :
      w ≤ (t + e + f * (k + 0) - e) + e + f * i := by nlinarith
  exact sum (a₀.trans_le a₁) a₂ a₃ a₄ p (OnEngine.one_le_factor r) n₀ (proofLoss_nonneg ..)
theorem deafDrawn {Γ : Setting} {S : Session Γ} (D : Draws Γ.R) (Qa Qs : ℕ) : (model₇ (D.argued S) Qa Qs).Deaf := by
  refine ⟨fun _ _ x => ?_, fun w i run x => ?_, fun _ _ => Iff.rfl⟩
  · rcases x with (_ | _ | _ | _ | _) | _ <;> rfl
  have e : requests w.voided = requests w := Refused.filterMap_voided _ (fun _ _ _ _ _ _ _ => rfl) w
  have e' : responses w.voided = responses w := Refused.filterMap_voided _ (fun _ _ _ _ _ _ _ => rfl) w
  simp only [model₇]
  rw [e, e']
  rcases x with (_ | _ | _ | _ | _) | _ <;> rfl
attribute [local irreducible] solver in
theorem withCode : WithCode := by
  intro ρ row L ok more reciprocal root starts Γ r R Qa Qs q qM C U j A n rate sub c qa qs cap n' A' B
  have sp := specified listSound Pingo.Scores.Twist.specNearHaar figured Heavy.specifies row ok more q qM rate qa qs
  have a₀ : strict n C A = advantage₇ n C ((scheme₇ _).swap.run A) := Ml87.Glaze.Swap.exact (deafDrawn ..) ..
  obtain ⟨a₁, c₁⟩ := names Γ _ C n ((scheme₇ _).swap.run A) fun x => ⟨Refused.swap_law (fun _ _ _ => rfl) (c x).1, Refused.swap_law (fun _ _ _ => rfl) (c x).2⟩
  have a₅ := redraws Γ _ _ C n.unnamed (9 * n.Qa) (unnamed C n.Qa n.Qs ((scheme₇ _).swap.run A)) (2⁻¹ ^ 209) 16384 _ _ sp.dealer (recastCounts.2 Γ C _ sp.lines) (by positivity) (by norm_num)
    (price_nonneg (2 ^ (-44.4 : ℝ))) ⟨fun t _ => coded_near sp.lines starts t, testPriced.1 _ (2⁻¹ ^ 94) (by positivity) testMeets⟩
  rw [sameCaps] at a₅
  obtain ⟨a₂, c₂⟩ := argues Γ _ C n.unnamed _ sp.lines sp.dealer (nearHaarTamed _ sp.rotation) rfl (OnEngine.ordered Γ C r) (redrawnCounts Γ _ _ _ _ c₁)
  obtain ⟨a₃, c₃⟩ := OnEngine.toSession Γ realTest C r n' A' sp.lines (few_of sp.lines.1 sub)
  have calls := total_calls n
  obtain ⟨a₄, c₄⟩ := boarded (n := n'.delayed) j ⟨sp.lines, sp.rotation, sp.dealer, sp.covers, sp.figures, sp.caps⟩ sub (c₃ c₂) (calls.trans cap)
  refine ⟨?_, fun o k => Law.calls_mono (c₄ o k) (Nat.add_le_add_right calls _)⟩
  have p := in_print trialFigures sp (hardness U B)
  have n₀ : 0 ≤ nameLoss n := by unfold nameLoss; positivity
  have up {v u m p t e f k a b i : ℝ} (h₁ : v ≤ u + p) (h₂ : u ≤ t + e + f * (k + a)) (h₃ : a ≤ b) (h₄ : m + p + b ≤ i) (h₅ : 1 ≤ f) (h₆ : 0 ≤ m) (h₇ : 0 ≤ p) :
      v ≤ (t + e + f * (k + 0) - e) + e + f * i := by nlinarith
  have a₆ := a₅.trans (redrawn_mono (by norm_num) ENNReal.toReal_nonneg
    ((up a₂ a₃ a₄ p (OnEngine.one_le_factor r) n₀ (proofLoss_nonneg ..)).trans (le_max_right (2⁻¹ ^ 192) _)))
  have a₇ := a₆.trans (samplerFigures n qa (ρ.N - #C) ((Nat.sub_le ..).trans (OnLines.narrow sp.lines).2.2) _ (le_max_left ..)).1
  have sum {w v m s t y : ℝ} (h₀ : w ≤ v + m) (h₁ : v ≤ s + t + y) : w ≤ m + s + t + y := by linarith
  exact sum (a₀.trans_le a₁) a₇

end Glaze.Game.Joined.Unseeded
