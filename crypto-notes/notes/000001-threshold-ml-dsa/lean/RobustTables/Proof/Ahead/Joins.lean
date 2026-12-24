import RobustTables.Statement.Claims
import MoulinTables.Proof.Sampled.Figures
import MoulinTables.Proof.Sampled.Chains
import MoulinTables.Proof.KeyValues
import MoulinTables.Proof.Coin.Tail
import MoulinTables.Proof.Shifts
import MoulinTables.Proof.Known
import MoulinTables.Proof.Verdict
import MoulinTables.Proof.TableBounds
import MoulinTables.Proof.Whole

/-! # The joins: from the five steps to the bounds on forgery -/
noncomputable section
namespace RobustTables
open Common Common.KeyOnly MoulinTables MoulinTables.Wire Finset Function Classical
open MoulinCores (bits smoothFactor)
open MoulinCores.Joined (Below aside_sample)
open MoulinTables.Sampled (below_shown serve_feigning calls_feigning chains_le devs_ge)
open Firm
open scoped ENNReal

namespace Joins
/-- A bound that holds after each value of a first draw holds with the draw. -/
theorem pr_draw {β : Type} (l : PMF β) {f g : β → P Prop} {c e : ℝ} (hc : 0 ≤ c) (he : 0 ≤ e) (h : ∀ b, Pr (f b) ≤ c * (e + Pr (g b))) :
    Pr (sample l >>= f) ≤ c * (e + Pr (sample l >>= g)) := by
  have m (f : β → P Prop) : law (sample l >>= f) (fun _ => none) True = mean l fun b => law (f b) (fun _ => none) True := PMF.bind_apply ..
  have t (x : P Prop) : law x (fun _ => none) True = .ofReal (Pr x) := (ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)).symm
  have pos (x : P Prop) : 0 ≤ Pr x := ENNReal.toReal_nonneg
  refine (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc (add_nonneg he (pos _)))).1 ?_
  rw [ENNReal.ofReal_mul hc, ENNReal.ofReal_add he (pos _), ← t, ← t, m, m, ← mean_const l (.ofReal e), ← mean_add, ← mean_mul]
  refine mean_mono _ fun b _ => ?_
  rw [t, t, ← ENNReal.ofReal_add he (pos _), ← ENNReal.ofReal_mul hc]
  exact ENNReal.ofReal_le_ofReal (h b)

theorem pr_nonneg (x : P Prop) : 0 ≤ Pr x := ENNReal.toReal_nonneg
/-- The hash as a random oracle. -/
theorem pr_random (x : P Prop) : (Env.random fun _ : Bytes => unif Out).Pr x = Pr x := by
  rw [Env.Pr, Pr, Env.law_random, law_eq_lazy]
/-- The sums of the five steps. -/
theorem chain {x₀ x₁ x₂ x₃ x₄ x₅ k a b : ℝ} (hk : 1 ≤ k) (ha : 0 ≤ a) (e₁ : x₀ ≤ x₁ + a) (e₂ : x₁ ≤ x₂) (e₃ : x₂ ≤ k * x₃) (e₄ : x₃ ≤ x₄ + b)
    (e₅ : x₄ ≤ x₅) : x₀ ≤ k * (a + b + x₅) := by
  have s : k * x₃ ≤ k * (x₅ + b) := mul_le_mul_of_nonneg_left (by linarith) (zero_le_one.trans hk)
  have t : a ≤ k * a := le_mul_of_one_le_left ha hk
  linarith

variable {p : Profile} {X : Firm p} (C C' : Finset p.Party) (Q : ℕ) (ν : Shares → PMF Pair)
/-- The game under one key. -/
def under (key : Key) (A : X.Player (Bytes × Sig)) : P Prop := do
  let r ← closed ν (played C C' Q key A); forged key r.2.2.1.desk.book r.1
theorem game_eq (A : KeyShown → X.Player (Bytes × Sig)) : Firm.game C C' Q ν A =
    sample (ideal Stock.key) >>= fun key => sample (maskedKey key.2) >>= fun w => under C C' Q ν key (A w) := rfl
theorem under_feigning (key : Key) (A : KeyShown → X.Player (Bytes × Sig)) :
    under C C' Q ν key (feigning A) = sample feigned >>= fun w => under C C' Q ν key (A w) := by
  simp only [under, closed, Firm.played, serve_feigning, aside_sample, LawfulMonad.bind_assoc]
theorem ideal_eq (B : Adversary p (Bytes × Sig)) : MoulinTables.game C C' Q B =
    sample (ideal Stock.key) >>= fun key => (around C C' Q B).serve (keeper key) {} >>= fun r => forged key r.1.2 r.1.1 := rfl
/-- The masked values of key generation cost their factor. -/
theorem shown (hr : KeyRatio) (A : KeyShown → X.Player (Bytes × Sig)) :
    Pr (Firm.game C C' Q ν A) ≤ 1.0018 * Pr (sample (ideal Stock.key) >>= fun key => under C C' Q ν key (feigning A)) := by
  refine Below.pr (by norm_num) ?_
  rw [game_eq, ← mul_one (ENNReal.ofReal 1.0018)]
  simp only [under_feigning]
  exact below_shown hr fun key w => .of_same (.refl _)
theorem feigning_calls {A : KeyShown → X.Player (Bytes × Sig)} {h h' m : ℕ} (c : ∀ w, (A w).Calls h h' m) :
    Player.Calls (X := X) (feigning A) h h' m :=
  ⟨calls_feigning fun w => (c w).1, calls_feigning fun w => (c w).2.1, calls_feigning fun w => (c w).2.2⟩
theorem error_nonneg {ε : ℝ} (fine : X.Fine C C' ε) : 0 ≤ ε := le_trans (by positivity) fine.ok.rings.large.1
attribute [local irreducible] Pr Law.Calls

/-- The five steps in a row, with the factor for the masked values of key generation. -/
theorem reduces (a : AheadStep) (b : AfterStep) (n : NoiseStep) (l : LowerStep) (r : BareStep) (hr : KeyRatio) : Reduces := by
  intro p X C C' Q ε ν μ F A h h' m fine un one calls
  have c₀ := feigning_calls calls
  have pos := error_nonneg C C' fine
  have big : 1 ≤ F ^ (Q * p.N) := one_le_pow₀ one
  have step (key : Key) : Pr (under C C' Q ν key (feigning A)) ≤ F ^ (Q * p.N) * ((3 * h' + 34 * m) * ε +
      Pr ((around C C' Q (reduce C C' Q ν μ A)).serve (keeper key) {} >>= fun r => forged key r.1.2 r.1.1)) ∧
      (reduce C C' Q ν μ A).Calls (h + 1088 * m) (66 * m) := by
    obtain ⟨e₁, c₁⟩ := a p X C C' Q ε ν key _ (feigning A) (fun y W _ => forged key W.desk.book y) (.random fun _ => unif Out) h h' m fine c₀
    obtain ⟨e₂, c₂⟩ := b p X C C' Q ε ν key _ _ (fun y W _ => forged key W.desk.book y) (.random fun _ => unif Out) h h' m fine c₁
    obtain ⟨e₃, c₃⟩ := n p X C C' Q ν μ F key (after C C' (ahead C C' ν (feigning A))) un
    obtain ⟨e₄, c₄, c₄'⟩ := l p X C C' Q ε key _ _ _ _ fine (c₃ _ _ _ c₂)
    obtain ⟨e₅, c₅⟩ := r p C C' Q key (lower C C' Q (moving μ (after C C' (ahead C C' ν (feigning A))))) fine.ok.profile fine.sub fine.card.le
    refine ⟨?_, ?_⟩
    · simp only [pr_random] at e₁ e₂
      have e := chain big (mul_nonneg (Nat.cast_nonneg h') pos) e₁ e₂ e₃ e₄ e₅
      rwa [show (h' : ℝ) * ε + 2 * (h' + 17 * m : ℕ) * ε = (3 * h' + 34 * m) * ε by push_cast; ring] at e
    · rw [← mul_assoc] at c₄ c₄'
      exact c₅ _ _ c₄ c₄'
  refine ⟨(shown C C' Q ν hr A).trans ?_, (step default).2⟩
  rw [mul_assoc, ideal_eq]
  exact mul_le_mul_of_nonneg_left (pr_draw _ (zero_le_one.trans big) (by positivity) fun key => (step key).1) (by norm_num)
/-- The bound on the ideal steps, read at the reduction. -/
theorem unforgeable (r : Reduces) (u : MoulinTables.Unforgeable) : Unforgeable := by
  intro p X C C' Q ε ν μ F A h h' m fine un one hQ calls
  obtain ⟨e, c⟩ := r p X C C' Q ε ν μ F A h h' m fine un one calls
  have := u p C C' Q _ _ _ fine.ok.profile fine.sub fine.card.le hQ c
  refine e.trans (mul_le_mul_of_nonneg_left ?_ (by have := zero_le_one.trans one; positivity))
  linarith
/-- The same in numbers, for noise from fitting chains. -/
theorem inNumbers (r : Reduces) (n : Noise) (u : MoulinTables.InNumbers) : InNumbers := by
  refine ⟨fun p X d C C' Q ε a A h h' m fine fit dev hQ calls => ?_, ?_, ?_⟩
  · have wide := devs_ge fine.ok.profile
    have un : Under 17 p.dev (drawn 17 d) (roundings 17) _ := dev ▸ n .three d fit (dev ▸ wide.1) (dev ▸ wide.2)
    have one : 1 ≤ Real.exp (bits 88.4) := Real.one_le_exp (Real.rpow_pos_of_pos two_pos _).le
    obtain ⟨e, c⟩ := r p X C C' Q ε _ _ _ A h h' m fine un one calls
    have pos := error_nonneg C C' fine
    have := u p C C' Q _ _ _ a fine.ok.profile fine.sub fine.card.le hQ c
    exact Sampled.join_le hQ e (add_nonneg (by positivity) (pr_nonneg _)) (by linarith)
  · have e : bits 126 = 2 ^ 130 * bits 256 := by
      rw [bits, bits, show (2 : ℝ) ^ 130 = 2 ^ (130 : ℝ) by norm_num, ← Real.rpow_add two_pos]; norm_num
    rw [e]
    exact mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_pos_of_pos two_pos _).le
  · have b : bits 23.4 ≤ 1 / 2 ^ 23 := by
      rw [bits, show (1 : ℝ) / 2 ^ 23 = 2 ^ (-23 : ℝ) by rw [Real.rpow_neg two_pos.le]; norm_num]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
    have b0 : 0 ≤ bits 23.4 := (Real.rpow_pos_of_pos two_pos _).le
    have x : Real.exp (((25 : ℕ) : ℝ) * bits 23.4) ≤ 1 / (1 - ((25 : ℕ) : ℝ) * bits 23.4) :=
      Real.exp_bound_div_one_sub_of_interval (by positivity) (by push_cast; linarith)
    unfold factors
    refine (mul_le_mul_of_nonneg_left (x.trans (one_div_le_one_div_of_le (show (0 : ℝ) < 1 - 25 / 2 ^ 23 by norm_num) ?_)) (by norm_num)).trans (by norm_num)
    push_cast; linarith
/-- The bound of Frazil on the ideal steps. -/
theorem base : MoulinTables.Unforgeable :=
  MoulinTables.unforgeable_of tableBounds shifts (MoulinTables.verdict coinTail knownErrors) knownErrors
end Joins

theorem reduces_of (a : AheadStep) (b : AfterStep) (n : NoiseStep) (l : LowerStep) (r : BareStep) : Reduces :=
  Joins.reduces a b n l r MoulinTables.keyRatio
theorem unforgeable_of (a : AheadStep) (b : AfterStep) (n : NoiseStep) (l : LowerStep) (r : BareStep) : Unforgeable :=
  Joins.unforgeable (reduces_of a b n l r) Joins.base
theorem inNumbers_of (a : AheadStep) (b : AfterStep) (n : NoiseStep) (l : LowerStep) (r : BareStep) : InNumbers :=
  Joins.inNumbers (reduces_of a b n l r) chainNoise (MoulinTables.inNumbers Joins.base)

end RobustTables
