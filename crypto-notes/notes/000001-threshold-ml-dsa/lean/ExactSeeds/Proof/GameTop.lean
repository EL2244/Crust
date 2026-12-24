import ExactSeeds.Proof.GameStock
import ExactSeeds.Proof.GameTheta
import Common.Tools.Norm
/-! # The chain of games

For each seed and key, carried parts are drawn afresh, then all attempts are simulated, and the last game is the stock game
of the reduction. The loss of one seed is capped by 1 before the mean over seeds. -/
noncomputable section
namespace ExactSeeds.Proof
open Classical Finset Common Common.Regularity ExactSeeds.Online
open LowerBounds.Exact (law fixedHash Plain)
open scoped BigOperators ENNReal
namespace Last
variable (H : Bytes → Out) (e : Rho → Mat) (S : Setting)

/-- The verdict of the stock verifier. -/
def verdict (a : Rho × Mat) (s : Pair) (x : Bytes × Sig) : PMF Prop :=
  law (accepts (fixedHash H) 55 (.of a (image a.2 s)) x.1 x.2)
/-- The mean over the seed and the key. -/
def overKeys (f : Rho × Mat → Pair → ℝ≥0∞) : ℝ≥0∞ := mean (unif Rho) fun rho => mean Stock.key fun s => f (rho, e rho) s

theorem pr_keys (K : Rho × Mat → Pair → Plain Prop) :
    (World.plain H e).Pr (.draw (unif Rho) fun rho => .draw Stock.key fun s => K (rho, e rho) s) =
      (overKeys e fun a s => mean (law (K a s)) ind).toReal := by
  refine congrArg ENNReal.toReal ((mean_ind_true _).symm.trans ?_)
  show mean (law (.draw (unif Rho) fun rho => .draw Stock.key fun s => K (rho, e rho) s : Plain Prop)) ind = _
  simp only [LowerBounds.Exact.law_draw, mean_bind, overKeys]
theorem mean_last {α : Type} (p : Plain α) (v : α → Plain Prop) (c : α → Prop) :
    mean (law (p >>= fun r => v r >>= fun b => pure (b ∧ c r))) ind =
      mean (law p) fun r => mean (law (v r)) fun b => ind (b ∧ c r) := by
  simp only [LowerBounds.Exact.law_bind, LowerBounds.Exact.law_pure, mean_bind, mean_pure]

/-- The condition on the log. -/
def fresh (strong : Bool) (x : Bytes × Sig) (l : Log) : Prop :=
  if strong then (x.1, some x.2) ∉ l else x.1 ∉ l.map Prod.fst
/-- The chance that a result wins, given the log. -/
def wins (strong : Bool) (a : Rho × Mat) (s : Pair) (x : Bytes × Sig) (l : Log) : ℝ≥0∞ :=
  mean (verdict H a s x) fun b => ind (b ∧ fresh strong x l)
theorem wins_le_one (strong : Bool) (a : Rho × Mat) (s : Pair) (x : Bytes × Sig) (l : Log) : wins H strong a s x l ≤ 1 :=
  mean_ind_le_one _ _

variable (B : Forger (.plain H e))
theorem game_eq (strong : Bool) : (World.plain H e).Pr (game _ S strong B) =
    (overKeys e fun a s => value S (real (fixedHash H) S a s) (B (a, image a.2 s)) (wins H strong a s)).toReal := by
  refine (pr_keys H e fun a s => (Prog.serve (host S (fun y => call y) (real (fixedHash H) S a s)) (B (a, image a.2 s))
    ⟨[], []⟩ : Plain _) >>= fun r => accepts (fixedHash H) 55 (.of a (image a.2 s)) r.1.1 r.1.2 >>= fun b =>
      pure (b ∧ fresh strong r.1 r.2.log)).trans ?_
  simp only [mean_last]
  rfl

/-- The chance that the reduction wins its stock game, at one seed and key. -/
def stockWin (L : ℕ) (strong : Bool) (a : Rho × Mat) (s : Pair) : ℝ≥0∞ :=
  mean (stockRun H e S L a s (B (a, image a.2 s))) fun r => wins H strong a s r.1 r.2
theorem stock_eq (L : ℕ) (strong : Bool) :
    (if strong then (World.plain H e).suf65 true (L + 1) (toStock _ S L B)
      else (World.plain H e).euf65 true (L + 1) (toStock _ S L B)) = (overKeys e (stockWin H e S B L strong)).toReal := by
  have key := pr_keys H e fun a s => ((Prod.fst <$> Prog.serve (above H S L a s) (B (a, image a.2 s)) ⟨[], []⟩).serve
    (LowerBounds.Exact.stockOracle H e L a s) [] : Plain _) >>= fun r =>
      accepts (fixedHash H) 55 (.of a (image a.2 s)) r.1.1 r.1.2 >>= fun b => pure (b ∧ fresh strong r.1 r.2)
  simp only [mean_last] at key
  cases strong <;> exact key

/-- From a bound at each seed and short key to the bound on the games. -/
theorem over_keys_le {x y : Rho × Mat → Pair → ℝ≥0∞} {θ c : ℝ} {T : Mat → ℝ} (hθ : 1 ≤ θ) (hc : 0 ≤ c) (hT : ∀ A, 0 ≤ T A)
    (hx : ∀ a s, x a s ≤ 1) (hy : ∀ a s, y a s ≤ 1)
    (h : ∀ a s, size s.1 ≤ 4 → size s.2 ≤ 4 → x a s ≤ .ofReal θ * (y a s + .ofReal (T a.2) + .ofReal c)) :
    (overKeys e x).toReal ≤ θ * ((overKeys e y).toReal + (𝔼 rho, min 1 (T (e rho))) + c) := by
  have h0 : ∀ rho, 0 ≤ min 1 (T (e rho)) := fun rho => le_min zero_le_one (hT _)
  have hE : 0 ≤ 𝔼 rho, min 1 (T (e rho)) := expect_nonneg fun rho _ => h0 rho
  have hm : mean (unif Rho) (fun rho => ENNReal.ofReal (min 1 (T (e rho)))) = .ofReal (𝔼 rho, min 1 (T (e rho))) := by
    rw [mean_unif, expect_eq_sum_div_card, ENNReal.ofReal_div_of_pos (by positivity),
      ENNReal.ofReal_sum_of_nonneg fun rho _ => h0 rho, ENNReal.ofReal_natCast, card_univ]
  have hy' : overKeys e y ≠ ⊤ := mean_ne_top _ fun _ => mean_le_one _ fun _ => hy _ _
  have main : overKeys e x ≤ .ofReal θ * (overKeys e y + .ofReal (𝔼 rho, min 1 (T (e rho))) + .ofReal c) := by
    rw [← hm, overKeys, overKeys, ← mean_add, ← mean_add_const, ← mean_mul]
    refine mean_mono _ fun rho _ => ?_
    rw [← mean_add_const, ← mean_add_const, ← mean_mul]
    refine mean_mono _ fun s hs => ?_
    rcases le_total (T (e rho)) 1 with l | l
    · rw [min_eq_right l]; exact h _ s (Stock.key_short hs).1 (Stock.key_short hs).2
    · rw [min_eq_left l, ENNReal.ofReal_one]
      exact (hx _ _).trans (one_le_mul (ENNReal.one_le_ofReal.2 hθ) (le_add_self.trans le_self_add))
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2
    ⟨ENNReal.add_ne_top.2 ⟨hy', ENNReal.ofReal_ne_top⟩, ENNReal.ofReal_ne_top⟩)) main).trans (le_of_eq ?_)
  rw [ENNReal.toReal_mul, ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨hy', ENNReal.ofReal_ne_top⟩) ENNReal.ofReal_ne_top,
    ENNReal.toReal_add hy' ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (zero_le_one.trans hθ), ENNReal.toReal_ofReal hE,
    ENNReal.toReal_ofReal hc]

theorem terms_add (N : ℕ) {f k z : ℝ} (hf : 0 ≤ f) (hk : 0 ≤ k) (hz : 0 ≤ z) :
    (N : ℝ≥0∞) * .ofReal (f + z) + .ofReal (N * k) = .ofReal (N * (f + k)) + .ofReal (N * z) := by
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

/-- At one seed and short key: from the true attempts to the simulated ones. -/
theorem real_le_signed (hd : Detach) (hf : Fresh) (L N : ℕ) (a : Rho × Mat) (s : Pair) {α : Type} (P : Driver α)
    (g : α → Log → ℝ≥0∞) (k1 : size s.1 ≤ 4) (k2 : size s.2 ≤ 4) (hδ : S.σ.delta < 1) (hP : P.Starts N)
    (hg : ∀ x l, g x l ≤ 1) : value S (real (fixedHash H) S a s) P g ≤ .ofReal (S.theta ^ N) *
      (value S (signed H S L a s) P g + .ofReal (N * S.term a.2) + .ofReal (N / 2 ^ 299)) := by
  have sum : N * oneTerm S a.2 + .ofReal (N * if S.carry then 2 * kept a.2 else 0) =
      .ofReal (N * S.term a.2) + .ofReal (N / 2 ^ 299) := by
    rw [div_eq_mul_one_div (N : ℝ) (2 ^ 299)]
    exact terms_add N (add_nonneg (div_nonneg (Terms.fine_nonneg a.2) zero_le_two)
      (mul_nonneg zero_le_three (Terms.wide_nonneg S.B a.2))) (Terms.carried_nonneg S a.2) (by positivity)
  rw [ENNReal.ofReal_pow (zero_le_one.trans (Terms.one_le_theta S hδ)), add_assoc, ← sum, ← add_assoc, mul_add]
  refine (hd H S a s α P N g hP hg).trans (add_le_add (hf H S L a s α P N g k1 k2 hδ hP hg) ?_)
  exact le_mul_of_one_le_left zero_le (Terms.one_le_ofReal_theta_pow S hδ N)
end Last
open Last

/-- Unforgeability, from the step on carried parts and the step on attempts with nonces of their own. -/
theorem unforgeable_of (hd : Detach) (hf : Fresh) : Unforgeable := by
  intro H e S N L B hB hδ
  have h := over_keys_le e (θ := S.theta ^ N) (c := N / 2 ^ 299) (T := fun A => N * S.term A)
    (x := fun a s => value S (real (fixedHash H) S a s) (B (a, image a.2 s)) (wins H false a s))
    (y := stockWin H e S B L false) (one_le_pow₀ (Terms.one_le_theta S hδ)) (by positivity)
    (fun A => mul_nonneg (Nat.cast_nonneg N) (Terms.term_nonneg S A))
    (fun a s => mean_le_one _ fun _ => wins_le_one ..) (fun a s => mean_le_one _ fun _ => wins_le_one ..)
    fun a s k1 k2 => (real_le_signed H S hd hf L N a s _ _ k1 k2 hδ (hB _) (wins_le_one H false a s)).trans
      (mul_le_mul_right (add_le_add (add_le_add (value_le_euf H e S L a s _ (verdict H a s)) le_rfl) le_rfl) _)
  rw [← game_eq, ← stock_eq] at h
  exact h

/-- Strong unforgeability, from the same steps and the bound on a guess of an answer that was not released. -/
theorem strongUnforgeable_of (hd : Detach) (hf : Fresh) (hg : ∀ N, GuessAmong N) : StrongUnforgeable := by
  intro H e S N L B hB hδ
  have g0 : ∀ A, 0 ≤ ((L : ℝ) + 1) / 2 ^ 3600 + fine A / 2 + wide S.B A := fun A =>
    add_nonneg (add_nonneg (by positivity) (div_nonneg (Terms.fine_nonneg A) zero_le_two)) (Terms.wide_nonneg S.B A)
  have h := over_keys_le e (θ := S.theta ^ N) (c := N / 2 ^ 299)
    (T := fun A => N * (S.term A + ((L + 1) / 2 ^ 3600 + fine A / 2 + wide S.B A)))
    (x := fun a s => value S (real (fixedHash H) S a s) (B (a, image a.2 s)) (wins H true a s))
    (y := stockWin H e S B L true) (one_le_pow₀ (Terms.one_le_theta S hδ)) (by positivity)
    (fun A => mul_nonneg (Nat.cast_nonneg N) (add_nonneg (Terms.term_nonneg S A) (g0 A)))
    (fun a s => mean_le_one _ fun _ => wins_le_one ..) (fun a s => mean_le_one _ fun _ => wins_le_one ..)
    fun a s k1 k2 => ?_
  · rw [← game_eq, ← stock_eq] at h
    exact h
  refine (real_le_signed H S hd hf L N a s _ _ k1 k2 hδ (hB _) (wins_le_one H true a s)).trans
    (mul_le_mul_right (add_le_add ?_ le_rfl) _)
  refine (add_le_add ((value_le_suf H e S L a s _ (verdict H a s)).trans
    (add_le_add le_rfl (hg N H S L a s _ k1 k2 (hB _)))) le_rfl).trans (le_of_eq ?_)
  rw [mul_add, ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg N) (Terms.term_nonneg S a.2))
    (mul_nonneg (Nat.cast_nonneg N) (g0 a.2)), ENNReal.ofReal_mul (p := N) (q := _ + _ + wide S.B a.2) (Nat.cast_nonneg N),
    ENNReal.ofReal_natCast, add_assoc, add_comm (N * guessTerm S L a.2)]
  rfl
end ExactSeeds.Proof
