import ExactSeeds.Statement.Carried
import ExactSeeds.Proof.DetachHop
import ExactSeeds.Proof.GuessLaw
/-! # The distribution of an honest run that carries kept parts

One attempt costs the chance of an overflow on a stock pass, and `2 ε_k` for a fresh kept part in place of its own. The run
goes on with the chance `1 - p` that the stock pass fails, so the costs sum to their value at one attempt over `p`. -/
noncomputable section
namespace ExactSeeds.Proof.Detach
open Classical Online
open Common hiding law
open LowerBounds.Exact (law Plain fixedHash law_bind law_pure law_sample cAt)
open scoped ENNReal
variable (H : Bytes → Out) (S : Setting) (A : Mat) (s : Pair) (mu : Bytes) (nm : Vec 6 ℤ) (φ : Option Sig → ℝ≥0∞)

/-- The attempt hands on its kept part, as read off the view. -/
def Hands (v : View) : Prop := S.carry ∧ ¬ S.σ.low.Clear (leakOf v (scale (cAt H mu fun i => (v i).1) s.2))
/-- The mean of a test on the result of a run. -/
def runMean (n : ℕ) (old : Option (Vec 3 ℤ)) : ℝ≥0∞ := mean (law (signing (fixedHash H) S A s mu nm n old)) φ
/-- The same, once the nonce of the first attempt is drawn. -/
def onDraw (n : ℕ) (y : Vec 5 ℤ) : ℝ≥0∞ := mean (unif Gate) fun m =>
  mean (law (honest (fixedHash H) S.σ S.B A s mu y fun i => (m i).val + nm i)) fun o =>
    o.elim (runMean H S A s mu nm φ n (if Hands H S s mu (viewOf A y) then some (keptOf y) else none)) fun σ => φ (some σ)

theorem runMean_succ (n : ℕ) (old : Option (Vec 3 ℤ)) : runMean H S A s mu nm φ (n + 1) old =
    mean (old.elim (nonce 3) .pure) fun k => mean (nonce 2) fun f => onDraw H S A s mu nm φ n (join k f) := by
  have e : law (old.elim (sample (nonce 3)) pure : Plain _) = old.elim (nonce 3) .pure := by
    cases old; exacts [law_sample _, law_pure _]
  simp only [runMean, signing, law_bind, mean_bind, e, law_sample, challengeOf_fixed, law_pure, mean_pure, onDraw, Hands,
    leakOf_lowView, keptOf_join]
  refine congrArg _ (funext fun k => congrArg _ (funext fun f => congrArg _ (funext fun m => congrArg _ (funext fun o => ?_))))
  cases o
  · have e (w : Vec 6 Fq) : (fun i => (lowView w i).1) = tops w := rfl
    simp only [Option.elim_none, cAt, LowerBounds.Exact.ctAt, e]
  · exact (congrArg (mean · φ) (law_pure _)).trans (mean_pure _ _)
/-- A kept part that is drawn afresh is as good as none. -/
theorem mean_runMean (n : ℕ) : mean (nonce 3) (fun k => runMean H S A s mu nm φ n (some k)) = runMean H S A s mu nm φ n none := by
  cases n
  · exact mean_const _ (runMean H S A s mu nm φ 0 none)
  · simp only [runMean_succ, Option.elim, mean_pure]

/-- The release on the nonce `y`. -/
def released (y : Vec 5 ℤ) : Option Sig :=
  if S.σ.Over (leakW (A.app (modq y)) 0) (leakY y 0) then none else passValue H A s mu y
variable {s nm} (k1 : size s.1 ≤ 4) (k2 : size s.2 ≤ 4) (hn : ∀ k, 0 ≤ nm k ∧ nm k ≤ S.f * 1023)
include k1 k2 hn
theorem honest_eq {y : Vec 5 ℤ} (hy : y ∈ (nonce 5).support) (m : Gate) :
    honest (fixedHash H) S.σ S.B A s mu y (fun i => (m i).val + nm i) = pure (released H S A s mu y) := by
  rw [exact H S.σ S.B A s mu y _ k1 k2 (nonce_range hy) fun k => by
    have := hn k; have := (m k).2; simp only [Setting.B]; push_cast; omega, pass_value, released]
  split_ifs <;> rfl
theorem released_none {y : Vec 5 ℤ} (hy : y ∈ (nonce 5).support) (h : Hands H S s mu (viewOf A y)) :
    released H S A s mu y = none := by
  by_contra c
  exact h.2 ((leakOf_lowView _ _).symm ▸ (honest_clear H A s mu (honest_eq H S A mu k1 k2 hn hy 0) c).1)

/-- One attempt, with a fresh kept part for the next in place of its own. -/
theorem runMean_le (h1 : ∀ o, φ o ≤ 1) (n : ℕ) : runMean H S A s mu nm φ (n + 1) none ≤
    (mean (nonce 5) fun y => (released H S A s mu y).elim (runMean H S A s mu nm φ n none) fun σ => φ (some σ)) +
      .ofReal (if S.carry then 2 * kept A else 0) := by
  let rest (y : Vec 5 ℤ) := (released H S A s mu y).elim (runMean H S A s mu nm φ n none) fun σ => φ (some σ)
  let F (ρ : Hand) (y : Vec 5 ℤ) :=
    if Hands H S s mu (viewOf A y) then mean (ρ y) fun k => runMean H S A s mu nm φ n (some k) else rest y
  have e1 : runMean H S A s mu nm φ (n + 1) none = mean (nonce 5) (F trueHand) := by
    rw [runMean_succ, Option.elim_none, ← mean_nonce_join]
    refine mean_congr _ fun y hy => ?_
    simp only [onDraw, honest_eq H S A mu k1 k2 hn hy, law_pure, mean_pure, mean_const, F, rest]
    split_ifs with h
    · rw [released_none H S A mu k1 k2 hn hy h]; rfl
    · rfl
  have e2 : mean (nonce 5) (F freshHand) = mean (nonce 5) rest := mean_congr _ fun y hy => by
    simp only [F, rest, mean_runMean]
    split_ifs with h
    · rw [released_none H S A mu k1 k2 hn hy h]; rfl
    · rfl
  rw [e1]
  split_ifs with hc
  · have sp : Splits (viewOf A) F := ⟨fun y => if Hands H S s mu (viewOf A y) then 0 else rest y,
      fun v k => if Hands H S s mu v then runMean H S A s mu nm φ n (some k) else 0,
      fun v k => by dsimp only; split_ifs; exacts [mean_le_one _ h1, zero_le], fun ρ y => by
        simp only [F]; split_ifs
        · rw [zero_add]
        · rw [mean_const, add_zero]⟩
    have := sp.le (nonce 5) keptOf (nonce 3) ((unif (Vec 6 Fq)).map lowView)
    rwa [excess_kept, e2, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two] at this
  · exact le_self_add.trans' (mean_congr _ fun y _ => if_neg fun h => hc h.1).le

omit hn in
/-- A stock pass signs and a part overflows with a small chance. -/
theorem mean_dropped : (mean (nonce 5) fun y => ind (S.σ.Over (leakW (A.app (modq y)) 0) (leakY y 0) ∧
    passValue H A s mu y ≠ none)) ≤ .ofReal (0.195356 * S.σ.delta + wide S.B A) := by
  refine le_trans ?_ (real_over middleLow middleNonce (eW := fun a => scale (cAt H mu a) s.2)
    (eY := fun a => scale (cAt H mu a) s.1) (fun a => Regularity.abs_scale_key _ k2) (fun a => Regularity.abs_scale_key _ k1)
    S.σ S.B A)
  rw [mean_realDraw]
  refine mean_ind_mono _ fun y hy ⟨b, c⟩ => ?_
  obtain ⟨pw, py⟩ := pass_clear H A s mu exact k1 k2 (nonce_range hy) c
  exact ⟨pw, py, (over_shift _ _ _ _ _ _ _).1 b⟩

/-- The costs of all attempts, scaled by the chance `p` that a stock pass signs. -/
theorem run_le (h1 : ∀ o, φ o ≤ 1) {p b : ℝ≥0∞} (hp : p = mean (nonce 5) fun y => ind (passValue H A s mu y ≠ none))
    (hb : b = .ofReal (0.195356 * S.σ.delta + wide S.B A) + .ofReal (if S.carry then 2 * kept A else 0)) (n : ℕ) :
    p * runMean H S A s mu nm φ n none ≤ p * mean (law (firstSome (Stock.attempt (fixedHash H) 55 A s mu) n)) φ + b := by
  induction n with
  | zero => exact le_self_add
  | succ n ih =>
    set T := mean (law (firstSome (Stock.attempt (fixedHash H) 55 A s mu) n)) φ
    have eT : mean (law (firstSome (Stock.attempt (fixedHash H) 55 A s mu) (n + 1))) φ =
        mean (nonce 5) fun y => (passValue H A s mu y).elim T fun σ => φ (some σ) := by
      rw [firstSome, law_bind, law_stock H A s mu split, mean_bind, mean_map]
      refine congrArg _ (funext fun y => ?_)
      cases passValue H A s mu y
      · rfl
      · exact (congrArg (mean · φ) (law_pure _)).trans (mean_pure _ _)
    have point (y : Vec 5 ℤ) : p * ((released H S A s mu y).elim (runMean H S A s mu nm φ n none) fun σ => φ (some σ)) ≤
        p * ((passValue H A s mu y).elim T fun σ => φ (some σ)) + ind (¬ passValue H A s mu y ≠ none) * b +
          p * ind (S.σ.Over (leakW (A.app (modq y)) 0) (leakY y 0) ∧ passValue H A s mu y ≠ none) := by
      rw [released]
      rcases passValue H A s mu y with _ | σ
      · rw [ite_self, ind_pos (not_not.2 rfl), one_mul]; exact ih.trans le_self_add
      · split_ifs with o
        · rw [ind_pos (And.intro o (Option.some_ne_none σ))]
          exact (mul_le_mul_right (mean_le_one (law _) h1) p).trans le_add_self
        · exact le_self_add.trans le_self_add
    have sum := mean_ind_add_not (nonce 5) fun y => passValue H A s mu y ≠ none
    refine (mul_le_mul_right (runMean_le H S A mu φ k1 k2 hn h1 n) p).trans ?_
    rw [mul_add, ← mean_mul]
    refine (add_le_add_left (mean_mono _ fun y _ => point y) _).trans ?_
    rw [mean_add, mean_add, mean_mul, mean_mul, mean_mul_const, ← eT, add_assoc, add_assoc, ← mul_add]
    refine add_le_add_right ((add_le_add_right (mul_le_mul_right (add_le_add_left (mean_dropped H S A mu k1 k2) _) p) _).trans_eq ?_) _
    rw [← hb, ← add_mul, add_comm, hp, sum, one_mul]
end ExactSeeds.Proof.Detach

namespace ExactSeeds.Proof
open Online Detach
open Common hiding law
open LowerBounds.Exact (law fixedHash)
open scoped ENNReal
/-- **The distribution, with carried parts.** -/
theorem carried : Carried := by
  intro H S A s mu nm n k1 k2 hn
  dsimp only
  have hp : (law (Stock.attempt (fixedHash H) 55 A s mu)).toOuterMeasure {x | x ≠ none} =
      mean (nonce 5) fun y => ind (passValue H A s mu y ≠ none) := by rw [← mean_ind, law_stock H A s mu split, mean_map]
  have b1 : 0 ≤ 0.195356 * S.σ.delta + wide S.B A := add_nonneg (mul_nonneg (by norm_num) (overDelta_nonneg _)) (wide_nonneg _ _)
  have b2 : 0 ≤ if S.carry then 2 * kept A else 0 := by
    split_ifs; exacts [mul_nonneg zero_le_two (statDist_nonneg _ _), le_rfl]
  have := run_le H S A mu (fun o => ind (o ∈ {x | law (firstSome (Stock.attempt (fixedHash H) 55 A s mu) n) x <
    law (signing (fixedHash H) S A s mu nm n none) x})) k1 k2 hn (fun _ => ind_le_one _) hp rfl n
  rw [runMean, mean_ind_set, mean_ind_set, event_eq_add_excess, mul_add,
    ENNReal.add_le_add_iff_left (ENNReal.mul_ne_top (event_ne_top _ _) (event_ne_top _ _)), ← ENNReal.ofReal_add b1 b2] at this
  rw [statDist_eq_excess, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_le_of_le_ofReal (add_nonneg b1 b2) this
end ExactSeeds.Proof
