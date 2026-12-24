import Glaze.Anchor.Proof.Shifts
import Common.Tools.GaussTail

/-! # Witnesses and controls for the lemma on shifts -/

noncomputable section

namespace Glaze.Anchor.Witness

open Common Finset Real
open scoped Classical ENNReal

theorem pr_masks (keep : Bool) (G : Game) :
    (masks keep).Pr G = (mean (lawWith (reply keep) G ()) fun r => ind r.1).toReal := by
  rw [Env.Pr, law_masks, ← mean_ind_true, mean_map]

/-- The game makes `n` calls and returns `E`. -/
def idle (x : Ask) (E : Prop) : ℕ → Game
  | 0 => .ret E
  | n + 1 => .ask x fun _ => idle x E n

theorem mean_idle (keep : Bool) (x : Ask) (E : Prop) (n : ℕ) :
    mean (lawWith (reply keep) (idle x E n) ()) (fun r => ind r.1) = ind E := by
  induction n with
  | zero => exact mean_pure _ _
  | succ n ih => rw [idle, lawWith_ask, mean_bind]; simp only [ih, mean_const]

theorem idle_all (x : Ask) (E : Prop) (n : ℕ) : ∀ m, Law.Calls (fun _ => true) (idle x E n) m ↔ n ≤ m := by
  induction n with
  | zero => exact fun m => ⟨fun _ => m.zero_le, fun _ => trivial⟩
  | succ n ih => intro m; simp only [idle, Law.Calls, ih, Bool.toNat_true, forall_const]; omega

theorem idle_none {o : Ask → Bool} {x : Ask} (h : o x = false) (E : Prop) (n : ℕ) : Law.Calls o (idle x E n) 0 := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨by simp [h], fun _ => by simpa using ih⟩

/-- A request of 48 places at the width `ς`, with the shift `t` at each place. -/
abbrev wide (ς : ℝ) (t : ℤ) : Ask := ⟨48, fun _ => ς, fun _ => t, 0⟩

/-- The game makes one call with shifts of `2^20`, and then `n` more whose shifts take the sign of the first place of the first
answer. The event is that this place is positive. -/
def many (n : ℕ) (ς : ℝ) : Game := .ask (wide ς (2 ^ 20)) fun r =>
  idle (wide ς (if 0 < r (0 : Fin 48) then 2 ^ 20 else -2 ^ 20)) (0 < r (0 : Fin 48)) n

theorem pr_many (keep : Bool) (n : ℕ) (ς : ℝ) :
    (masks keep).Pr (many n ς) = (mean (gauss ς) fun g => ind (0 < g + if keep then 2 ^ 20 else 0)).toReal := by
  rw [pr_masks, many, lawWith_ask, mean_bind, reply, mean_map,
    ← Gauss.mean_each_coord (m := 48) (fun _ => gauss ς) 0 fun g => ind (0 < g + if keep then 2 ^ 20 else 0)]
  simp only [mean_idle]
  congr 2
  funext g
  cases keep <;> simp

theorem exp_small : exp (-98) ≤ 1 / 2 ^ 98 := by
  rw [exp_neg, one_div]
  refine inv_anti₀ (by positivity) ?_
  rw [show exp 98 = exp 1 ^ 98 by rw [← exp_nat_mul]; norm_num]
  exact pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp (1 : ℝ)]) 98

theorem theta_le {ς : ℝ} (h : 1 ≤ ς) : Gauss.theta ς 0 ≤ 6 * ς := by
  have d := (Gauss.delta_lt_one (a := 1) le_rfl).le
  have t := (Gauss.theta_mem (a := 1) one_pos h 0).2
  have s : √(2 * π) ≤ 3 := by rw [sqrt_le_iff]; constructor <;> nlinarith [pi_lt_four]
  have := mul_le_mul (add_le_add_right d 1) (mul_le_mul_of_nonneg_left s (by linarith : 0 ≤ ς)) (by positivity) (by norm_num)
  linarith

/-- Witness: for each `n`, so also for `n + 1 = 2^64`, a game with just `n + 1` calls meets the premises at the width `2^67.2`
and the shifts of an anchor of 69 samples, and the bound fails for it at `V = 0`. Its later shifts read the first answer, and
its event reads no later answer. -/
theorem shifts_met (n : ℕ) : let G := many n (2 ^ (67.2 : ℝ))
    (∀ q, Law.Calls (fun _ => true) G q ↔ n + 1 ≤ q) ∧
      Law.Calls (fun x => ¬ x.Fits (2 ^ (67.2 : ℝ)) (shiftBound 69)) G 0 ∧ ¬ Dropped G 0 := by
  have w : (1 : ℝ) ≤ 2 ^ (67.2 : ℝ) := one_le_rpow one_le_two (by norm_num)
  have w' : (2 : ℝ) ^ (67.2 : ℝ) ≤ 2 ^ 68 := by
    rw [← rpow_natCast]; exact rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
  generalize (2 : ℝ) ^ (67.2 : ℝ) = ς at w w'
  have no (t : ℤ) (ht : (t : ℝ) ^ 2 = 2 ^ 40) : decide (¬ (wide ς t).Fits ς (shiftBound 69)) = false := by
    refine decide_eq_false (not_not.2 ⟨fun _ => le_rfl, ?_⟩)
    rw [shiftBound_eq, sqrt_le_left (by norm_num)]
    simp only [ht]
    norm_num
  refine ⟨fun q => ?_, ⟨(congrArg Bool.toNat (no _ (by norm_num))).le, fun r => ?_⟩, fun h => ?_⟩
  · simp only [many, Law.Calls, idle_all, Bool.toNat_true, forall_const]
    omega
  · rw [Nat.zero_sub]
    exact idle_none (no _ (by split_ifs <;> norm_num)) _ n
  have h := h true
  simp only [pr_many, Bool.not_true, if_true, Bool.false_eq_true, if_false, add_zero, sqrt_zero, mul_zero, zero_div, exp_zero,
    one_mul] at h
  have up : mean (gauss ς) (fun g => ind (0 < g)) + gauss ς 0 0 ≤ mean (gauss ς) fun g => ind (0 < g + 2 ^ 20) := by
    rw [← mean_ind_eq, ← mean_add]
    refine mean_mono _ fun g _ => ?_
    rcases lt_trichotomy g 0 with c | rfl | c
    · rw [ind_neg (not_lt.2 c.le), ind_neg c.ne, add_zero]; exact zero_le
    · simp
    · rw [ind_pos c, ind_neg c.ne', add_zero, ind_pos (by omega)]
  have up' := ENNReal.toReal_mono (mean_ind_ne_top _ _) up
  rw [ENNReal.toReal_add (mean_ind_ne_top _ _) (PMF.apply_ne_top _ _), Gauss.gauss_apply_real (by linarith)] at up'
  have low : 1 / (6 * 2 ^ 68) ≤ Gauss.rho ς (((0 : ℤ) : ℝ) - 0) / Gauss.theta ς 0 := by
    rw [show Gauss.rho ς (((0 : ℤ) : ℝ) - 0) = 1 by simp [Gauss.rho]]
    exact one_div_le_one_div_of_le (Gauss.theta_pos (by linarith) 0) ((theta_le w).trans (by linarith))
  have := exp_small
  norm_num at low this up' h
  linarith

/-- A request of one place at the width `ς`, with the shift `t`. -/
abbrev one (ς : ℝ) (t : ℤ) : Ask := ⟨1, fun _ => ς, fun _ => t, 0⟩

/-- The game that makes this request and tests the answer. -/
def once (ς : ℝ) (t : ℤ) (E : ℤ → Prop) : Game := .ask (one ς t) fun r => .ret (E (r (0 : Fin 1)))

theorem pr_once (keep : Bool) (ς : ℝ) (t : ℤ) (E : ℤ → Prop) :
    (masks keep).Pr (once ς t E) = (mean (gauss ς) fun g => ind (E (g + if keep then t else 0))).toReal := by
  rw [pr_masks, once, lawWith_ask, mean_bind, reply, mean_map,
    ← Gauss.mean_each_coord (m := 1) (fun _ => gauss ς) 0 fun g => ind (E (g + if keep then t else 0))]
  congr 2
  funext g
  cases keep <;> simp [lawWith_ret, one]

/-- Control: at each width `ς`, one call with a shift of `100 ς` or more breaks the bound at each `V ≤ 1`. -/
theorem long_shift (ς : ℝ) (hς : 0 < ς) (t : ℤ) (ht : 100 * ς ≤ t) :
    ∃ G : Game, Law.Calls (fun _ => true) G 1 ∧ Law.Calls (fun x => ¬ x.Fits ς t) G 0 ∧ ∀ V ≤ 1, ¬ Dropped G V := by
  have t0 : (0 : ℝ) ≤ t := by linarith
  refine ⟨once ς t (t ≤ 2 * ·), ⟨le_rfl, fun _ => trivial⟩, ⟨?_, fun _ => trivial⟩, fun V hV h => ?_⟩
  · have : (one ς t).Fits ς t := ⟨fun _ => le_rfl, by simp [one, sqrt_sq t0]⟩
    simp [this]
  have tail := Gauss.tail_abs hς.ne' (T := 50 * ς) (by positivity)
  rw [show -(50 * ς) ^ 2 / (2 * ς ^ 2) = -1250 by field_simp; norm_num] at tail
  have low : (masks false).Pr (once ς t (t ≤ 2 * ·)) ≤ 2 * exp (-1250) := by
    rw [pr_once]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (le_trans (mean_ind_mono _ fun g _ hg => ?_) tail)
    have : (t : ℝ) ≤ 2 * g := by simpa using (Int.cast_le (R := ℝ)).2 hg
    exact le_abs.2 (.inl (by linarith))
  have high : 1 ≤ (masks true).Pr (once ς t (t ≤ 2 * ·)) + 2 * exp (-1250) := by
    rw [pr_once]
    refine le_trans (le_of_eq ENNReal.toReal_one.symm) (toReal_le_add_ofReal (mean_ind_ne_top _ _) (by positivity) ?_)
    refine (mean_ind_add_not (gauss ς) _).ge.trans (add_le_add le_rfl (le_trans (mean_ind_mono _ fun g _ hg => ?_) tail))
    have : 2 * ((g : ℝ) + t) < t := by simpa using (Int.cast_lt (R := ℝ)).2 (not_le.1 hg)
    exact le_abs.2 (.inr (by linarith))
  have k : exp (14 * √V + V / 2) ≤ exp 15 := exp_le_exp.2 (by linarith [sqrt_le_one.2 hV])
  have small : exp (-98) < 1 / 5 := by
    rw [exp_neg, inv_lt_comm₀ (exp_pos _) (by norm_num)]
    linarith [add_one_le_exp (98 : ℝ)]
  have a : exp 15 * exp (-1250) ≤ exp (-98) := by rw [← exp_add]; exact exp_le_exp.2 (by norm_num)
  have b : exp (-1250) ≤ exp (-98) := exp_le_exp.2 (by norm_num)
  have c := (h true).trans (add_le_add_left (mul_le_mul k low (Env.pr_nonneg _ _) (exp_pos _).le) _)
  linarith

/-- Each of `n` calls has the width 1 and the shift 1. The event is that all answers are 1. -/
def allOne : ℕ → Game
  | 0 => .ret True
  | n + 1 => .ask (one 1 1) fun r => if r (0 : Fin 1) = 1 then allOne n else .ret False

theorem mean_all (keep : Bool) (n : ℕ) :
    mean (lawWith (reply keep) (allOne n) ()) (fun r => ind r.1) = gauss 1 0 (if keep then 0 else 1) ^ n := by
  induction n with
  | zero => rw [allOne, lawWith_ret, mean_pure]; simp [ind]
  | succ n ih =>
    have k : ∀ r : (one 1 1).Reply × Unit, mean (lawWith (reply keep) (if r.1 (0 : Fin 1) = 1 then allOne n else .ret False) r.2)
        (fun r => ind r.1) = ind (r.1 (0 : Fin 1) = 1) * gauss 1 0 (if keep then 0 else 1) ^ n := fun r => by
      split_ifs with h
      all_goals first | (rw [ih]; simp [ind, *]) | (rw [lawWith_ret, mean_pure]; simp [ind, *])
    rw [allOne, lawWith_ask, mean_bind]
    simp only [k]
    rw [mean_mul_const, pow_succ', reply, mean_map]
    congr 1
    rw [← mean_ind_eq (gauss 1 0) (if keep then 0 else 1),
      ← Gauss.mean_each_coord (m := 1) (fun _ => gauss 1) 0 fun g => ind (g = if keep then 0 else 1)]
    congr 1; funext g
    cases keep <;> simp [one]

theorem all_calls (n : ℕ) : Law.Calls (fun _ => true) (allOne n) n ∧ Law.Calls (fun x => ¬ x.Fits 1 1) (allOne n) 0 := by
  have f : (one 1 1).Fits 1 1 := ⟨fun _ => le_rfl, by simp [one]⟩
  induction n with
  | zero => exact ⟨trivial, trivial⟩
  | succ n ih =>
    refine ⟨⟨by simp, fun r => ?_⟩, ⟨by simp [f], fun r => ?_⟩⟩ <;> beta_reduce <;> split_ifs
    · simpa using ih.1
    · trivial
    · simpa using ih.2
    · trivial

/-- Control: the count of calls is needed. A game with 32 calls at the width 1 and shifts of length 1 breaks the bound at
`V = s² / ς² = 1`. -/
theorem count_needed : ∃ G : Game, Law.Calls (fun _ => true) G 32 ∧ Law.Calls (fun x => ¬ x.Fits 1 1) G 0 ∧ ¬ Dropped G 1 := by
  refine ⟨allOne 32, (all_calls 32).1, (all_calls 32).2, fun h => ?_⟩
  have h := h true
  simp only [pr_masks, mean_all, ENNReal.toReal_pow, Bool.not_true, if_true, Bool.false_eq_true, if_false,
    Gauss.gauss_apply_real one_ne_zero, Gauss.rho, sqrt_one] at h
  have t0 := Gauss.theta_pos (s := 1) one_pos 0
  have i1 : (1 / 6 : ℝ) ^ 32 ≤ ((Gauss.theta 1 0)⁻¹) ^ 32 :=
    pow_le_pow_left₀ (by norm_num) (by rw [one_div]; exact inv_anti₀ t0 (by simpa using theta_le le_rfl)) 32
  simp only [div_eq_mul_inv (exp _), mul_pow, ← exp_nat_mul, ← mul_assoc, ← exp_add] at h
  norm_num at h i1
  have e1 : exp (-(3 / 2)) ≤ 1 / 2 := by
    rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
    linarith [add_one_le_exp (3 / 2 : ℝ)]
  have e2 := exp_small
  have p : 0 ≤ (Gauss.theta 1 0 ^ 32)⁻¹ := by positivity
  norm_num at e2
  nlinarith

/-- Control: no factor serves alone. For each `K` some game within the budget 1 has a chance over `K` times its chance without
the shift. -/
theorem term_needed (K : ℝ) : ∃ G : Game, Within G 1 ∧ K * (masks false).Pr G < (masks true).Pr G := by
  obtain ⟨M, hM⟩ := exists_int_gt K
  refine ⟨once 1 1 (· = M), ⟨fun _ => zero_lt_one, fun _ => by simp [Within, one]⟩, ?_⟩
  rw [pr_once, pr_once]
  simp only [Bool.false_eq_true, if_false, if_true, add_zero, ← eq_sub_iff_add_eq, mean_ind_eq]
  rw [Gauss.gauss_ratio one_ne_zero 0 (M - 1) M, ENNReal.toReal_mul, ENNReal.toReal_ofReal (exp_pos _).le]
  refine mul_lt_mul_of_pos_right ?_ (ENNReal.toReal_pos (Gauss.gauss_pos one_ne_zero _ _).ne' (PMF.apply_ne_top _ _))
  refine lt_of_lt_of_le ?_ (add_one_le_exp _)
  push_cast
  linarith

/-- The environment that draws one mask of width `ς` and adds it at all places of all calls. -/
def oneMask (ς : ℝ) (keep : Bool) : Env Ask Ask.Reply where
  σ := ℤ
  start := gauss ς
  answer x g := .pure ((fun _ => g) + (if keep then x.shift else 0) + x.rest, g)

/-- Control: if one mask serves two calls, a game that meets the premises with shifts of length 1 has the chance 1 with the
shifts and 0 without, so no factor serves beside a term under 1. -/
theorem fresh_needed (ς : ℝ) : ∃ G : Game, Law.Calls (fun _ => true) G 2 ∧ Law.Calls (fun x => ¬ x.Fits ς 1) G 0 ∧
    (oneMask ς true).Pr G = 1 ∧ (oneMask ς false).Pr G = 0 := by
  have f1 : (one ς 1).Fits ς 1 := ⟨fun _ => le_rfl, by simp [one]⟩
  have f0 : (one ς 0).Fits ς 1 := ⟨fun _ => le_rfl, by simp [one]⟩
  refine ⟨.ask (one ς 1) fun r => once ς 0 (r (0 : Fin 1) = · + 1), ⟨by simp, fun _ => ⟨by simp, fun _ => trivial⟩⟩,
    ⟨by simp [f1], fun _ => ⟨by simp [f0], fun _ => trivial⟩⟩, ?_, ?_⟩ <;>
  simp [Env.pr_eq_mean, oneMask, once, lawWith, one, ind]

/-- Witness: a game whose second width and shift read the first answer lies within the budget 2. -/
theorem widths_met : Within (.ask (one 1 1) fun r => once (|(r (0 : Fin 1) : ℝ)| + 1) (|r (0 : Fin 1)| + 1) (· = 0)) 2 := by
  refine ⟨fun _ => zero_lt_one, fun r => ⟨fun _ => by simp only [one]; positivity, fun _ => ?_⟩⟩
  have : (|(r (0 : Fin 1) : ℝ)| + 1) ^ 2 ≠ 0 := by positivity
  simp [Within, one, div_self this]
  norm_num

end Glaze.Anchor.Witness

end
