import Glaze.Anchor.Statement.Shifts
import Common.Tools.GaussShift
import Common.Tools.Hybrid
import Common.Tools.Law

/-! # Shifts under fresh masks: the Rényi sum of a run

The Rényi sum of order `a` of a whole run is at most `exp(a (a - 1) V / 2)`. An event that passes `K` times its other chance
has a chance of at most this sum over `K^(a - 1)`, and the order `1 + 14 / √V` gives `e^-98`. -/

noncomputable section

namespace Glaze.Anchor

open Common Finset Real
open scoped Classical ENNReal

/-- The squared shifts over the variances. -/
def Ask.cost (x : Ask) : ℝ := ∑ i, (x.shift i : ℝ) ^ 2 / x.width i ^ 2

theorem Ask.cost_nonneg (x : Ask) : 0 ≤ x.cost := sum_nonneg fun _ _ => by positivity

theorem Within.nonneg {G : Game} : ∀ {V : ℝ}, Within G V → 0 ≤ V := by
  induction G with
  | ret _ => exact id
  | draw p k ih => exact fun h => let ⟨b, hb⟩ := p.support_nonempty; ih b (h b hb)
  | ask x k ih => exact fun h => le_trans x.cost_nonneg (sub_nonneg.1 (ih 0 (h.2 0)))

theorem Within.mono {G : Game} : ∀ {V V' : ℝ}, Within G V → V ≤ V' → Within G V' := by
  induction G with
  | ret _ => exact le_trans
  | draw p k ih => exact fun h l b hb => ih b (h b hb) l
  | ask x k ih => exact fun h l => ⟨h.1, fun r => ih r (h.2 r) (sub_le_sub_right l _)⟩

/-- The host of `masks`. -/
def reply (keep : Bool) (x : Ask) (_ : Unit) : PMF (x.Reply × Unit) :=
  (each x.len fun i => gauss (x.width i)).map fun g => (g + (if keep then x.shift else 0) + x.rest, ())

theorem law_masks {α : Type} (keep : Bool) (G : Prog Ask Ask.Reply α) :
    (masks keep).law G = (lawWith (reply keep) G ()).map Prod.fst := PMF.pure_bind _ _

theorem reply_eq (keep : Bool) {x : Ask} (hx : ∀ i, 0 < x.width i) : reply keep x () =
    (each x.len fun i => gauss (x.width i) (((if keep then x.shift else 0) + x.rest) i : ℤ)).map (·, ()) := by
  have e := Gauss.each_gauss_map_add (fun i => (hx i).ne') (fun _ => 0) ((if keep then x.shift else 0) + x.rest)
  simp only [zero_add] at e
  rw [← e, PMF.map_comp, reply]
  exact congrArg (PMF.map · _) (funext fun g => by simp [add_assoc])

variable {a : ℝ}

theorem renyi_reply (ha : 1 < a) (keep : Bool) {x : Ask} (hx : ∀ i, 0 < x.width i) :
    renyi a (reply keep x ()) (reply (!keep) x ()) ≤ .ofReal (exp (a * (a - 1) * (x.cost / 2))) := by
  rw [reply_eq _ hx, reply_eq _ hx]
  refine (renyi_map ha ..).trans ((Gauss.renyi_each_gauss (fun i => (hx i).ne') ha _ _).trans (le_of_eq ?_))
  rw [Ask.cost, sum_div]
  congr 3
  refine sum_congr rfl fun i _ => ?_
  cases keep <;> simp <;> ring

theorem renyi_run (ha : 1 < a) (keep : Bool) {G : Game} : ∀ {V : ℝ}, Within G V →
    renyi a (lawWith (reply keep) G ()) (lawWith (reply !keep) G ()) ≤ .ofReal (exp (a * (a - 1) * (V / 2))) := by
  induction G with
  | ret _ =>
    intro V h
    rw [lawWith_ret, lawWith_ret, renyi_self ha, ENNReal.one_le_ofReal]
    exact one_le_exp (mul_nonneg (by nlinarith) (div_nonneg h zero_le_two))
  | draw p k ih => exact fun h => renyi_bind_right ha p fun b hb => ih b (h b hb)
  | ask x k ih =>
    intro V h
    rw [lawWith_ask, lawWith_ask]
    refine (renyi_bind_le_mul ha _ _ fun r _ => ih r.1 (h.2 r.1)).trans ((mul_le_mul_left (renyi_reply ha keep h.1) _).trans
      (le_of_eq ?_))
    rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, Ask.cost]
    congr 2
    ring

/-- A chance that passes `e^c` times the other is at most `r e^(-c t)`, at the order `1 + t`. -/
theorem split_bound {p p' r c t : ℝ} (ht : 0 < t) (hp : 0 ≤ p) (hp' : 0 ≤ p') (hr : 0 ≤ r)
    (h : p ≤ r ^ (1 / (1 + t)) * p' ^ (1 - 1 / (1 + t))) : p ≤ exp c * p' + r * exp (-c * t) := by
  rcases le_total p (exp c * p') with l | l
  · exact l.trans (le_add_of_nonneg_right (by positivity))
  refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
  rcases hp.eq_or_lt with rfl | h0
  · positivity
  have t1 : 0 < 1 + t := by linarith
  have h1 : p ^ (1 + t) ≤ r * p' ^ t := by
    refine (rpow_le_rpow hp h t1.le).trans (le_of_eq ?_)
    rw [mul_rpow (by positivity) (by positivity), ← rpow_mul hr, ← rpow_mul hp', one_div_mul_cancel t1.ne', rpow_one]
    congr 2
    field_simp
    ring
  have h2 : p' ^ t ≤ p ^ t * exp (-c * t) := by
    rw [exp_mul, ← mul_rpow hp (exp_pos _).le]
    refine rpow_le_rpow hp' ?_ ht.le
    rw [exp_neg, ← div_eq_mul_inv, le_div_iff₀' (exp_pos _)]
    exact l
  rw [rpow_add h0, rpow_one] at h1
  refine le_of_mul_le_mul_right (h1.trans ((mul_le_mul_of_nonneg_left h2 hr).trans (le_of_eq ?_))) (rpow_pos_of_pos h0 t)
  ring

theorem dropped_pos {G : Game} {V : ℝ} (h : Within G V) (hV : 0 < V) : Dropped G V := fun keep => by
  have s0 := sqrt_pos.2 hV
  have ht : 0 < 14 / √V := by positivity
  have ha : 1 < 1 + 14 / √V := by linarith
  have h1 := toReal_apply_le_renyi ha (exp_pos _).le ((renyi_map ha _ _ Prod.fst).trans (renyi_run ha keep h)) True
  rw [← law_masks, ← law_masks] at h1
  refine (split_bound (c := 14 * √V + V / 2) ht (Env.pr_nonneg _ _) (Env.pr_nonneg _ _) (exp_pos _).le h1).trans (le_of_eq ?_)
  rw [← exp_add]
  congr 2
  have e := sq_sqrt hV.le
  generalize √V = s at *
  subst e
  field_simp
  ring

theorem budgetClaim : BudgetClaim := fun G V h keep => by
  have c : Continuous fun v : ℝ => exp (14 * √v + v / 2) * (masks !keep).Pr G + exp (-98) := by fun_prop
  refine ge_of_tendsto ((c.tendsto V).mono_left (nhdsWithin_le_nhds (s := Set.Ioi V))) ?_
  filter_upwards [self_mem_nhdsWithin] with v hv
  exact dropped_pos (h.mono (le_of_lt hv)) (h.nonneg.trans_lt hv) keep

theorem within_of_calls {ς s : ℝ} (hς : 0 < ς) {G : Game} : ∀ {q : ℕ}, Law.Calls (fun _ => true) G q →
    Law.Calls (fun x => ¬ x.Fits ς s) G 0 → Within G (q * s ^ 2 / ς ^ 2) := by
  induction G with
  | ret _ => exact fun _ _ => by show (0 : ℝ) ≤ _; positivity
  | draw p k ih => exact fun h h' b hb => ih b (h b hb) (h' b hb)
  | ask x k ih =>
    intro q h h'
    have fit : x.Fits ς s := by simpa using h'.1
    obtain ⟨n, rfl⟩ : ∃ n, q = n + 1 := ⟨q - 1, by have := h.1; simp at this; omega⟩
    refine ⟨fun i => hς.trans_le (fit.1 i), fun r => (ih r (q := n) (h.2 r) (by simpa using h'.2 r)).mono ?_⟩
    have l : ∑ i, (x.shift i : ℝ) ^ 2 ≤ s ^ 2 := by
      rw [← sq_sqrt (sum_nonneg fun i _ => sq_nonneg (x.shift i : ℝ))]
      exact pow_le_pow_left₀ (sqrt_nonneg _) fit.2 2
    have c : ∑ i, (x.shift i : ℝ) ^ 2 / x.width i ^ 2 ≤ s ^ 2 / ς ^ 2 := by
      refine (sum_le_sum fun i _ => ?_).trans ((sum_div ..).ge.trans (div_le_div_of_nonneg_right l (sq_nonneg ς)))
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (pow_le_pow_left₀ hς.le (fit.1 i) 2)
    have e : ((n + 1 : ℕ) : ℝ) * s ^ 2 / ς ^ 2 = n * s ^ 2 / ς ^ 2 + s ^ 2 / ς ^ 2 := by push_cast; ring
    linarith

theorem shiftClaim : ShiftClaim := fun G _ _ _ hς h h' => budgetClaim G _ (within_of_calls hς h h')

theorem shiftBound_eq (m : ℕ) : shiftBound m = 6 / 5 * (256 * m) * 128 * 4.2 := by
  rw [shiftBound, noise, sqrt_mul' _ (y := 4.2 ^ 2) (by positivity), sqrt_sq (by norm_num), mul_right_comm, ← mul_assoc,
    mul_self_sqrt (by positivity)]
  ring

theorem pow_rpow (x : ℝ) (n k : ℕ) (e : x * n = k) : ((2 : ℝ) ^ x) ^ n = 2 ^ k := by
  rw [← rpow_natCast ((2 : ℝ) ^ x), ← rpow_mul zero_le_two, e, rpow_natCast]

/-- The lemma at widths from w on and shifts up to s, where 2^32 s / w is at most v. -/
theorem dropsAt {ς s c w s' v : ℝ} (hw : 0 < w) (w1 : w ≤ ς) (s0 : 0 ≤ s) (s1 : s ≤ s') (v0 : 0 ≤ v)
    (hv : 2 ^ 64 * s' ^ 2 / w ^ 2 ≤ v ^ 2) (hc : 14 * v + v ^ 2 / 2 ≤ c) : DropsAt ς s c := fun G h h' keep => by
  have l : ((2 ^ 64 : ℕ) : ℝ) * s ^ 2 / ς ^ 2 ≤ v ^ 2 := le_trans (by rw [Nat.cast_pow, Nat.cast_ofNat]; gcongr) hv
  have r := (sqrt_le_left v0).2 l
  refine (shiftClaim G _ ς s (hw.trans_le w1) h h' keep).trans (add_le_add
    (mul_le_mul_of_nonneg_right (exp_le_exp.2 (by linarith)) (Env.pr_nonneg _ _)) (le_of_lt ?_))
  rw [rpow_def_of_pos zero_lt_two, exp_lt_exp]
  linarith [log_two_lt_d9]

set_option exponentiation.threshold 1700 in
theorem shiftFigures : ShiftFigures := by
  have a := pow_rpow 23.5 2 47 (by norm_num)
  have a1 : (2 : ℝ) ^ (23.5 : ℝ) ≤ 11863284 := le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) (by rw [a]; norm_num)
  have w : 1.148 * 2 ^ 67 ≤ (2 : ℝ) ^ (67.2 : ℝ) := le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (by positivity) (by
    rw [pow_rpow 67.2 5 336 (by norm_num)]; norm_num)
  have w' : 1.028 * 2 ^ 66 ≤ (2 : ℝ) ^ (66.04 : ℝ) := le_of_pow_le_pow_left₀ (n := 25) (by norm_num) (by positivity) (by
    rw [pow_rpow 66.04 25 1651 (by norm_num)]; norm_num)
  have e : shiftBound 75 = 12386304 := by rw [shiftBound_eq]; norm_num
  refine ⟨lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_, a1.trans_lt (by rw [e]; norm_num),
    dropsAt (v := 0.000301) (by positivity) w (by positivity) a1 (by norm_num) (by norm_num) (by norm_num),
    dropsAt (v := 0.000315) (by positivity) w (by rw [e]; norm_num) e.le (by norm_num) (by norm_num) (by norm_num),
    dropsAt (v := 0.000702) (by positivity) w' (by rw [e]; norm_num) e.le (by norm_num) (by norm_num) (by norm_num)⟩
  rw [a, shiftBound_eq]
  norm_num

end Glaze.Anchor

end
