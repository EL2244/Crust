import Pingo.Bound.Proof.Size.Program
import Pingo.Coin.Proof.Ripple
import Common.Tools.Mean
/-! # Masses as polynomials

A polynomial over `ℕ` lists bounds on the masses of an integer draw. Sums of independent draws multiply these polynomials, and
a value at a large power of two holds all coefficients as digits. -/
noncomputable section
namespace Pingo.Bound.Size
open Polynomial Finset Common Pingo.Coin
open scoped ENNReal

/-- `e^{δ x}`. -/
def ex (x : ℤ) : ℝ≥0∞ := .ofReal (Real.exp (delta * x))

lemma ex_add (x y : ℤ) : ex (x + y) = ex x * ex y := by
  rw [ex, ex, ex, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, Int.cast_add, mul_add]

lemma ex_mono : Monotone ex := fun _ _ h =>
  ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (Int.cast_le.2 h) Proof.delta_pos.le))

/-- The sum of `c_i g(x + i)` over the coefficients `c_i`. -/
def act (P : ℕ[X]) (g : ℤ → ℝ≥0∞) (x : ℤ) : ℝ≥0∞ := P.sum fun i c => c * g (x + i)

variable {P Q P' Q' : ℕ[X]} {g g' : ℤ → ℝ≥0∞} {x : ℤ}

lemma act_add (P Q g x) : act (P + Q) g x = act P g x + act Q g x :=
  sum_add_index P Q _ (by simp) (by simp [add_mul])
lemma act_monomial (i c g x) : act (monomial i c) g x = c * g (x + i) := sum_monomial_index c _ (by simp)
lemma act_one (g x) : act 1 g x = g x := by rw [← monomial_zero_one, act_monomial]; simp
lemma act_zero (P x) : act P (fun _ => 0) x = 0 := by simp [act, Polynomial.sum]
lemma act_range {n : ℕ} (h : P.natDegree < n) (g x) : act P g x = ∑ i ∈ range n, P.coeff i * g (x + i) :=
  sum_over_range' P (by simp) n h

lemma act_mul (P Q g x) : act (P * Q) g x = act P (act Q g) x := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [add_mul, act_add, act_add, hp, hq]
  | monomial i c =>
    rw [act_monomial]
    induction Q using Polynomial.induction_on' with
    | add p q hp hq => rw [mul_add, act_add, act_add, hp, hq, mul_add]
    | monomial j d => rw [monomial_mul_monomial, act_monomial, act_monomial]; push_cast; rw [mul_assoc, add_assoc]

lemma act_mono {y : ℤ} (h : ∀ i : ℕ, g (x + i) ≤ g' (y + i)) : act P g x ≤ act P g' y :=
  sum_le_sum fun i _ => mul_le_mul_right (h i) _

lemma act_lin (P g g' K x) : act P (fun y => g y + K * g' y) x = act P g x + K * act P g' x := by
  simp only [act, Polynomial.sum, mul_add, sum_add_distrib, mul_sum, mul_left_comm]

lemma act_ex (P x y) : act P ex (x + y) = ex x * act P ex y := by
  simp only [act, Polynomial.sum, mul_sum, add_assoc, ex_add x, mul_left_comm]

/-- The polynomial `P` bounds the masses of `p` from `lo` on, at the scale `S`: for monotone functions of growth `e^{δ x}`, up to an
error of `η W`, where `W` bounds the growth. -/
def Covers (p : PMF ℤ) (P : ℕ[X]) (lo : ℤ) (S W η : ℝ≥0∞) : Prop := ∃ e ≤ η * W, act P ex lo + e ≤ W ∧
  ∀ g K, Monotone g → (∀ x, g x ≤ K * ex x) → S * mean p g ≤ act P g lo + K * e

lemma covers_zero : Covers (pure 0) 1 0 1 1 0 :=
  ⟨0, zero_le, by simp [act_one, ex], fun g K _ _ => by simp [act_one, mean_pure']⟩

lemma Covers.conv {p q r : PMF ℤ} {lo lo' : ℤ} {S S' W W' η η' : ℝ≥0∞} (hp : Covers p P lo S W η)
    (hq : Covers q Q lo' S' W' η') (hr : ∀ g, mean r g = mean p fun x => mean q fun y => g (x + y)) :
    Covers r (P * Q) (lo + lo') (S * S') (W * W') (η + η') := by
  obtain ⟨e, e1, e2, e3⟩ := hp
  obtain ⟨f, f1, f2, f3⟩ := hq
  have a (g : ℤ → ℝ≥0∞) : act (P * Q) g (lo + lo') = act P (fun x => act Q g (x + lo')) lo := by
    rw [act_mul]; exact le_antisymm (act_mono fun i => by rw [add_right_comm]) (act_mono fun i => by rw [add_right_comm])
  have b : act (P * Q) ex (lo + lo') = act Q ex lo' * act P ex lo := by
    have := act_lin P (fun _ => 0) ex (act Q ex lo') lo
    simp only [zero_add, act_zero] at this
    rw [a, ← this]; simp only [act_ex, mul_comm]
  refine ⟨f * act P ex lo + (act Q ex lo' + f) * e, ?_, ?_, fun g K hg hK => ?_⟩
  · calc _ ≤ η' * W' * W + W' * (η * W) := by gcongr; exact le_of_add_le_left e2
      _ = _ := by ring
  · calc _ = (act P ex lo + e) * (act Q ex lo' + f) := by rw [b]; ring
      _ ≤ _ := by gcongr
  · have c (x : ℤ) : S' * mean q (fun y => g (x + y)) ≤ act Q g (x + lo') + K * f * ex x :=
      (f3 (fun y => g (x + y)) (K * ex x) (fun _ _ h => hg (by gcongr)) fun y => by rw [mul_assoc, ← ex_add]; exact hK _).trans
        (add_le_add (act_mono fun i => by rw [add_assoc]) (by rw [mul_right_comm]))
    have d := e3 (fun x => act Q g (x + lo') + K * f * ex x) (K * (act Q ex lo' + f))
      (fun x y h => add_le_add (act_mono fun i => hg (by gcongr)) (mul_le_mul_right (ex_mono h) _)) fun x => by
        have : act Q g (x + lo') ≤ act Q (fun y => 0 + K * ex y) (x + lo') := act_mono fun i => by simpa using hK _
        rw [act_lin, act_ex] at this
        refine (add_le_add_left this _).trans (le_of_eq ?_)
        rw [act_zero]; ring
    rw [hr, mul_assoc, ← mean_mul]
    refine (mul_le_mul_right (mean_mono _ fun x _ => c x) _).trans (d.trans (le_of_eq ?_))
    rw [act_lin, a]; ring

/-- The sum of `n` independent draws. -/
def sumOf (p : PMF ℤ) (n : ℕ) : PMF ℤ := (each n fun _ => p).map fun v => ∑ i, v i

lemma mean_sumOf (p : PMF ℤ) (n : ℕ) (g) : mean (sumOf p (n + 1)) g = mean p fun x => mean (sumOf p n) fun y => g (x + y) := by
  simp only [sumOf, each, mean_map, mean_bind', mean_pure', Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

lemma mean_sumOf_neg (p : PMF ℤ) (n : ℕ) : ∀ g, mean (sumOf p n) (fun x => g (-x)) = mean (sumOf (p.map Neg.neg) n) g := by
  induction n with
  | zero => intro g; simp [sumOf, each]
  | succ n ih => intro g; simp only [mean_sumOf, mean_map, neg_add, ← ih]

lemma Covers.pow {p : PMF ℤ} {lo : ℤ} {S W η : ℝ≥0∞} (h : Covers p P lo S W η) (n : ℕ) :
    Covers (sumOf p n) (P ^ n) (n * lo) (S ^ n) (W ^ n) (n * η) := by
  induction n with
  | zero =>
    have : sumOf p 0 = pure 0 := ext_mean fun g => by simp [sumOf, each]
    simpa [this] using covers_zero
  | succ n ih =>
    have := h.conv ih (mean_sumOf p n)
    rw [← pow_succ', ← pow_succ', ← pow_succ'] at this
    convert this using 1 <;> push_cast <;> ring

/-! ## Digits -/

lemma eval_divX (B : ℕ) (P : ℕ[X]) : P.eval B = P.coeff 0 + B * P.divX.eval B := by
  conv_lhs => rw [← divX_mul_X_add P]
  simp [add_comm, mul_comm]

lemma coeff_iter (i : ℕ) : ∀ (P : ℕ[X]) (j : ℕ), (divX^[i] P).coeff j = P.coeff (j + i) := by
  induction i with
  | zero => simp
  | succ i ih => intro P j; rw [Function.iterate_succ_apply, ih, coeff_divX, add_assoc]

lemma eval_iter {B : ℕ} (i : ℕ) : ∀ P : ℕ[X], P.eval 1 < B →
    P.eval B / B ^ i = (divX^[i] P).eval B ∧ (divX^[i] P).eval 1 ≤ P.eval 1 := by
  induction i with
  | zero => simp
  | succ i ih =>
    intro P h
    have a := eval_divX 1 P
    obtain ⟨b, c⟩ := ih P.divX (by omega)
    rw [Function.iterate_succ_apply, pow_succ', ← Nat.div_div_eq_div_mul, eval_divX B P,
      Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (show P.coeff 0 < B by omega), zero_add]
    exact ⟨b, by omega⟩

lemma digit_eq {B : ℕ} (h : P.eval 1 < B) (i : ℕ) : P.eval B / B ^ i % B = P.coeff i := by
  obtain ⟨a, b⟩ := eval_iter i P h
  have c := eval_divX 1 (divX^[i] P)
  rw [a, eval_divX B, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega), coeff_iter, zero_add]

lemma eval_modEq (B : ℕ) (P : ℕ[X]) : P.eval (B + 1) ≡ P.eval 1 [MOD B] := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simpa using hp.add hq
  | monomial i c =>
    simp only [eval_monomial]
    exact ((Nat.ModEq.pow i (show B + 1 ≡ 1 [MOD B] by simp [Nat.ModEq])).mul_left c)

lemma above_eq {K : ℕ} (h : P.eval 1 < 2 ^ K - 1) (i : ℕ) : above (P.eval (2 ^ K)) K i = (divX^[i] P).eval 1 := by
  obtain ⟨a, b⟩ := eval_iter (B := 2 ^ K) i P (by omega)
  have c := eval_modEq (2 ^ K - 1) (divX^[i] P)
  rw [show 2 ^ K - 1 + 1 = 2 ^ K by omega] at c
  rw [above, Nat.shiftRight_eq_div_pow, pow_mul, a, c, Nat.mod_eq_of_lt (by omega)]

/-- The polynomial with the coefficients `w j` for `j < n`. -/
def poly (w : ℕ → ℕ) (n : ℕ) : ℕ[X] := ∑ j ∈ range n, monomial j (w j)

lemma coeff_poly (w n j) : (poly w n).coeff j = if j < n then w j else 0 := by
  simp [poly, coeff_monomial]

lemma act_poly (w n g x) : act (poly w n) g x = ∑ j ∈ range n, w j * g (x + j) := by
  induction n with
  | zero => simp [poly, act]
  | succ n ih => rw [poly, sum_range_succ, act_add, act_monomial, sum_range_succ, ← ih, poly]

@[simp] lemma force_eq {α : Type} (n : ℕ) (f : ℕ → α) : force n f = f n := by cases n <;> rfl

lemma append_eq (w B n x next) : ∀ a s,
    append w B n x next a s = next (x + (a * B ^ n + (poly w n).eval B)) (s + (poly w n).eval 1) := by
  induction n with
  | zero => intro a s; simp [append, poly]
  | succ n ih =>
    intro a s
    have : append w B (n + 1) x next a s = append w B n x next (a * (B + 1) + w n - a) (s + w n) :=
      (force_eq (w n) fun c => force (a * (B + 1) + c - a) fun a => append w B n x next a (s + c)).trans (force_eq ..)
    rw [this, ih, mul_add_one, add_right_comm, Nat.add_sub_cancel, poly, poly, sum_range_succ, eval_add, eval_add, eval_monomial,
      eval_monomial]
    congr 1 <;> ring
lemma feed_eq (w K n next) : ∀ x s, feed w K n next x s = next (x + (poly w n).eval (2 ^ K)) (s + (poly w n).eval 1) := fun x s => by
  rw [feed, force_eq, append_eq, zero_mul, zero_add, Nat.pow_eq]

/-! ## Tilted masses -/

/-- Each coefficient of `P'` bounds that of `P` times `e^{δ (x + i)}`. -/
def Tilts (x : ℤ) (P P' : ℕ[X]) : Prop := ∀ i, P.coeff i * ex (x + i) ≤ P'.coeff i

lemma Tilts.mul (h : Tilts 0 P P') (h' : Tilts 0 Q Q') : Tilts 0 (P * Q) (P' * Q') := fun i => by
  simp only [coeff_mul, Nat.cast_sum, Nat.cast_mul, sum_mul]
  refine sum_le_sum fun y hy => le_trans (le_of_eq ?_) (mul_le_mul' (h y.1) (h' y.2))
  rw [← mem_antidiagonal.1 hy, zero_add, zero_add, zero_add, Nat.cast_add, ex_add]; ring

lemma Tilts.pow (h : Tilts 0 P P') (n : ℕ) : Tilts 0 (P ^ n) (P' ^ n) := by
  induction n with
  | zero => intro i; by_cases c : i = 0 <;> simp [coeff_one, c, ex]
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul h

lemma Tilts.act_le (h : Tilts x P P') : act P ex x ≤ P'.eval 1 := by
  rw [act_range (n := P.natDegree + P'.natDegree + 1) (by omega),
    eval_eq_sum_range' (n := P.natDegree + P'.natDegree + 1) (by omega), Nat.cast_sum]
  exact sum_le_sum fun i _ => by simpa using h i

/-- `(e^{δ (x - x₀)} - 1)₊`. -/
def gate (x₀ x : ℤ) : ℝ≥0∞ := .ofReal (Real.exp (delta * (x - x₀ : ℤ)) - 1)

lemma gate_mono (x₀ : ℤ) : Monotone (gate x₀) := fun _ _ h => ENNReal.ofReal_le_ofReal (sub_le_sub_right
  (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (Int.cast_le.2 (sub_le_sub_right h _)) Proof.delta_pos.le)) 1)

lemma gate_le {x₀ : ℤ} (h : 0 ≤ x₀) (x : ℤ) : gate x₀ x ≤ 1 * ex x :=
  (ENNReal.ofReal_le_ofReal (sub_le_self _ zero_le_one)).trans ((ex_mono (sub_le_self x h)).trans_eq (one_mul _).symm)

lemma act_gate_iter (i : ℕ) : ∀ (P : ℕ[X]) (x : ℤ), act P (gate (x + i)) x = act (divX^[i] P) (gate (x + i)) (x + i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    intro P x
    have z : gate (x + (i + 1 : ℕ)) x = 0 := ENNReal.ofReal_of_nonpos (sub_nonpos.2 (Real.exp_le_one_iff.2
      (mul_nonpos_of_nonneg_of_nonpos Proof.delta_pos.le (by exact_mod_cast (by omega : x - (x + (i + 1 : ℕ)) ≤ 0)))))
    have e : x + (i + 1 : ℕ) = x + 1 + i := by push_cast; ring
    conv_lhs => rw [← divX_mul_X_add P, mul_comm, act_add, act_mul, ← monomial_one_one_eq_X, act_monomial, ← monomial_zero_left,
      act_monomial]
    rw [Function.iterate_succ_apply, Nat.cast_zero, add_zero, z, mul_zero, add_zero, e, ← ih]
    simp

lemma act_gate (P : ℕ[X]) (x : ℤ) : act P (gate x) x + P.eval 1 = act P ex 0 := by
  rw [act_range (Nat.lt_succ_self _), act_range (Nat.lt_succ_self _), eval_eq_sum_range, Nat.cast_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have : 1 ≤ Real.exp (delta * (i : ℤ)) := Real.one_le_exp (mul_nonneg Proof.delta_pos.le (by simp))
  rw [one_pow, mul_one, ← mul_add_one, gate, add_sub_cancel_left, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by linarith) zero_le_one,
    sub_add_cancel, zero_add, ex]

lemma exp_delta : (stepDown : ℝ) / 2 ^ 52 ≤ Real.exp delta ∧ Real.exp delta ≤ stepUp / 2 ^ 52 := by
  have e : Real.exp delta ^ 256 = 2 := by
    rw [← Real.exp_nat_mul, delta, Nat.cast_ofNat, mul_div_cancel₀ _ (by norm_num), Real.exp_log two_pos]
  have a : stepDown ^ 256 ≤ 2 * (2 ^ 52) ^ 256 ∧ 2 * (2 ^ 52) ^ 256 ≤ stepUp ^ 256 := by decide +kernel
  constructor
  · refine le_of_pow_le_pow_left₀ (n := 256) (by norm_num) (Real.exp_pos _).le ?_
    rw [e, div_pow, div_le_iff₀ (by positivity)]; exact_mod_cast a.1
  · refine le_of_pow_le_pow_left₀ (n := 256) (by norm_num) (by positivity) ?_
    rw [e, div_pow, le_div_iff₀ (by positivity)]; exact_mod_cast a.2

lemma ex_nat (i : ℕ) : ex i = .ofReal (Real.exp delta ^ i) := by rw [ex, ← Real.exp_nat_mul, mul_comm]; simp

/-- The sum beyond the point `x + i`, from the digits of both polynomials. -/
lemma act_gate_le {K : ℕ} (h : Tilts 0 P P') (hP : P.eval 1 < 2 ^ K - 1) (hP' : P'.eval 1 < 2 ^ K - 1) (x : ℤ) (i : ℕ) :
    act P (gate (x + i)) x ≤ (above (P'.eval (2 ^ K)) K i * 2 ^ (52 * i) / stepDown ^ i + 1 - above (P.eval (2 ^ K)) K i : ℕ) := by
  rw [above_eq hP, above_eq hP', act_gate_iter, ENNReal.natCast_sub]
  refine ENNReal.le_sub_of_add_le_right (ENNReal.natCast_ne_top _) ?_
  have t : Tilts i (divX^[i] P) (divX^[i] P') := fun j => by
    simpa only [coeff_iter, zero_add, Nat.cast_add, add_comm (i : ℤ)] using h (j + i)
  have a := t.act_le
  rw [← add_zero (i : ℤ), act_ex, ex_nat] at a
  rw [act_gate]
  generalize act (divX^[i] P) ex 0 = A at a ⊢
  generalize (divX^[i] P').eval 1 = T at a ⊢
  have d : 0 < stepDown ^ i := pow_pos (by decide) i
  have b : ((stepDown ^ i : ℕ) : ℝ≥0∞) ≤ .ofReal (Real.exp delta ^ i) * (2 ^ (52 * i) : ℕ) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    push_cast
    rw [pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) ((div_le_iff₀ (by positivity)).1 exp_delta.1) i
  refine (ENNReal.mul_le_mul_iff_right (a := (stepDown ^ i : ℕ)) (by simpa using d.ne') (ENNReal.natCast_ne_top _)).1 ?_
  calc _ ≤ .ofReal (Real.exp delta ^ i) * (2 ^ (52 * i) : ℕ) * A := by gcongr
    _ ≤ (2 ^ (52 * i) : ℕ) * (T : ℝ≥0∞) := by rw [mul_right_comm, mul_comm]; gcongr
    _ ≤ _ := by
      rw [← Nat.cast_mul, ← Nat.cast_mul, Nat.cast_le, mul_comm]
      exact (Nat.lt_mul_div_succ _ d).le

/-- What `spread` passes on. -/
lemma spread_spec {K n : ℕ} {next : ℕ → ℕ → Bool} (h : spread K n next (P.eval (2 ^ 132)) (P.eval 1) = true) :
    ∃ P', Tilts 0 P P' ∧ P.eval 1 < 2 ^ 129 ∧ P'.eval 1 < 2 ^ 129 ∧ next (P.eval (2 ^ K)) (P'.eval (2 ^ K)) = true := by
  simp only [spread, feed_eq, zero_add, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨s, x⟩, s', go⟩ := h
  have d (j : ℕ) : digit (P.eval (2 ^ 132)) j = P.coeff j := by
    rw [← digit_eq (B := 2 ^ 132) (s.trans (by norm_num)) j, ← pow_mul, mul_comm, ← Nat.shiftRight_eq_div_pow]; rfl
  have e : poly (digit (P.eval (2 ^ 132))) n = P := by
    ext j
    rw [coeff_poly, d]
    split_ifs with c
    · rfl
    · rw [← digit_eq (B := 2 ^ 132) (s.trans (by norm_num)) j, Nat.div_eq_of_lt, Nat.zero_mod]
      rw [← pow_mul]
      exact x.trans_le (Nat.pow_le_pow_right two_pos (by omega))
  rw [e] at go
  refine ⟨_, fun j => ?_, s, s', go⟩
  rw [coeff_poly]
  split_ifs with c
  · rw [d, zero_add, ex_nat, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have a : P.coeff j * stepUp ^ j < 2 ^ (j * 52) * (P.coeff j * stepUp ^ j / 2 ^ (j * 52) + 1) := Nat.lt_mul_div_succ _ (by positivity)
    have b : (P.coeff j : ℝ) * stepUp ^ j ≤ 2 ^ (j * 52) * ((P.coeff j * stepUp ^ j / 2 ^ (j * 52) + 1 : ℕ) : ℝ) := by exact_mod_cast a.le
    rw [show (((P.coeff j).mul (stepUp.pow j)).shiftRight (j.mul 52)).succ = P.coeff j * stepUp ^ j / 2 ^ (j * 52) + 1 from
      congrArg Nat.succ (Nat.shiftRight_eq_div_pow _ _)]
    calc _ ≤ (P.coeff j : ℝ) * (stepUp / 2 ^ 52) ^ j := by gcongr; exact exp_delta.2
      _ ≤ _ := by rw [div_pow, ← pow_mul, ← mul_div_assoc, div_le_iff₀ (by positivity), mul_comm 52]; linarith
  · rw [← e, coeff_poly, if_neg c]; simp

end Pingo.Bound.Size
