import RoomLocal.Tables.Proof.CheckMain
import AllLive.Witness.SharpTailsForm
/-! # The small programs of the check do what their names say -/
noncomputable section
namespace RoomLocal.Tables.Proof
open Classical Finset MeasureTheory Real MomentMatching
open AllLive (Xi sharpL sharpLD sharpN sharpD εs)
open AllLive.Witness (edge entry jump idx rule smoothM smoothF variation coefH ext cellMass)
open scoped ENNReal

theorem force_eq {α : Type} (x : ℕ) (k : ℕ → α) : force x k = k x := by cases x <;> rfl
theorem forceL_eq {α : Type} (l : List ℕ) (k : List ℕ → α) : forceL l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons a l ih => exact (force_eq a fun a => forceL l fun l => k (a :: l)).trans (ih _)
theorem forceInt_eq {α : Type} (x : ℤ) (k : ℤ → α) : forceInt x k = k x := by
  cases x with
  | ofNat n => exact force_eq n fun n => k (.ofNat n)
  | negSucc n => exact force_eq n fun n => k (.negSucc n)
theorem S_eq : S = 2 ^ 64 := by norm_num [S]
theorem S1_eq : S1 = 2 ^ 96 := by norm_num [S1]
theorem W_eq : W = 2 ^ 100 := by norm_num [W]
theorem mask_eq : mask = 2 ^ 192 - 1 := by norm_num [mask]
theorem sumL_eq (l : List ℕ) (s : ℕ) : sumL l s = s + l.sum := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih => exact (force_eq (s + a) (sumL l)).trans ((ih _).trans (by rw [List.sum_cons, add_assoc]))
theorem maxN_eq (a b : ℕ) : maxN a b = max a b := by
  unfold maxN; rcases le_or_gt a b with h | h
  · rw [Nat.ble_eq_true_of_le h, cond_true, max_eq_right h]
  · rw [Bool.eq_false_iff.2 fun e => h.not_ge (Nat.le_of_ble_eq_true e), cond_false, max_eq_left h.le]
theorem minN_eq (a b : ℕ) : minN a b = min a b := by
  unfold minN; rcases le_or_gt a b with h | h
  · rw [Nat.ble_eq_true_of_le h, cond_true, min_eq_left h]
  · rw [Bool.eq_false_iff.2 fun e => h.not_ge (Nat.le_of_ble_eq_true e), cond_false, min_eq_right h.le]
theorem le_sqrtHi (n : ℕ) : n ≤ sqrtHi n ^ 2 := by
  simp only [sqrtHi, force_eq]
  generalize newton n 12 _ + 1 = x
  cases e : Nat.ble n (x * x)
  · rw [cond_false]; nlinarith
  · rw [cond_true, sq]; exact Nat.le_of_ble_eq_true e
theorem sqrtLo_le (n : ℕ) : sqrtLo n ^ 2 ≤ n := by
  simp only [sqrtLo, force_eq]
  generalize newton n 12 _ - 1 = x
  cases e : Nat.ble (x * x) n
  · rw [cond_false]; simp
  · rw [cond_true, sq]; exact Nat.le_of_ble_eq_true e
theorem binom_eq (g r : ℕ) : binom g r = g.choose r := (Nat.choose_eq_descFactorial_div_factorial g r).symm

/-! ## Packed lists -/
theorem pairs_two (w a c : ℕ) (l : List ℕ) : (pairs w (a :: c :: l)).1 = (a + c * 2 ^ w) :: (pairs w l).1 :=
  (force_eq (a + c <<< w) fun x => x :: (pairs w l).1).trans (by rw [Nat.shiftLeft_eq])
theorem pairs_spec (w : ℕ) : ∀ l : List ℕ, Nat.ofDigits (2 ^ (2 * w)) (pairs w l).1 = Nat.ofDigits (2 ^ w) l ∧ 2 * (pairs w l).1.length ≤ l.length + 1
  | [] => ⟨rfl, Nat.zero_le _⟩
  | [a] => ⟨by show Nat.ofDigits _ [a] = _; simp, by show 2 * 1 ≤ 1 + 1; decide⟩
  | a :: c :: l => by
    obtain ⟨h1, h2⟩ := pairs_spec w l
    rw [pairs_two]
    refine ⟨?_, by simp only [List.length_cons]; omega⟩
    rw [Nat.ofDigits_cons, Nat.ofDigits_cons, Nat.ofDigits_cons, h1]; ring
theorem pack_eq (n w : ℕ) (l : List ℕ) (h : l.length ≤ 2 ^ n) : pack n w l = Nat.ofDigits (2 ^ w) l := by
  induction n generalizing w l with
  | zero =>
    match l, h with
    | [], _ => rfl
    | [a], _ => show a = _; simp
  | succ n ih =>
    refine (force_eq (2 * w) fun w' => pack n w' (pairs w l).1).trans ?_
    have := pairs_spec w l
    rw [ih _ _ (by rw [pow_succ] at h; omega), this.1]
theorem ofDigits_sum (X : ℕ) (l : List ℕ) {N : ℕ} (h : l.length ≤ N) : Nat.ofDigits X l = ∑ i ∈ range N, l.getD i 0 * X ^ i := by
  induction l generalizing N with
  | nil => simp
  | cons a l ih =>
    obtain ⟨N, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by simp at h; omega⟩
    rw [Nat.ofDigits_cons, ih (N := N) (by simpa using h), sum_range_succ', mul_sum]
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one, pow_succ]
    rw [add_comm]; exact congrArg (· + a) (sum_congr rfl fun _ _ => by ring)
theorem digit_sum {X : ℕ} (N : ℕ) (c : ℕ → ℕ) (hc : ∀ k, c k < X) (i : ℕ) :
    (∑ k ∈ range N, c k * X ^ k) / X ^ i % X = if i < N then c i else 0 := by
  have X0 : 0 < X := (Nat.zero_le _).trans_lt (hc 0)
  induction N generalizing c i with
  | zero => simp
  | succ N ih =>
    have e : ∑ k ∈ range (N + 1), c k * X ^ k = c 0 + X * ∑ k ∈ range N, c (k + 1) * X ^ k := by
      rw [sum_range_succ', mul_sum, add_comm]; simp only [pow_zero, mul_one, pow_succ]
      exact congrArg (c 0 + ·) (sum_congr rfl fun _ _ => by ring)
    rw [e]
    cases i with
    | zero => simp [Nat.mod_eq_of_lt (hc 0)]
    | succ i =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ X0, Nat.div_eq_of_lt (hc 0), zero_add,
        ih (fun k => c (k + 1)) (fun k => hc _)]
      simp
theorem sum_getD (l : List ℕ) : ∑ j ∈ range l.length, l.getD j 0 = l.sum := by
  simpa using (ofDigits_sum 1 l le_rfl).symm.trans (Nat.ofDigits_one l)
theorem getD_le {l : List ℕ} {c : ℕ} (h : ∀ x ∈ l, x ≤ c) (i : ℕ) : l.getD i 0 ≤ c := by
  rw [List.getD_eq_getElem?_getD]
  cases e : l[i]? with
  | none => exact Nat.zero_le _
  | some x => exact h x (List.mem_of_getElem? e)
theorem digit_eq (P i : ℕ) : digit P i = P / (2 ^ 192) ^ i % 2 ^ 192 := by
  show (P >>> (192 * i)) &&& mask = _
  rw [mask_eq, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, pow_mul]
theorem digit_corr {a b : List ℕ} {c : ℕ} (ha : ∀ x ∈ a, x ≤ c) (hc : c * b.sum < 2 ^ 192) (la : a.length ≤ 4096) (lb : b.length ≤ 4096) (n : ℕ) :
    digit (corr a b) n = ∑ j ∈ range b.length, a.getD (n + j) 0 * b.getD j 0 := by
  have e : corr a b = Nat.ofDigits (2 ^ 192) a * Nat.ofDigits (2 ^ 192) b.reverse / (2 ^ 192) ^ (b.length - 1) := by
    show (pack 12 192 a * pack 12 192 b.reverse) >>> _ = _
    rw [Nat.shiftRight_eq_div_pow, pow_mul, pack_eq _ _ _ (la.trans (by norm_num)), pack_eq _ _ _ (by simpa using lb.trans (by norm_num))]
  rw [digit_eq, e, Nat.div_div_eq_div_mul, ← pow_add]
  generalize (2 : ℕ) ^ 192 = X at hc ⊢
  rcases Nat.eq_zero_or_pos b.length with z | z
  · obtain rfl := List.length_eq_zero_iff.1 z
    simp
  set L := b.length with hL
  let γ (k : ℕ) := ∑ j ∈ range L, if j ≤ k then a.getD (k - j) 0 * b.reverse.getD j 0 else 0
  have rev {j : ℕ} (hj : j < L) : b.reverse.getD j 0 = b.getD (L - 1 - j) 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_reverse hj, ← List.getD_eq_getElem?_getD]
  have small (k : ℕ) : γ k < X := by
    refine lt_of_le_of_lt ?_ hc
    rw [← List.sum_reverse, ← sum_getD, List.length_reverse, mul_sum]
    refine sum_le_sum fun j _ => ?_
    split_ifs
    · exact Nat.mul_le_mul_right _ (getD_le ha _)
    · exact Nat.zero_le _
  have prod : Nat.ofDigits X a * Nat.ofDigits X b.reverse = ∑ k ∈ range (a.length + L + n), γ k * X ^ k := by
    rw [ofDigits_sum X b.reverse (N := L) (by simp [hL]), mul_sum]
    simp only [γ, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun j hj => ?_
    have hj := mem_range.1 hj
    rw [show a.length + L + n = j + (a.length + L + n - j) by omega, sum_range_add, sum_eq_zero fun k hk => by
      rw [if_neg (by have := mem_range.1 hk; omega), zero_mul], zero_add, ofDigits_sum X a (N := a.length + L + n - j) (by omega), sum_mul]
    exact sum_congr rfl fun i _ => by rw [if_pos (Nat.le_add_right ..), Nat.add_sub_cancel_left, pow_add]; ring
  rw [prod, digit_sum _ _ small, if_pos (by omega), ← sum_range_reflect]
  refine sum_congr rfl fun j hj => ?_
  have hj := mem_range.1 hj
  rw [if_pos (by omega), rev (by omega)]
  congr 2; omega
theorem digits_succ (n P : ℕ) : digits (n + 1) P = (P &&& mask) :: digits n (P >>> 192) :=
  (force_eq (P &&& mask) fun d => force (P >>> 192) fun P' => d :: digits n P').trans (force_eq ..)
theorem digits_length (n P : ℕ) : (digits n P).length = n := by
  induction n generalizing P with
  | zero => rfl
  | succ n ih => rw [digits_succ, List.length_cons, ih]
theorem digits_getD {n i : ℕ} (P : ℕ) (h : i < n) : (digits n P).getD i 0 = digit P i := by
  induction n generalizing P i with
  | zero => omega
  | succ n ih =>
    rw [digits_succ]
    cases i with
    | zero => rfl
    | succ i =>
      rw [List.getD_cons_succ, ih _ (by omega), digit_eq, digit_eq, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_succ']

/-! ## Exponentials -/
theorem expRun_succ (s a d u k x : ℕ) : expRun s a d u (k + 1) x = expRun s a d u k (s + u + x * a / (d * (k + 1))) := force_eq ..
theorem series_step (x y : ℝ) (k : ℕ) : ∑ j ∈ range k, x ^ j / j.factorial + (1 + y * x / (k + 1)) * x ^ k / k.factorial =
    ∑ j ∈ range (k + 1), x ^ j / j.factorial + y * x ^ (k + 1) / (k + 1).factorial := by
  rw [sum_range_succ, Nat.factorial_succ]; push_cast; field_simp; ring
theorem lt_div_succ (a : ℕ) {c : ℕ} (hc : 0 < c) : (a : ℝ) / c ≤ ((a / c + 1 : ℕ) : ℝ) := by
  rw [div_le_iff₀ (by exact_mod_cast hc)]
  have := Nat.lt_div_mul_add (a := a) hc
  exact_mod_cast (by nlinarith : a ≤ (a / c + 1) * c)
theorem expRun_lo (s a : ℕ) {d : ℕ} (hd : 0 < d) (n : ℕ) {X : ℕ} {y : ℝ} (h : (X : ℝ) ≤ s * y) :
    (expRun s a d 0 n X : ℝ) ≤ s * (∑ j ∈ range n, (a / d : ℝ) ^ j / j.factorial + y * (a / d) ^ n / n.factorial) := by
  induction n generalizing X y with
  | zero => simpa [expRun] using h
  | succ k ih =>
    rw [expRun_succ, ← series_step]
    refine ih ?_
    have d0 : (0 : ℝ) < d := by exact_mod_cast hd
    have c := Nat.cast_div_le (α := ℝ) (m := X * a) (n := d * (k + 1))
    have e : (X : ℝ) * a / (d * (k + 1)) ≤ s * (y * (a / d) / (k + 1)) := by
      rw [show (s : ℝ) * (y * (a / d) / (k + 1)) = s * y * a / (d * (k + 1)) by field_simp]; gcongr
    push_cast at c ⊢; linarith
theorem expRun_hi (s a : ℕ) {d : ℕ} (hd : 0 < d) (n : ℕ) {X : ℕ} {y : ℝ} (h : s * y ≤ (X : ℝ)) :
    s * (∑ j ∈ range n, (a / d : ℝ) ^ j / j.factorial + y * (a / d) ^ n / n.factorial) ≤ (expRun s a d 1 n X : ℝ) := by
  induction n generalizing X y with
  | zero => simpa [expRun] using h
  | succ k ih =>
    rw [expRun_succ, ← series_step]
    refine ih ?_
    have d0 : (0 : ℝ) < d := by exact_mod_cast hd
    have c := lt_div_succ (X * a) (c := d * (k + 1)) (by positivity)
    have e : s * (y * (a / d) / (k + 1)) ≤ (X : ℝ) * a / (d * (k + 1)) := by
      rw [show (s : ℝ) * (y * (a / d) / (k + 1)) = s * y * a / (d * (k + 1)) by field_simp]; gcongr
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_add] at c
    rw [Nat.cast_add, Nat.cast_add]; push_cast at c ⊢; linarith
theorem expRun_le (s a n : ℕ) {d : ℕ} (hd : 0 < d) : (expRun s a d 0 n 0 : ℝ) ≤ s * exp (a / d) :=
  (expRun_lo s a hd n (X := 0) (y := 0) (by simp)).trans (mul_le_mul_of_nonneg_left
    (by simpa using Real.sum_le_exp_of_nonneg (x := a / d) (by positivity) n) (Nat.cast_nonneg _))
theorem le_expRun (s : ℕ) {a d n : ℕ} (hd : 0 < d) (ha : a ≤ d) (hn : 0 < n) : s * exp (a / d) ≤ (expRun s a d 1 n (2 * s) : ℝ) := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) (expRun_hi s a hd n (y := 2) (by push_cast; linarith))
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  refine (Real.exp_bound' (by positivity) (div_le_one_of_le₀ (by exact_mod_cast ha) (by positivity)) hn).trans (add_le_add_right ?_ _)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (mul_nonneg (pow_nonneg (show (0 : ℝ) ≤ a / d by positivity) n) (Nat.cast_nonneg (α := ℝ) n.factorial)) (sub_nonneg.2 n1)]
theorem le_expRun_zero (s a d : ℕ) {n : ℕ} (X : ℕ) (h : s ≤ X ∨ 0 < n) : s ≤ expRun s a d 0 n X := by
  induction n generalizing X with
  | zero => exact h.resolve_right (lt_irrefl 0)
  | succ k ih => rw [expRun_succ]; exact ih _ (.inl (Nat.le_add_right ..))
/-- The quotients that give `e^(-a/d)`, for any positive number of terms. -/
theorem neg_le {s a d n : ℕ} (hs : 0 < s) (hd : 0 < d) (ha : a ≤ d) (hn : 0 < n) : ((s * s / expRun s a d 1 n (2 * s) : ℕ) : ℝ) ≤ s * exp (-(a / d)) := by
  have s0 : (0 : ℝ) < s := by exact_mod_cast hs
  refine Nat.cast_div_le.trans ((div_le_div_of_nonneg_left (by positivity) (by positivity) (le_expRun s hd ha hn)).trans_eq ?_)
  rw [exp_neg]; push_cast; field_simp
theorem le_neg {s a d n : ℕ} (hs : 0 < s) (hd : 0 < d) (hn : 0 < n) : s * exp (-(a / d)) ≤ ((s * s / expRun s a d 0 n 0 + 1 : ℕ) : ℝ) := by
  have s0 : (0 : ℝ) < s := by exact_mod_cast hs
  have p := hs.trans_le (le_expRun_zero s a d 0 (.inr hn))
  refine le_trans ?_ (lt_div_succ _ p)
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast p) (expRun_le s a n hd))
  rw [exp_neg]; push_cast; field_simp
theorem shift_le {w x y : ℕ} {X Y : ℝ} (hx : (x : ℝ) ≤ 2 ^ w * exp X) (hy : (y : ℝ) ≤ 2 ^ w * exp Y) :
    (((x * y) >>> w + 0 : ℕ) : ℝ) ≤ 2 ^ w * exp (X + Y) := by
  rw [add_zero, Nat.shiftRight_eq_div_pow]
  refine Nat.cast_div_le.trans ?_
  push_cast; rw [div_le_iff₀ (by positivity), exp_add]
  exact (mul_le_mul hx hy (by positivity) (by positivity)).trans_eq (by ring)
theorem le_shift {w x y : ℕ} {X Y : ℝ} (hx : 2 ^ w * exp X ≤ (x : ℝ)) (hy : 2 ^ w * exp Y ≤ (y : ℝ)) :
    2 ^ w * exp (X + Y) ≤ (((x * y) >>> w + 1 : ℕ) : ℝ) := by
  rw [Nat.shiftRight_eq_div_pow]
  refine le_trans ?_ (lt_div_succ _ (by positivity))
  push_cast; rw [le_div_iff₀ (by positivity), exp_add]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul hx hy (by positivity) (by positivity))
theorem chain_succ (w u q n e d : ℕ) : chain w u q (n + 1) e d = e :: chain w u q n ((e * d) >>> w + u) ((d * q) >>> w + u) :=
  (force_eq ((e * d) >>> w + u) fun e' => force ((d * q) >>> w + u) fun d' => e :: chain w u q n e' d').trans (force_eq ..)
theorem chain_length (w u q n e d : ℕ) : (chain w u q n e d).length = n := by
  induction n generalizing e d with
  | zero => rfl
  | succ n ih => rw [chain_succ, List.length_cons, ih]
theorem chain_le {w q n e d k : ℕ} {q' e' d' : ℝ} (hq : (q : ℝ) ≤ 2 ^ w * exp q') (he : (e : ℝ) ≤ 2 ^ w * exp e') (hd : (d : ℝ) ≤ 2 ^ w * exp d') (hk : k < n) :
    ((chain w 0 q n e d).getD k 0 : ℝ) ≤ 2 ^ w * exp (e' + k * d' + k * (k - 1) / 2 * q') := by
  induction n generalizing e d e' d' k with
  | zero => omega
  | succ n ih =>
    rw [chain_succ]
    cases k with
    | zero => simpa using he
    | succ k =>
      rw [List.getD_cons_succ]
      refine (ih (shift_le he hd) (shift_le hd hq) (by omega)).trans_eq ?_
      congr 2; push_cast; ring
theorem le_chain {w q n e d k : ℕ} {q' e' d' : ℝ} (hq : 2 ^ w * exp q' ≤ (q : ℝ)) (he : 2 ^ w * exp e' ≤ (e : ℝ)) (hd : 2 ^ w * exp d' ≤ (d : ℝ)) (hk : k < n) :
    2 ^ w * exp (e' + k * d' + k * (k - 1) / 2 * q') ≤ ((chain w 1 q n e d).getD k 0 : ℝ) := by
  induction n generalizing e d e' d' k with
  | zero => omega
  | succ n ih =>
    rw [chain_succ]
    cases k with
    | zero => simpa using he
    | succ k =>
      rw [List.getD_cons_succ]
      refine le_trans (le_of_eq ?_) (ih (le_shift he hd) (le_shift hd hq) (by omega))
      congr 2; push_cast; ring
theorem geo_succ (u d n e : ℕ) : geo u d (n + 1) e = e :: geo u d n ((e * d) >>> 64 + u) :=
  force_eq ((e * d) >>> 64 + u) fun e' => e :: geo u d n e'
theorem geo_length (u d n e : ℕ) : (geo u d n e).length = n := by
  induction n generalizing e with
  | zero => rfl
  | succ n ih => rw [geo_succ, List.length_cons, ih]
theorem geo_le {n e d k : ℕ} {e' d' : ℝ} (he : (e : ℝ) ≤ 2 ^ 64 * exp e') (hd : (d : ℝ) ≤ 2 ^ 64 * exp d') (hk : k < n) :
    ((geo 0 d n e).getD k 0 : ℝ) ≤ 2 ^ 64 * exp (e' + k * d') := by
  induction n generalizing e e' k with
  | zero => omega
  | succ n ih =>
    rw [geo_succ]
    cases k with
    | zero => simpa using he
    | succ k =>
      rw [List.getD_cons_succ]
      refine (ih (shift_le he hd) (by omega)).trans_eq ?_
      congr 2; push_cast; ring
theorem le_geo {n e d k : ℕ} {e' d' : ℝ} (he : 2 ^ 64 * exp e' ≤ (e : ℝ)) (hd : 2 ^ 64 * exp d' ≤ (d : ℝ)) (hk : k < n) :
    2 ^ 64 * exp (e' + k * d') ≤ ((geo 1 d n e).getD k 0 : ℝ) := by
  induction n generalizing e e' k with
  | zero => omega
  | succ n ih =>
    rw [geo_succ]
    cases k with
    | zero => simpa using he
    | succ k =>
      rw [List.getD_cons_succ]
      refine le_trans (le_of_eq ?_) (ih (le_shift he hd) (by omega))
      congr 2; push_cast; ring
theorem S_cast : (S : ℝ) = 2 ^ 64 := by rw [S_eq]; norm_num
theorem S1_cast : (S1 : ℝ) = 2 ^ 96 := by rw [S1_eq]; norm_num
theorem S_pos : 0 < S := by rw [S_eq]; positivity
theorem S1_pos : 0 < S1 := by rw [S1_eq]; positivity
/-- The row of the all-live signer with the same table, whose rule the lemmas on tables read. -/
def Base.row (b : Base) : AllLive.Row := ⟨.stock, 0, 0, b.V, b.bnd, 0, 0, 0, b.m, [], 0, b.tab⟩
theorem Base.B_eq (b : Base) : b.row.B = b.bnd / 10 ^ 4 := rfl
theorem grow_length (b : Base) (g r Φ : ℕ) : (growLo b g r Φ).length = 20 * Φ + 1 ∧ (growHi b g r Φ).length = 20 * Φ + 1 := by
  simp only [growLo, growHi, force_eq, geo_length, and_self]
theorem grow_mem {b : Base} {g r Φ i : ℕ} (hb : b.bnd ≤ 500) (hr : r ≤ g) (hg : 0 < g) (hΦ : 0 < Φ) (hi : i ≤ 20 * Φ) :
    ((growLo b g r Φ).getD i 0 : ℝ) ≤ S * exp (b.row.B * (i / Φ - 10) + b.row.B ^ 2 * r / (2 * g)) ∧
      S * exp (b.row.B * (i / Φ - 10) + b.row.B ^ 2 * r / (2 * g)) ≤ ((growHi b g r Φ).getD i 0 : ℝ) := by
  have l : b.bnd ^ 2 * r ≤ 2 * 10 ^ 5 * g * b.bnd := by nlinarith [Nat.mul_le_mul hb hr, Nat.zero_le (b.bnd * g)]
  have l' : 2 * 10 ^ 5 * g * b.bnd - b.bnd ^ 2 * r ≤ 2 * 10 ^ 8 * g := (Nat.sub_le ..).trans (by nlinarith)
  have g0 : (0 : ℝ) < g := by exact_mod_cast hg
  have p0 : (0 : ℝ) < Φ := by exact_mod_cast hΦ
  have e : b.row.B * (i / Φ - 10) + b.row.B ^ 2 * r / (2 * g) = -(((2 * 10 ^ 5 * g * b.bnd - b.bnd ^ 2 * r : ℕ) : ℝ) / (2 * 10 ^ 8 * g : ℕ)) +
      i * ((b.bnd : ℝ) / (10 ^ 4 * Φ : ℕ)) := by
    rw [b.B_eq, Nat.cast_sub l]; push_cast; field_simp; ring
  simp only [growLo, growHi, force_eq]
  rw [e, S_cast]
  exact ⟨geo_le (S_cast ▸ neg_le S_pos (by positivity) l' (by norm_num)) (S_cast ▸ expRun_le S _ _ (by positivity)) (by omega),
    le_geo (S_cast ▸ le_neg S_pos (by positivity) (by norm_num)) (S_cast ▸ le_expRun S (by positivity) (by omega) (by norm_num)) (by omega)⟩
/-- The sizes of a table. -/
structure Shape (b : Base) : Prop where
  m : b.m = 10 ∨ b.m = 20
  len : b.tab.length = 20 * b.m + 2
  le : ∀ x ∈ b.tab, x ≤ 2 ^ 63
  last : b.tab.getD (20 * b.m + 1) 0 = 0
/-- What `baseOk` shows. -/
structure Fit (b : Base) (R : ℕ) : Prop extends Shape b where
  bnd : 0 < b.bnd ∧ b.bnd ≤ 500
  V : 3050000 < b.V ∧ b.V ≤ 200 * 3050000
  plo : (b.plo : ℝ) ≤ S1 * b.row.p
  phi : S1 * b.row.p ≤ b.phi
  lo : 4 * S1 ≤ 5 * b.plo
  hi : 20 * b.phi ≤ 19 * S1
  var : variation b.row * 2 ^ 63 ≤ b.var
  var' : 2 * b.var ≤ 5 * 2 ^ 63
  top : top b ≤ R ∧ S ≤ R ∧ R ≤ 2 * S
def Base.γ (b : Base) : ℝ := 1 - 3050000 / b.V
theorem Shape.entry_eq {b : Base} (h : Shape b) (n : ℕ) : entry b.row n = (b.tab.getD n 0 : ℕ) / 2 ^ 63 :=
  min_eq_right ((div_le_one (by positivity)).2 (by exact_mod_cast getD_le h.le n))
theorem Fit.p_mem {b : Base} {R : ℕ} (h : Fit b R) : 0.8 ≤ b.row.p ∧ b.row.p ≤ 0.95 := by
  have a := (Nat.cast_le (α := ℝ)).2 h.lo; have c := (Nat.cast_le (α := ℝ)).2 h.hi
  have := h.plo; have := h.phi
  have s : (0 : ℝ) < S1 := by exact_mod_cast S1_pos
  push_cast at a c
  constructor <;> nlinarith
theorem Fit.B_mem {b : Base} {R : ℕ} (h : Fit b R) : 0 < b.row.B ∧ b.row.B ≤ 0.05 := by
  have a := (Nat.cast_lt (α := ℝ)).2 h.bnd.1; have c := (Nat.cast_le (α := ℝ)).2 h.bnd.2
  push_cast at a c
  rw [b.B_eq]; exact ⟨by positivity, by rw [div_le_iff₀ (by norm_num)]; linarith⟩
theorem Fit.γ_mem {b : Base} {R : ℕ} (h : Fit b R) : 0 < b.γ ∧ b.γ ≤ 0.995 := by
  have a := (Nat.cast_lt (α := ℝ)).2 h.V.1; have c := (Nat.cast_le (α := ℝ)).2 h.V.2
  push_cast at a c
  have v : (0 : ℝ) < b.V := by linarith
  unfold Base.γ
  exact ⟨sub_pos.2 ((div_lt_one v).2 a), by linarith [(le_div_iff₀ v).2 (show 0.005 * (b.V : ℝ) ≤ 3050000 by linarith)]⟩
end RoomLocal.Tables.Proof
