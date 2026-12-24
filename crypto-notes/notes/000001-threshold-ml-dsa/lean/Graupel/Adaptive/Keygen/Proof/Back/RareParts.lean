import Graupel.Adaptive.Keygen.Proof.Back.RareMeans
/-! # The squared norm of the square of sk: its parts of degree 0, 2 and 4 in the signs -/
noncomputable section
namespace Graupel.Keygen.Whole.BitRate.Tail
open Classical Finset Function Common
open Graupel.Adaptive.Keygen.Back.Forms
open Inner
open scoped ENNReal
attribute [local irreducible] entries put table Inner.inner

/-- Inner products as reals, and the parts of the square off and on the diagonal. -/
def M (a b c e : Index) : ℝ := inner table a b c e
def off (y : Index → ℤ) (k a b : Index) : ℝ := if a = b then 0 else table a k b * ((y a : ℝ) * y b)
def diag (y : Index → ℤ) (k : Index) : ℝ := ∑ a, table a k a * (y a : ℝ) ^ 2
def value (y : Index → ℤ) : ℝ := ∑ k, (∑ a, ∑ b, (table a k b : ℝ) * (y a * y b)) ^ 2
theorem M_eq (a b c e : Index) : M a b c e = ∑ k, (table a k b : ℝ) * table c k e := by unfold M Inner.inner; push_cast; rfl
theorem sym_off (y k) : Sym2 (off y k) :=
  ⟨fun a b => by unfold off; rw [table_symm a k b, mul_comm (y a : ℝ)]; exact if_congr eq_comm rfl rfl, fun a => if_pos rfl⟩
theorem norm_value (v : Parts) : (normValue v : ℝ) = value (entries v) := by
  rw [normValue, sum_entries]
  simp only [value, ← Int.cast_mul, ← Int.cast_sum, ← Int.cast_pow, ← entries_square]
  unfold entries; rfl
theorem gram_off (y a b c e) : gram (off y) a b c e = if a = b ∨ c = e then 0 else M a b c e * ((y a : ℝ) * y b * (y c * y e)) := by
  unfold gram off
  by_cases ab : a = b
  · simp [ab]
  by_cases ce : c = e
  · simp [ce]
  simp only [ab, ce, if_false, or_self, M_eq, sum_mul]
  exact sum_congr rfl fun k _ => by ring
theorem value_signs (y ε : Index → ℤ) (sign : ∀ a, ε a = 1 ∨ ε a = -1) (m : ℝ) : value (fun a => ε a * y a) - m =
    form univ (∑ k, diag y k ^ 2 + 2 * ∑ a, ∑ b, gram (off y) a b a b - m) 0 (second (off y) (diag y)) (fun _ _ _ => 0) (fourth (off y))
      fun a => ε a := by
  have one (a) : (ε a : ℝ) * ε a = 1 := by rcases sign a with h | h <;> simp [h]
  have := squares (diag y) (sym_off y) one
  unfold form at this ⊢
  rw [sub_eq_iff_eq_add, show ∀ p q r s t : ℝ, p - m + q + r + s + t + m = p + q + r + s + t from fun _ _ _ _ _ => by ring, ← this]
  refine sum_congr rfl fun k _ => congrArg (· ^ 2) ?_
  rw [diag, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  have e (b) : (table a k b : ℝ) * (((ε a * y a : ℤ) : ℝ) * ((ε b * y b : ℤ) : ℝ)) =
      (if b = a then table a k a * (y a : ℝ) ^ 2 else 0) + off y k a b * (ε a * ε b) := by
    unfold off
    by_cases h : a = b
    · subst h; push_cast; simp only [if_true]; linear_combination table a k a * (y a : ℝ) ^ 2 * one a
    · rw [if_neg h, if_neg (Ne.symm h)]; push_cast; ring
  simp only [e, sum_add_distrib, sum_ite_eq', mem_univ, if_true]

/-! ## Facts on inner products -/
theorem M_unit (a) : M a a a a = 1 := by unfold M; rw [unit_table]; simp
theorem M_trace (b c) : ∑ a, M a a b c = 0 := by unfold M; exact_mod_cast trace_inner b c
theorem M_row (b) : ∑ a, M a b a b = 374528 := by unfold M; exact_mod_cast row_table b
theorem M_left (a b c e) : M a b c e = M b a c e := by unfold M; rw [inner_left]
theorem M_right (a b c e) : M a b c e = M a b e c := by unfold M; rw [inner_right]
theorem M_comm (a b c e) : M a b c e = M c e a b := by unfold M; rw [inner_comm]
theorem M_le (a b c e) : M a b c e ^ 2 ≤ M a b a b * M c e c e := by unfold M; exact_mod_cast inner_le table a b c e
theorem M_pos (a b) : 0 ≤ M a b a b := by rw [M_eq]; exact sum_nonneg fun _ _ => mul_self_nonneg _
theorem count (x : ℝ) : ∑ _a : Index, x = 61440 * x := by rw [sum_const, card_univ, card_index]; simp
theorem split_sq (p q : ℝ) : (p + q) ^ 2 ≤ 17 / 16 * p ^ 2 + 17 * q ^ 2 := by nlinarith [sq_nonneg (p / 4 - 4 * q)]

/-! ## Degree 0 -/
def pairs (a b : Index) : ℝ := if a = b then 0 else M a a b b + 2 * M a b a b
theorem sym_pairs : Sym2 pairs :=
  ⟨fun a b => by unfold pairs; rw [M_comm a a, M_left a b, M_right b a a b]; exact if_congr eq_comm rfl rfl, fun a => if_pos rfl⟩
theorem pairs_eq (a b) : pairs a b = M a a b b + 2 * M a b a b - if b = a then 3 else 0 := by
  unfold pairs
  by_cases h : a = b
  · subst h; simp only [if_true, M_unit]; ring
  · rw [if_neg h, if_neg (Ne.symm h), sub_zero]
theorem pairs_row (a) : ∑ b, pairs a b = 749053 := by
  have one : ∑ b, M a a b b = 0 := by simp only [M_comm a a]; exact M_trace a a
  have two : ∑ b, M a b a b = 374528 := by rw [← M_row a]; exact sum_congr rfl fun b _ => by rw [M_left, M_right]
  simp only [pairs_eq, sum_sub_distrib, sum_add_distrib, ← mul_sum, one, two, sum_ite_eq', mem_univ, if_true]; norm_num
theorem pairs_sq : ∑ a, ∑ b, pairs a b ^ 2 ≤ 2 * 61440 ^ 2 + 8 * (76 * (246 * 1090 * 256 ^ 2)) := by
  have one (a b) : pairs a b ^ 2 ≤ 2 + 8 * M a b a b ^ 2 := by
    have := M_le a a b b
    rw [M_unit, M_unit] at this
    unfold pairs; split_ifs
    · nlinarith [sq_nonneg (M a b a b)]
    · nlinarith [sq_nonneg (M a a b b - 2 * M a b a b)]
  have all : ∑ a, ∑ b, M a b a b ^ 2 = 76 * (246 * 1090 * 256 ^ 2) := by unfold M; exact_mod_cast norms_table
  refine (sum_le_sum fun a _ => sum_le_sum fun b _ => one a b).trans (le_of_eq ?_)
  simp only [sum_add_distrib, ← mul_sum, all, count]; norm_num
theorem zeroth {v : Parts} (m : v ∈ law.support) : ∑ k, diag (entries v) k ^ 2 + 2 * ∑ a, ∑ b, gram (off (entries v)) a b a b =
    179776560 + ∑ a, (749053 / 8 + 1) * dev v a + ∑ a, ∑ b, pairs a b * (dev v a * dev v b) := by
  set y := fun a => (entries v a : ℝ) ^ 2 with hy
  have one : ∑ k, diag (entries v) k ^ 2 = ∑ a, ∑ b, M a a b b * (y a * y b) := by
    simp only [diag, sq (∑ _, _), M_eq, sum_mul]
    simp only [mul_sum]
    rw [sum_comm]; refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]; exact sum_congr rfl fun b _ => sum_congr rfl fun k _ => by simp only [hy]; ring
  have two (a b) : M a a b b * (y a * y b) + 2 * gram (off (entries v)) a b a b = pairs a b * (y a * y b) + if b = a then y a else 0 := by
    rw [gram_off, pairs]
    by_cases h : a = b
    · subst h; simp only [or_self, if_true, M_unit]; linear_combination small m a
    · simp only [h, Ne.symm h, or_self, if_false, hy]; ring
  have three (a b) : pairs a b * (y a * y b) = pairs a b * (dev v a * dev v b) + (1 / 16 * dev v a * pairs a b +
      1 / 16 * dev v b * pairs b a + 1 / 256 * pairs a b) := by rw [sym_pairs.1 b a]; simp only [hy, dev]; ring
  have four : ∑ a, ∑ b, 1 / 16 * dev v b * pairs b a = ∑ a, ∑ b, 1 / 16 * dev v a * pairs a b := sum_comm
  have five (a) : y a = dev v a + 1 / 16 := by simp only [hy, dev]; ring
  rw [one, mul_sum, ← sum_add_distrib, sum_congr rfl fun a _ => by rw [mul_sum, ← sum_add_distrib, sum_congr rfl fun b _ => two a b]]
  simp only [three, sum_add_distrib, four, sum_ite_eq', mem_univ, if_true]
  simp only [five, ← mul_sum, pairs_row, sum_add_distrib, count, ← sum_mul]
  ring
theorem under_zero : Under (fun v => (∑ k, diag (entries v) k ^ 2 + 2 * ∑ a, ∑ b, gram (off (entries v)) a b a b - 178600000) ^ 2)
    (1176560 ^ 2 + 3600 * (749053 / 8 + 1) ^ 2 + 2 * (15 / 256) ^ 2 * (2 * 61440 ^ 2 + 8 * (76 * (246 * 1090 * 256 ^ 2)))) := by
  refine Under.mono ⟨by positivity, (mean_devs 1176560 (fun _ => 749053 / 8 + 1) sym_pairs).le⟩ (fun v m => le_of_eq ?_) ?_
  · rw [zeroth m]; ring
  · rw [count]; nlinarith [pairs_sq]

/-! ## Degree 2 -/
def others (b c a : Index) : ℝ := if a = b ∨ a = c then 0 else M a b a c
theorem second_eq (y) {b c : Index} (h : b ≠ c) : second (off y) (diag y) b c =
    (y b : ℝ) * y c * (4 * ∑ a, others b c a * (y a : ℝ) ^ 2 + 2 * ∑ a, M a a b c * (y a : ℝ) ^ 2) := by
  have one (a) : gram (off y) a b a c = (y b : ℝ) * y c * (others b c a * (y a : ℝ) ^ 2) := by
    rw [gram_off, others]; split_ifs <;> ring
  have two : ∑ k, diag y k * off y k b c = (y b : ℝ) * y c * ∑ a, M a a b c * (y a : ℝ) ^ 2 := by
    simp only [diag, off, if_neg h, M_eq, sum_mul, mul_sum]
    rw [sum_comm]; exact sum_congr rfl fun a _ => sum_congr rfl fun k _ => by ring
  rw [second, if_neg h, two]; simp only [one, ← mul_sum]; ring
theorem others_sum {b c : Index} (h : b ≠ c) : (∑ a, others b c a) ^ 2 ≤ 17 / 16 * (∑ a, M a b a c) ^ 2 + 68 * M b c b c := by
  have e (a) : others b c a = M a b a c - ((if a = b then M b b b c else 0) + if a = c then M c b c c else 0) := by
    unfold others
    by_cases p : a = b
    · subst p; simp [h]
    · by_cases q : a = c
      · subst q; simp [p]
      · simp [p, q]
  have p := M_le b b b c; have q := M_le c b c c
  rw [M_unit, one_mul] at p; rw [M_unit, mul_one, M_left c b c c, M_left c b c b, M_right b c c b] at q
  simp only [e, sum_sub_distrib, sum_add_distrib, sum_ite_eq', mem_univ, if_true]
  rw [M_left c b c c]
  nlinarith [split_sq (∑ a, M a b a c) (-(M b b b c + M b c c c)), sq_nonneg (M b b b c - M b c c c)]
def limit (b c : Index) : ℝ := (17 / 16) ^ 2 / 4096 * (if c = b then 0 else (∑ a, M a b a c) ^ 2) + 17 / 16 * 68 / 4096 * M b c b c +
  17 / 16 * 15 / 4096 * ∑ a, M a b a c ^ 2 + 17 * 15 / 64 * ∑ a, M a a b c ^ 2
theorem limit_pos (b c : Index) : 0 ≤ limit b c :=
  add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (by split_ifs; exacts [le_rfl, sq_nonneg _]))
    (mul_nonneg (by norm_num) (M_pos b c))) (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => sq_nonneg _)))
    (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => sq_nonneg _))
theorem under_second (b c : Index) : Under (fun v => second (off (entries v)) (diag (entries v)) b c ^ 2) (limit b c) := by
  by_cases h : b = c
  · exact (Under.const le_rfl).mono (fun v _ => by rw [second, if_pos h]; simp) (limit_pos b c)
  let G (y : Index → ℤ) : ℝ := (4 * ∑ a, others b c a * (y a : ℝ) ^ 2) ^ 2
  have free (i) (hi : i = b ∨ i = c) (y z) : G (update y i z) = G y := by
    refine congrArg (fun t => (4 * t) ^ 2) (sum_congr rfl fun a _ => ?_)
    by_cases e : a = i
    · rw [others, if_pos (e ▸ hi), zero_mul, zero_mul]
    · rw [update_of_ne e]
  have line (N : Index → ℝ) (t : ℝ) (v : Parts) :
      t * ∑ a, N a * (entries v a : ℝ) ^ 2 = t / 16 * ∑ a, N a + ∑ a, t * N a * dev v a := by
    simp only [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun a _ => by unfold dev; ring
  have one : Under (fun v => G (entries v)) _ :=
    (under_line (4 / 16 * ∑ a, others b c a) fun a => 4 * others b c a).mono (fun v _ => le_of_eq (by dsimp only [G]; rw [line])) le_rfl
  have two := ((one.pull (i := c) (free c (.inr rfl))).pull (i := b) (G := fun y => (y c : ℝ) ^ 2 * G y) fun y z => by
    rw [free b (.inl rfl), update_of_ne (Ne.symm h)]).times (c := 17 / 16) (by norm_num)
  have three := (under_line (2 / 16 * ∑ a, M a a b c) fun a => 2 * M a a b c).times (c := 17) (by norm_num)
  refine (two.add three).mono (fun v m => ?_) ?_
  · have sb := small m b; have sc := small m c
    have ub : (entries v b : ℝ) ^ 2 ≤ 1 := by nlinarith [sq_nonneg ((entries v b : ℝ) ^ 2 - 1)]
    have uc : (entries v c : ℝ) ^ 2 ≤ 1 := by nlinarith [sq_nonneg ((entries v c : ℝ) ^ 2 - 1)]
    rw [second_eq _ h, ← line, mul_pow, mul_pow]
    dsimp only [G]
    generalize 4 * ∑ a, others b c a * (entries v a : ℝ) ^ 2 = X
    generalize 2 * ∑ a, M a a b c * (entries v a : ℝ) ^ 2 = Y
    have w : (entries v b : ℝ) ^ 2 * (entries v c : ℝ) ^ 2 ≤ 1 := mul_le_one₀ ub (sq_nonneg _) uc
    nlinarith [mul_le_mul_of_nonneg_left (split_sq X Y) (mul_nonneg (sq_nonneg (entries v b : ℝ)) (sq_nonneg (entries v c : ℝ))),
      mul_le_mul_of_nonneg_right w (sq_nonneg Y)]
  · have s : ∑ a, (4 * others b c a) ^ 2 ≤ 16 * ∑ a, M a b a c ^ 2 := by
      rw [mul_sum]; refine sum_le_sum fun a _ => ?_
      unfold others; split_ifs
      · simp; positivity
      · exact le_of_eq (by ring)
    have t : ∑ a, (2 * M a a b c) ^ 2 = 4 * ∑ a, M a a b c ^ 2 := by rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
    rw [limit, if_neg (Ne.symm h), M_trace, t]
    nlinarith [others_sum h]
theorem limit_sum : ∑ b, ∑ c, limit b c = (17 / 16) ^ 2 / 4096 * (244 * (846 * 3970 * 256 ^ 3) - 61440 * 374528 ^ 2) +
    17 / 16 * 68 / 4096 * (61440 * 374528) + 17 / 16 * 15 / 4096 * (100 * (306 * 1270 * 256 ^ 2)) +
    17 * 15 / 64 * (28 * (66 * 190 * 256 ^ 2)) := by
  have r : ∑ b, ∑ c, (∑ a, M a b a c) ^ 2 = 244 * (846 * 3970 * 256 ^ 3) := by unfold M; exact_mod_cast rows_table
  have s : ∑ b, ∑ c, ∑ a, M a b a c ^ 2 = 100 * (306 * 1270 * 256 ^ 2) := by unfold M; exact_mod_cast shared_table
  have q : ∑ b, ∑ c, ∑ a, M a a b c ^ 2 = 28 * (66 * 190 * 256 ^ 2) := by unfold M; exact_mod_cast squared_table
  have k : ∑ b, ∑ c, M b c b c = 61440 * 374528 := by rw [sum_comm]; simp only [M_row, count]
  have e (b c) : (if c = b then 0 else (∑ a, M a b a c) ^ 2) = (∑ a, M a b a c) ^ 2 - if c = b then 374528 ^ 2 else 0 := by
    split_ifs with h
    · rw [h, M_row, sub_self]
    · rw [sub_zero]
  simp only [limit, sum_add_distrib, ← mul_sum, e, sum_sub_distrib, sum_ite_eq', mem_univ, if_true, r, s, q, k, count]

/-! ## Degree 4 -/
theorem under_fourth (a b c e : Index) : Under (fun v => fourth (off (entries v)) a b c e ^ 2)
    ((M a b c e + M a c b e + M a e b c) ^ 2 / 9 / 65536) := by
  by_cases h : Apart a b c e
  swap
  · exact (Under.const le_rfl).mono (fun v _ => by rw [fourth, if_neg h]; simp) (by positivity)
  obtain ⟨ab, ac, ae, bc, be, ce⟩ := id h
  set S := (M a b c e + M a c b e + M a e b c) ^ 2 / 9
  have p1 := (Under.const (B := S) (by positivity)).pull (i := e) (G := fun _ => S) fun _ _ => rfl
  have p2 := p1.pull (i := c) (G := fun y => (y e : ℝ) ^ 2 * S) fun y z => by rw [update_of_ne ce.symm]
  have p3 := p2.pull (i := b) (G := fun y => (y c : ℝ) ^ 2 * ((y e : ℝ) ^ 2 * S)) fun y z => by
    rw [update_of_ne bc.symm, update_of_ne be.symm]
  have p4 := p3.pull (i := a) (G := fun y => (y b : ℝ) ^ 2 * ((y c : ℝ) ^ 2 * ((y e : ℝ) ^ 2 * S))) fun y z => by
    rw [update_of_ne ab.symm, update_of_ne ac.symm, update_of_ne ae.symm]
  refine p4.mono (fun v _ => le_of_eq ?_) (le_of_eq (by ring))
  simp only [fourth, if_pos h, gram_off, ab, ac, ae, bc, be, ce, or_self, if_false, S]
  ring
theorem fourth_sum : ∑ a, ∑ b, ∑ c, ∑ e, (M a b c e + M a c b e + M a e b c) ^ 2 / 9 / 65536 ≤
    (3 * (388 * (1806 * 12610 * 256 ^ 3)) + 6 * (92 * (270 * 1130 * (2 * 256 ^ 2)))) / 9 / 65536 := by
  have : ∑ a, ∑ b, ∑ c, ∑ e, (inner table a b c e + inner table a c b e + inner table a e b c) ^ 2 ≤
      3 * (388 * (1806 * 12610 * 256 ^ 3)) + 6 * (92 * (270 * 1130 * (2 * 256 ^ 2))) := by
    rw [pairings, full_table]; linarith [cross_table]
  simp only [← sum_div]
  unfold M
  gcongr
  exact_mod_cast this

/-! ## The tail -/
theorem second_moment : mean law (fun v => .ofReal ((normValue v - 178600000) ^ 2)) ≤ .ofReal (46400000 ^ 2 / 39) := by
  have all := (under_zero.add (((Under.sum univ fun b => Under.sum univ fun c => under_second b c)).times (c := 2) zero_le_two)).add
    ((Under.sum univ fun a => Under.sum univ fun b => Under.sum univ fun c => Under.sum univ fun e => under_fourth a b c e).times
      (c := 24) (by norm_num))
  simp only [norm_value]
  rw [flip fun y => .ofReal ((value y - 178600000) ^ 2)]
  simp only [value_signs _ _ fun a => sgn_cases _, mean_signs _ (sym_second _ (sym_off _)) (sym_fourth (sym_off _))]
  refine all.2.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [limit_sum]
  linarith [fourth_sum]
theorem norm_rare : mean law (fun v => ind (15000 ^ 2 < normValue v)) ≤ .ofReal (1 / 39) := by
  have m := (markov law (fun v => .ofReal ((normValue v - 178600000) ^ 2)) (.ofReal (46400000 ^ 2))).trans second_moment
  have cast {x : ℤ} (h : 15000 ^ 2 < x) : (46400000 : ℝ) ^ 2 ≤ (x - 178600000) ^ 2 := by
    have : (15000 : ℝ) ^ 2 ≤ x := by exact_mod_cast h.le
    exact pow_le_pow_left₀ (by norm_num) (by linarith) 2
  refine (mean_ind_mono _ fun v _ h => ENNReal.ofReal_le_ofReal (cast h)).trans ?_
  refine (ENNReal.mul_le_mul_iff_right (a := .ofReal (46400000 ^ 2)) (by positivity) ENNReal.ofReal_ne_top).1 (m.trans ?_)
  rw [← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)
end Graupel.Keygen.Whole.BitRate.Tail
