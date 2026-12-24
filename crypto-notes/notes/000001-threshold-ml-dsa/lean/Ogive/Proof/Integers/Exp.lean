import Ogive.Proof.Integers.ExpSeries
/-! # The error of Exp -/
noncomputable section
namespace Ogive.Ints.Fx
open scoped Nat

/-- A squaring doubles a relative error. -/
theorem squares_rel {ε z : ℝ} {v : ℕ} (h : Rel (ε - 1 / 2 ^ 100) v (Real.exp z)) (h0 : 1 / 2 ^ 100 ≤ ε) :
    ∀ s : ℕ, 2 ^ s * ε ≤ 1 / 2 ^ 60 → 2 ^ s * |z| ≤ 3 → Rel (2 ^ s * ε - 1 / 2 ^ 100) ((fun p => mul p p)^[s] v) (Real.exp (2 ^ s * z))
  | 0, _, _ => by simpa using h
  | s + 1, a, b => by
    have one : (1 : ℝ) ≤ 2 ^ s := one_le_pow₀ one_le_two
    have z0 := abs_nonneg z
    rw [pow_succ] at a b
    have ih := squares_rel h h0 s (by nlinarith) (by nlinarith)
    have e : 0 ≤ 2 ^ s * ε - 1 / 2 ^ 100 ∧ 2 ^ s * ε - 1 / 2 ^ 100 ≤ (1 : ℝ) / 2 ^ 60 := ⟨by nlinarith, by nlinarith⟩
    have j : Real.exp (2 ^ s * z) * Real.exp (2 ^ s * z) = Real.exp (2 ^ (s + 1) * z) := by rw [← Real.exp_add]; congr 1; ring
    have big : 1 / 2 ^ 20 ≤ Real.exp (2 ^ (s + 1) * z) := by
      have l : -3 ≤ 2 ^ (s + 1) * z := by rw [pow_succ]; nlinarith [neg_abs_le z]
      refine le_trans ?_ (Real.exp_le_exp.2 l)
      have : Real.exp 3 ≤ 2 ^ 20 := by
        rw [show (3 : ℝ) = (3 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
        exact (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le 3).trans (by norm_num)
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (Real.exp_pos _) this
    have := ih.mul ih (Real.exp_pos _).le (Real.exp_pos _).le e e (j ▸ big)
    rw [j] at this
    rw [Function.iterate_succ_apply']
    convert this using 1
    ring
/-- A small move of the argument. -/
theorem Rel.move {ε z y : ℝ} {v : ℕ} (h : Rel ε v (Real.exp z)) (e0 : 0 ≤ ε) (e1 : ε ≤ 1) (d : |z - y| ≤ 1 / 2 ^ 110) :
    Rel (ε + 1 / 2 ^ 108) v (Real.exp y) := by
  have a := (Real.abs_exp_sub_one_le (d.trans (by norm_num))).trans (mul_le_mul_of_nonneg_left d zero_le_two)
  have j : Real.exp z = Real.exp y * Real.exp (z - y) := by rw [← Real.exp_add]; congr 1; ring
  have p := Real.exp_pos y
  obtain ⟨a1, a2⟩ := abs_le.1 a
  have hi := h.le; have lo := h.ge
  rw [j] at hi lo
  have u : Real.exp (z - y) * (1 + ε) ≤ 1 + (ε + 1 / 2 ^ 108) := by nlinarith
  have l : 1 - (ε + 1 / 2 ^ 108) ≤ Real.exp (z - y) * (1 - ε) := by nlinarith
  exact abs_le.2 ⟨by nlinarith [mul_le_mul_of_nonneg_left l p.le], by nlinarith [mul_le_mul_of_nonneg_left u p.le]⟩
theorem rest_nonneg {c : ℝ} (h : 0 ≤ c) (n : ℕ) : 0 ≤ rest c n := by unfold rest; positivity
theorem exp_rel {x s n : ℕ} {y c ε : ℝ} (h : (x : ℝ) / 2 ^ 127 ≤ c) (hc : c ≤ 1 / 8) (hs : 2 ^ s * c ≤ 3) (hε : ε ≤ 1 / 2 ^ 60)
    (num : 2 ^ s * (8 / 7 * (1 / 2 ^ 121 + rest c n) + 1 / 2 ^ 100) ≤ ε - 1 / 2 ^ 108)
    (hy : |2 ^ s * (x : ℝ) / 2 ^ 127 - y| ≤ 1 / 2 ^ 110) :
    Rel ε (Exp x s n).1 (Real.exp y) ∧ Rel ε (Exp x s n).2 (Real.exp (-y)) := by
  have x0 : (0 : ℝ) ≤ x / 2 ^ 127 := by positivity
  have r0 := rest_nonneg (x0.trans h) n
  have one : (1 : ℝ) ≤ 2 ^ s := one_le_pow₀ one_le_two
  have key (v : ℕ) (z w : ℝ) (hz : |z| ≤ c) (hv : |(v : ℝ) / 2 ^ 127 - Real.exp z| ≤ 1 / 2 ^ 121 + rest c n)
      (hw : |2 ^ s * z - w| ≤ 1 / 2 ^ 110) : Rel ε ((fun p => mul p p)^[s] v) (Real.exp w) := by
    have l : 7 / 8 ≤ Real.exp z := by linarith [Real.add_one_le_exp z, neg_abs_le z]
    have a : Rel (8 / 7 * (1 / 2 ^ 121 + rest c n) + 1 / 2 ^ 100 - 1 / 2 ^ 100) v (Real.exp z) := hv.trans (by nlinarith)
    have b := squares_rel a (by linarith) s (by linarith) ((mul_le_mul_of_nonneg_left hz (by positivity)).trans hs)
    exact (b.move (by nlinarith) (by linarith) hw).mono (Real.exp_pos _).le (by linarith)
  obtain ⟨p, m⟩ := starts_near h hc n
  rw [exp_eq]
  rw [mul_div_assoc] at hy
  exact ⟨key _ _ _ (by rwa [abs_of_nonneg x0]) p hy,
    key _ _ _ (by rwa [abs_neg, abs_of_nonneg x0]) m (by rwa [mul_neg, neg_sub_neg, abs_sub_comm])⟩

/-- The six forms of Exp in Round: the squarings, the turns, a bound on the argument, and the error in the unit 2^-80. -/
def forms : List (ℕ × ℕ × ℝ × ℕ) :=
  [(5, 7, 2.56, 1), (0, 7, 1 / 2 ^ 9, 1), (4, 7, 0.32, 1), (4, 5, 0.64, 1), (4, 4, 0.32, 75), (0, 3, 1 / 2 ^ 9, 1)]
theorem exp_near {x s n k : ℕ} {y b : ℝ} (hm : (s, n, b, k) ∈ forms) (yb : y ≤ b) (hy : |2 ^ s * (x : ℝ) / 2 ^ 127 - y| ≤ 1 / 2 ^ 110) :
    Rel (k / 2 ^ 80) (Exp x s n).1 (Real.exp y) ∧ Rel (k / 2 ^ 80) (Exp x s n).2 (Real.exp (-y)) := by
  have up := (abs_le.1 hy).2
  simp only [forms, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
  rcases hm with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩
  · exact exp_rel (c := 0.081) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num [rest, Nat.factorial]) hy
  · exact exp_rel (c := 0.002) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num [rest, Nat.factorial]) hy
  · exact exp_rel (c := 0.0201) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num [rest, Nat.factorial]) hy
  · exact exp_rel (c := 0.0401) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num [rest, Nat.factorial]) hy
  · exact exp_rel (c := 0.0201) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num [rest, Nat.factorial]) hy
  · exact exp_rel (c := 0.002) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num [rest, Nat.factorial]) hy
end Ogive.Ints.Fx
