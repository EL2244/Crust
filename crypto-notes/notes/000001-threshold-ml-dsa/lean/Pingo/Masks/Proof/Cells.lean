import Pingo.Masks.Proof.Linear
/-! # The second-order term of the moment, cell by cell -/
noncomputable section
namespace Pingo.Masks.Proof
open Finset Real Classical

/-! ## Taylor bounds -/

theorem exp_small {z : ℝ} (h : |z| ≤ 1 / 1000) : exp z ≤ 1 + z + 0.501 * z ^ 2 := by
  have b := (abs_le.1 (Real.exp_bound (x := z) (by linarith) (n := 3) (by norm_num))).2
  simp only [sum_range_succ, range_zero, sum_empty, Nat.factorial] at b
  have e : |z| ^ 3 = |z| * z ^ 2 := by rw [← sq_abs]; ring
  rw [e] at b
  norm_num at b
  nlinarith [sq_nonneg z, abs_nonneg z, mul_le_mul_of_nonneg_right h (sq_nonneg z)]

theorem exp_two {z : ℝ} (h : |z| ≤ 2) : exp z ≤ 1 + z + 1.5 * z ^ 2 := by
  obtain ⟨w, rfl⟩ : ∃ w, z = w + w := ⟨z / 2, by ring⟩
  have h1 : |w| ≤ 1 := by rw [← two_mul, abs_mul, abs_two] at h; linarith
  have b := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le h1)).2
  obtain ⟨l, u⟩ := abs_le.1 h1
  have : exp w * exp w ≤ (1 + w + w ^ 2) * (1 + w + w ^ 2) :=
    mul_self_le_mul_self (exp_pos w).le (by linarith)
  have w2 : w ^ 2 ≤ 1 := by nlinarith
  rw [exp_add]
  nlinarith [sq_nonneg w, mul_le_mul_of_nonneg_left u (sq_nonneg w), mul_le_mul_of_nonneg_left w2 (sq_nonneg w)]

theorem term_le {q q' a C : ℝ} (hq : 0 < q) (hq' : 0 ≤ q') (ha : 0 < a)
    (h : exp (a * (q' - q) / q) ≤ 1 + a * (q' - q) / q + C * (a * (q' - q) / q) ^ 2) :
    q' ^ a / q ^ (a - 1) - q - a * (q' - q) ≤ C * a ^ 2 * ((q' - q) ^ 2 / q) := by
  have e : q' ^ a / q ^ (a - 1) = q * (q' / q) ^ a := by
    rw [div_rpow hq' hq.le, rpow_sub_one hq.ne']; field_simp
  have l : (q' / q) ^ a ≤ exp (a * (q' - q) / q) := by
    rw [show a * (q' - q) / q = (q' / q - 1) * a by field_simp, exp_mul]
    exact rpow_le_rpow (by positivity) (by linarith [add_one_le_exp (q' / q - 1)]) ha.le
  have := mul_le_mul_of_nonneg_left (l.trans h) hq.le
  rw [e]
  calc _ ≤ q * (1 + a * (q' - q) / q + C * (a * (q' - q) / q) ^ 2) - q - a * (q' - q) := by linarith
    _ = _ := by field_simp; ring

/-! ## Sums of inverses along a line -/

theorem tele_pos {A s : ℝ} (hA : 0 < A) (hs : 0 ≤ s) (n : ℕ) :
    ∑ x ∈ range n, s ^ 2 / (A + s * (x + 1)) ≤ s * log ((A + s * n) / A) := by
  induction n with
  | zero => simp [hA.ne']
  | succ n ih =>
    have p0 : 0 < A + s * n := by positivity
    have p1 : 0 < A + s * (n + 1) := by positivity
    have l := one_sub_inv_le_log_of_pos (div_pos p1 p0)
    rw [show 1 - ((A + s * (n + 1)) / (A + s * n))⁻¹ = s / (A + s * (n + 1)) by field_simp; ring,
      log_div p1.ne' p0.ne'] at l
    have := mul_le_mul_of_nonneg_left l hs
    rw [sum_range_succ, Nat.cast_succ, log_div p1.ne' hA.ne']
    rw [log_div p0.ne' hA.ne'] at ih
    rw [← mul_div_assoc, ← sq] at this
    linarith

theorem tele_pos' {A s : ℝ} (hA : 0 < A) (hs : 0 ≤ s) (n : ℕ) :
    ∑ x ∈ range n, s ^ 2 / (A + s * (x + 1)) ≤ s * log ((A + s * (n + 1)) / A) :=
  (tele_pos hA hs n).trans (by gcongr; linarith)

theorem tele {A s : ℝ} {n : ℕ} (hA : 0 < A) (hB : 0 < A + s * (n + 1)) :
    ∑ x ∈ range n, s ^ 2 / (A + s * (x + 1)) ≤ s * log ((A + s * (n + 1)) / A) := by
  rcases le_total 0 s with hs | hs
  · exact tele_pos' hA hs n
  · have t := tele_pos' hB (neg_nonneg.2 hs) n
    rw [show A + s * (n + 1) + -s * (n + 1) = A by ring, neg_mul, ← mul_neg, ← log_inv, inv_div, ← sum_range_reflect] at t
    refine le_of_eq_of_le (sum_congr rfl fun x hx => ?_) t
    have := mem_range.1 hx
    rw [neg_sq, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    congr 1; push_cast; ring

theorem sum_cell {A s : ℝ} {W d l : ℕ} (hl : l < d) (hW : 2 * d ≤ W) (h0 : 0 < A + s * l) (h1 : 0 < A + s * (W - l)) :
    ∑ x ∈ range W, (if d ≤ x ∧ x + d ≤ W then s ^ 2 / (A + s * x) else 0) ≤ s * log ((A + s * (W - l)) / (A + s * l)) := by
  obtain ⟨n, hn⟩ : ∃ n, W = l + (n + 1) + l := ⟨W - 2 * l - 1, by omega⟩
  have e : (W : ℝ) = l + (n + 1) + l := by exact_mod_cast hn
  have t := tele (A := A + s * l) (s := s) (n := n) h0 (by rw [e] at h1; linarith)
  rw [show A + s * l + s * (n + 1) = A + s * (W - l) by rw [e]; ring] at t
  refine le_trans ?_ t
  rw [← sum_filter]
  calc _ ≤ ∑ x ∈ Ico (l + 1) (l + 1 + n), s ^ 2 / (A + s * x) := by
        refine sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun x hx _ => div_nonneg (sq_nonneg s) ?_
        · simp only [mem_filter, mem_range, mem_Ico] at hx ⊢; omega
        · have a : (l : ℝ) ≤ x := by exact_mod_cast (show l ≤ x by have := mem_Ico.1 hx; omega)
          have b : (x : ℝ) ≤ W - l := by
            rw [le_sub_iff_add_le]; exact_mod_cast (show x + l ≤ W by have := mem_Ico.1 hx; omega)
          rcases le_total 0 s with hs | hs <;> nlinarith
    _ = _ := by
        rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
        exact sum_congr rfl fun x _ => by congr 1; push_cast; ring

/-! ## Single points -/

theorem four_pow (k : ℕ) : (4 : ℝ) ^ k = 2 ^ k * 2 ^ k := by rw [← mul_pow]; norm_num

/-- The term of the moment at `s`, less its part of first order. -/
def gap (k : ℕ) (a : ℝ) (D s : ℤ) : ℝ := pr k (s - D) ^ a / pr k s ^ (a - 1) - pr k s - a * (pr k (s - D) - pr k s)

theorem pr_knot (k c : ℕ) {z : ℤ} (hz : |z| ≤ 2 ^ k) : pr k (2 ^ k * ((c + 1 : ℕ) - 17) + z) * 4 ^ k =
    knot (c + 1) * 2 ^ k + (max (z : ℝ) 0 * (knot (c + 2) - knot (c + 1)) + max (-z : ℝ) 0 * (knot c - knot (c + 1))) := by
  obtain ⟨l, u⟩ := abs_le.1 hz
  rcases le_total 0 z with h | h
  · have h' : (0 : ℝ) ≤ z := by exact_mod_cast h
    rw [pr_cell k (c + 1) h u, max_eq_left h', max_eq_right (by linarith)]
    field_simp; ring
  · have h' : (z : ℝ) ≤ 0 := by exact_mod_cast h
    rw [show (2 : ℤ) ^ k * ((c + 1 : ℕ) - 17) + z = 2 ^ k * (c - 17) + (2 ^ k + z) by push_cast; ring,
      pr_cell k c (by linarith) (by linarith), max_eq_right h', max_eq_left (by linarith)]
    push_cast; field_simp; ring

theorem two_slopes {u v M z z' : ℝ} (hu : |u| ≤ M) (hv : |v| ≤ M) :
    |max z 0 * u + max (-z) 0 * v - (max z' 0 * u + max (-z') 0 * v)| ≤ M * |z - z'| := by
  have e : |max z 0 - max z' 0| + |max (-z) 0 - max (-z') 0| ≤ |z - z'| := by
    simp only [max_def, abs]; split_ifs <;> linarith
  calc _ = |(max z 0 - max z' 0) * u + (max (-z) 0 - max (-z') 0) * v| := by congr 1; ring
    _ ≤ |max z 0 - max z' 0| * M + |max (-z) 0 - max (-z') 0| * M := by
        refine (abs_add_le ..).trans ?_
        rw [abs_mul, abs_mul]; gcongr
    _ ≤ _ := by nlinarith [(abs_nonneg u).trans hu]

variable {k d : ℕ} {a : ℝ} {D : ℤ}

theorem gap_knot (hd : 2 ^ k = 2 ^ 39 * d) (a0 : 0 < a) (a1 : a ≤ 2 ^ 12) (hD : |D| ≤ d) {c : ℕ} (hc : c ≤ 32) {z : ℤ}
    (hz : |z| ≤ d) : gap k a D (2 ^ k * ((c + 1 : ℕ) - 17) + z) ≤ a ^ 2 * D ^ 2 * (992 / (2 ^ k * 4 ^ k)) := by
  have wz : (2 : ℤ) ^ k = 2 ^ 39 * d := by exact_mod_cast hd
  have wr : (2 : ℝ) ^ k = 2 ^ 39 * d := by exact_mod_cast hd
  have W0 : (0 : ℝ) < 2 ^ k := by positivity
  have F0 : (0 : ℝ) < 4 ^ k := by positivity
  have Dr : |(D : ℝ)| ≤ d := by exact_mod_cast hD
  have zr : |(z : ℝ)| ≤ d := by exact_mod_cast hz
  have K0 : 0 < knot (c + 1) := knot_pos (by omega) (by omega)
  have hu : |knot (c + 2) - knot (c + 1)| ≤ 31 * knot (c + 1) :=
    abs_le.2 ⟨by linarith [knot_nonneg (c + 2)], by linarith [knot_up (c := c + 1) (by omega) (by omega)]⟩
  have hv : |knot c - knot (c + 1)| ≤ 31 * knot (c + 1) := abs_le.2 ⟨by linarith [knot_nonneg c], by linarith [knot_down hc]⟩
  have e1 := pr_knot k c (z := z) (by omega)
  have e2 := pr_knot k c (z := z - D) (by have := abs_sub z D; omega)
  have l1 := two_slopes (z := z) (z' := 0) hu hv
  have l2 := two_slopes (z := (z - D : ℤ)) (z' := z) hu hv
  rw [gap, add_sub_assoc]
  generalize pr k (2 ^ k * ((c + 1 : ℕ) - 17) + z) = q at *
  have q'0 := pr_nonneg k (2 ^ k * ((c + 1 : ℕ) - 17) + (z - D))
  generalize pr k (2 ^ k * ((c + 1 : ℕ) - 17) + (z - D)) = q' at *
  have K1 := knot_le_one (c + 1)
  generalize knot (c + 1) = K at *
  have b1 : 31 / 32 * K * 2 ^ k ≤ q * 4 ^ k := by
    simp only [neg_zero, max_self, zero_mul, add_zero, sub_zero] at l1
    have := (abs_le.1 l1).1
    have d0 : (0 : ℝ) ≤ d := d.cast_nonneg
    nlinarith [mul_le_mul_of_nonneg_left zr K0.le, mul_nonneg K0.le d0]
  have b2 : |q' - q| * 4 ^ k ≤ 31 * K * |(D : ℝ)| := by
    rw [← abs_of_pos F0, ← abs_mul, sub_mul, e1, e2, add_sub_add_left_eq_sub]
    refine l2.trans (le_of_eq ?_)
    push_cast; rw [sub_sub_cancel_left, abs_neg]
  have q0 : 0 < q := (mul_pos_iff_of_pos_right F0).1 (lt_of_lt_of_le (by positivity) b1)
  have b3 : |q' - q| / q ≤ 32 * |(D : ℝ)| / 2 ^ k := by
    rw [div_le_div_iff₀ q0 W0]
    refine le_of_mul_le_mul_right ?_ F0
    nlinarith [mul_le_mul_of_nonneg_right b2 W0.le, mul_le_mul_of_nonneg_left b1 (abs_nonneg (D : ℝ))]
  refine (term_le q0 q'0 a0 (exp_small ?_)).trans ?_
  · rw [mul_div_assoc, abs_mul, abs_of_pos a0, abs_div, abs_of_pos q0]
    calc a * (|q' - q| / q) ≤ 2 ^ 12 * (32 * d / 2 ^ k) :=
          mul_le_mul a1 (b3.trans (by gcongr)) (by positivity) (by positivity)
      _ ≤ _ := by rw [← mul_div_assoc, div_le_iff₀ W0, wr]; nlinarith [d.cast_nonneg (α := ℝ)]
  · have b4 : (q' - q) ^ 2 / q ≤ D ^ 2 * (992 / (2 ^ k * 4 ^ k)) :=
      calc (q' - q) ^ 2 / q = |q' - q| * (|q' - q| / q) := by rw [← sq_abs]; ring
        _ ≤ (31 * 1 * |(D : ℝ)| / 4 ^ k) * (32 * |(D : ℝ)| / 2 ^ k) := by
            gcongr; rw [le_div_iff₀ F0]; exact b2.trans (by gcongr)
        _ = _ := by rw [← sq_abs (D : ℝ)]; field_simp; ring
    have : 0 ≤ (q' - q) ^ 2 / q := by positivity
    nlinarith [mul_le_mul_of_nonneg_left b4 (sq_nonneg a), mul_nonneg (sq_nonneg a) this]

/-- The slope of the masses in the cell that begins at knot `c`. -/
def slope (k c : ℕ) : ℝ := (knot (c + 1) - knot c) / 4 ^ k

theorem pr_line (k c : ℕ) {x : ℤ} (h0 : 0 ≤ x) (h1 : x ≤ 2 ^ k) :
    pr k (2 ^ k * (c - 17) + x) = knot c / 2 ^ k + slope k c * x := by
  rw [pr_cell k c h0 h1, slope, four_pow]; field_simp; ring

theorem gap_mid (hd : 2 ^ k = 2 ^ 39 * d) (a0 : 0 < a) (hD : |D| ≤ d) (c : ℕ) {x : ℕ} (x0 : d ≤ x) (x1 : x + d ≤ 2 ^ k)
    {r C : ℝ} (hC : ∀ z, |z| ≤ r → exp z ≤ 1 + z + C * z ^ 2) (q0 : 0 < knot c / 2 ^ k + slope k c * x)
    (hr : a * (d * |slope k c|) ≤ r * (knot c / 2 ^ k + slope k c * x)) :
    gap k a D (2 ^ k * (c - 17) + x) ≤ a ^ 2 * D ^ 2 * (C * (slope k c ^ 2 / (knot c / 2 ^ k + slope k c * x))) := by
  have x1' : (x : ℤ) + d ≤ 2 ^ k := by exact_mod_cast x1
  have Dr : |(D : ℝ)| ≤ d := by exact_mod_cast hD
  obtain ⟨l, u⟩ := abs_le.1 hD
  have e1 := pr_line k c (x := x) (by omega) (by omega)
  have e2 := pr_line k c (x := x - D) (by omega) (by omega)
  have q'0 := pr_nonneg k (2 ^ k * (c - 17) + (x - D))
  rw [gap, add_sub_assoc, e1]
  rw [e2] at q'0 ⊢
  push_cast at *
  have e : knot c / 2 ^ k + slope k c * (x - D) - (knot c / 2 ^ k + slope k c * x) = -(D * slope k c) := by ring
  refine (term_le q0 q'0 a0 (hC _ ?_)).trans (le_of_eq ?_)
  · rw [e, abs_div, abs_of_pos q0, div_le_iff₀ q0, abs_mul, abs_of_pos a0, abs_neg, abs_mul]
    exact le_trans (by gcongr) hr
  · rw [e]; ring

end Pingo.Masks.Proof
