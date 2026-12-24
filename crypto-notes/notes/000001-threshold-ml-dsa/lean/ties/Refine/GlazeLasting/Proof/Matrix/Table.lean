import Refine.GlazeLasting.Statement.Matrix
/-! # The table is that of its Gaussian

Bounds on 2^200 exp(-x^2 / 32768) from below and above follow one another by the steps 2 x + 1. -/
noncomputable section
namespace Refine.GlazeLasting.Matrix.Table
open Finset Real

def q : ℝ := exp (-1 / 32768)
theorem q_pos : 0 < q := exp_pos _
theorem q_lt : q < 1 := exp_lt_one_iff.2 (by norm_num)
theorem rho_eq (x : ℕ) : exp (-(x : ℝ) ^ 2 / (2 * 128 ^ 2)) = q ^ (x ^ 2) := by rw [q, ← exp_nat_mul]; congr 1; push_cast; ring
def low : ℕ := 1606889005149963793482296990399392238882171802764744436905639
def high : ℕ := low + 2 ^ 90
theorem q_near : (low : ℝ) ≤ 2 ^ 200 * q ∧ 2 ^ 200 * q ≤ high := by
  have := abs_le.1 (exp_bound (x := -1 / 32768) (by norm_num [abs_le]) (n := 8) (by norm_num))
  simp only [sum_range_succ, range_zero, sum_empty, Nat.factorial, show |(-1 / 32768 : ℝ)| = 1 / 32768 by norm_num [abs_of_neg]] at this
  unfold q high low
  constructor <;> norm_num at this ⊢ <;> linarith [this.1, this.2]
/-- The values r, with the step s and its factor m, each product cut to 200 bits and raised by up. -/
def run (up m : ℕ) : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | n + 1, r, s => r :: run up m n (r * s / 2 ^ 200 + up) (s * m / 2 ^ 200 + up)
theorem run_length (up m) : ∀ n r s, (run up m n r s).length = n
  | 0, _, _ => rfl
  | n + 1, _, _ => by rw [run, List.length_cons, run_length]
theorem cut_le {a b : ℕ} {u v : ℝ} (ha : (a : ℝ) ≤ 2 ^ 200 * u) (hb : (b : ℝ) ≤ 2 ^ 200 * v) : ((a * b / 2 ^ 200 + 0 : ℕ) : ℝ) ≤ 2 ^ 200 * (u * v) := by
  refine (Nat.cast_div_le (m := a * b) (n := 2 ^ 200)).trans ?_
  have := mul_le_mul ha hb (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans ha)
  rw [div_le_iff₀ (by positivity)]; push_cast; nlinarith
theorem le_cut {a b : ℕ} {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (ha : 2 ^ 200 * u ≤ a) (hb : 2 ^ 200 * v ≤ b) : 2 ^ 200 * (u * v) ≤ ((a * b / 2 ^ 200 + 1 : ℕ) : ℝ) := by
  have h : ((a * b : ℕ) : ℝ) < ((a * b / 2 ^ 200 + 1) * 2 ^ 200 : ℕ) := Nat.cast_lt.2 (by rw [mul_comm (_ + 1)]; exact Nat.lt_mul_div_succ _ (by positivity))
  have := mul_le_mul ha hb (by positivity) (Nat.cast_nonneg _)
  rw [Nat.cast_mul, Nat.cast_mul] at h
  have p : ((2 ^ 200 : ℕ) : ℝ) = 2 ^ 200 := by norm_num
  rw [p] at h
  exact le_of_mul_le_mul_right (by nlinarith) (show (0 : ℝ) < 2 ^ 200 by positivity)
theorem steps (x : ℕ) : q ^ ((x + 1) ^ 2) = q ^ (x ^ 2) * q ^ (2 * x + 1) ∧ q ^ (2 * (x + 1) + 1) = q ^ (2 * x + 1) * (q * q) := ⟨by ring, by ring⟩
theorem run_le {m : ℕ} (hm : (m : ℝ) ≤ 2 ^ 200 * (q * q)) : ∀ n x (r s : ℕ), (r : ℝ) ≤ 2 ^ 200 * q ^ (x ^ 2) → (s : ℝ) ≤ 2 ^ 200 * q ^ (2 * x + 1) →
    ∀ i < n, ((run 0 m n r s)[i]! : ℝ) ≤ 2 ^ 200 * q ^ ((x + i) ^ 2)
  | n + 1, _, _, _, hr, _, 0, _ => hr
  | n + 1, x, r, s, hr, hs, i + 1, h => by
    have := run_le hm n (x + 1) _ _ ((steps x).1 ▸ cut_le hr hs) ((steps x).2 ▸ cut_le hs hm) i (by omega)
    rwa [Nat.add_assoc, Nat.add_comm 1] at this
theorem le_run {m : ℕ} (hm : 2 ^ 200 * (q * q) ≤ m) : ∀ n x (r s : ℕ), 2 ^ 200 * q ^ (x ^ 2) ≤ r → 2 ^ 200 * q ^ (2 * x + 1) ≤ s →
    ∀ i < n, 2 ^ 200 * q ^ ((x + i) ^ 2) ≤ ((run 1 m n r s)[i]! : ℝ)
  | n + 1, _, _, _, hr, _, 0, _ => hr
  | n + 1, x, r, s, hr, hs, i + 1, h => by
    have p (k : ℕ) := (pow_pos q_pos k).le
    have := le_run hm n (x + 1) _ _ ((steps x).1 ▸ le_cut (p _) (p _) hr hs) ((steps x).2 ▸ le_cut (p _) (mul_pos q_pos q_pos).le hs hm) i (by omega)
    rwa [Nat.add_assoc, Nat.add_comm 1] at this
def lows (n : ℕ) : List ℕ := run 0 (low * low / 2 ^ 200 + 0) n (2 ^ 200) low
def highs (n : ℕ) : List ℕ := run 1 (high * high / 2 ^ 200 + 1) n (2 ^ 200) high
theorem between {n i} (h : i < n) : ((lows n)[i]! : ℝ) ≤ 2 ^ 200 * q ^ (i ^ 2) ∧ 2 ^ 200 * q ^ (i ^ 2) ≤ (highs n)[i]! := by
  have a := run_le (cut_le q_near.1 q_near.1) n 0 (2 ^ 200) low (by norm_num) (by simpa using q_near.1) i h
  have b := le_run (le_cut q_pos.le q_pos.le q_near.2 q_near.2) n 0 (2 ^ 200) high (by norm_num) (by simpa using q_near.2) i h
  rw [Nat.zero_add] at a b
  exact ⟨a, b⟩
theorem sum_get : ∀ l : List ℕ, (l.sum : ℝ) = ∑ i ∈ range l.length, (l[i]! : ℝ)
  | [] => by simp
  | a :: l => by rw [List.length_cons, sum_range_succ', List.sum_cons, Nat.cast_add, sum_get l, add_comm]; rfl

theorem summable : Summable fun n : ℕ => q ^ (n ^ 2) :=
  .of_nonneg_of_le (fun _ => (pow_pos q_pos _).le) (fun n => pow_le_pow_of_le_one q_pos.le q_lt.le (by nlinarith)) (summable_geometric_of_lt_one q_pos.le q_lt)
theorem whole : ∑' x : ℤ, exp (-(x : ℝ) ^ 2 / (2 * 128 ^ 2)) = 2 * ∑' n : ℕ, q ^ (n ^ 2) - 1 := by
  have a : (fun n : ℕ => exp (-((n : ℤ) : ℝ) ^ 2 / (2 * 128 ^ 2))) = fun n => q ^ (n ^ 2) := funext fun n => by rw [← rho_eq]; simp
  have b : (fun n : ℕ => exp (-((-(n + 1) : ℤ) : ℝ) ^ 2 / (2 * 128 ^ 2))) = fun n => q ^ ((n + 1) ^ 2) := funext fun n => by
    rw [← rho_eq]; push_cast; rw [neg_sq]
  have s1 := (summable_nat_add_iff 1).2 summable
  rw [tsum_of_nat_of_neg_add_one (f := fun x : ℤ => exp (-(x : ℝ) ^ 2 / (2 * 128 ^ 2))) (a ▸ summable) (b ▸ s1), a, b, summable.tsum_eq_zero_add]
  simp; ring
theorem tail : ∑' n : ℕ, q ^ ((n + 1300) ^ 2) ≤ 15 * q ^ (1300 ^ 2) := by
  have r : q ^ 2600 ≤ 14 / 15 := by
    have := add_one_le_exp (2600 / 32768)
    rw [q, ← exp_nat_mul, show ((2600 : ℕ) : ℝ) * (-1 / 32768) = -(2600 / 32768) by norm_num, exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
    linarith
  have g := hasSum_geometric_of_lt_one (r := 14 / 15) (by norm_num) (by norm_num)
  refine (((summable_nat_add_iff 1300).2 summable).tsum_le_tsum (fun n => ?_) (g.summable.mul_right (q ^ (1300 ^ 2)))).trans ?_
  · calc q ^ ((n + 1300) ^ 2) ≤ q ^ (2600 * n + 1300 ^ 2) := pow_le_pow_of_le_one q_pos.le q_lt.le (by rw [show (n + 1300) ^ 2 = 2600 * n + 1300 ^ 2 + n ^ 2 by ring]; exact Nat.le_add_right _ _)
      _ ≤ (14 / 15) ^ n * q ^ (1300 ^ 2) := by
        rw [pow_add, pow_mul]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (pow_pos q_pos _).le r n) (pow_pos q_pos _).le
  · rw [tsum_mul_right, g.tsum_eq]; norm_num
def below : ℕ := 2 * (lows 1300).sum - 2 ^ 200
def above : ℕ := 2 * ((highs 1300).sum + 15 * (highs (1300 + 1))[1300]!) - 2 ^ 200
theorem sizes : 2 ^ 200 ≤ (lows 1300).sum ∧ 2 ^ 200 ≤ (highs 1300).sum := by decide +kernel
theorem sums (n) : ((lows n).sum : ℝ) ≤ 2 ^ 200 * ∑ i ∈ range n, q ^ (i ^ 2) ∧ 2 ^ 200 * ∑ i ∈ range n, q ^ (i ^ 2) ≤ ((highs n).sum : ℝ) := by
  rw [sum_get, sum_get, lows, highs, run_length, run_length, mul_sum]
  exact ⟨sum_le_sum fun i h => (between (mem_range.1 h)).1, sum_le_sum fun i h => (between (mem_range.1 h)).2⟩
theorem joined {x y z : ℕ} {H T r : ℝ} (s : 2 ^ 200 ≤ x ∧ 2 ^ 200 ≤ y) (a : (x : ℝ) ≤ 2 ^ 200 * H ∧ 2 ^ 200 * H ≤ y) (c : 2 ^ 200 * r ≤ z) (p : 0 ≤ T) (t : T ≤ 15 * r) :
    ((2 * x - 2 ^ 200 : ℕ) : ℝ) ≤ 2 ^ 200 * (2 * (H + T) - 1) ∧ 2 ^ 200 * (2 * (H + T) - 1) ≤ (2 * (y + 15 * z) - 2 ^ 200 : ℕ) := by
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  push_cast
  constructor <;> linarith [a.1, a.2]
theorem part (n) (s : 2 ^ 200 ≤ (lows n).sum ∧ 2 ^ 200 ≤ (highs n).sum) (t : ∑' k : ℕ, q ^ ((k + n) ^ 2) ≤ 15 * q ^ (n ^ 2)) :
    ((2 * (lows n).sum - 2 ^ 200 : ℕ) : ℝ) ≤ 2 ^ 200 * (2 * ∑' n : ℕ, q ^ (n ^ 2) - 1) ∧
    2 ^ 200 * (2 * ∑' n : ℕ, q ^ (n ^ 2) - 1) ≤ (2 * ((highs n).sum + 15 * (highs (n + 1))[n]!) - 2 ^ 200 : ℕ) := by
  rw [← summable.sum_add_tsum_nat_add n]
  exact joined s (sums n) (between (Nat.lt_succ_self n)).2 (tsum_nonneg fun _ => (pow_pos q_pos _).le) t
theorem total : (below : ℝ) ≤ 2 ^ 200 * (2 * ∑' n : ℕ, q ^ (n ^ 2) - 1) ∧ 2 ^ 200 * (2 * ∑' n : ℕ, q ^ (n ^ 2) - 1) ≤ above := by
  unfold below above
  exact part 1300 sizes tail
/-- Each step of the list t is the whole part of 2^32 times a value between l / above and h / below. -/
def fits (u o : ℕ) : ℕ → List ℕ → List ℕ → List ℕ → Bool
  | a, b :: t, l :: ls, h :: hs => a ≤ b && (b - a) * o ≤ 2 ^ 32 * l && 2 ^ 32 * h < (b - a + 1) * u && fits u o b t ls hs
  | _, t, _, _ => t.isEmpty
theorem fits_get {u o} : ∀ {a t l h}, fits u o a t l h → ∀ s < t.length, (a :: t)[s]! ≤ t[s]! ∧ (t[s]! - (a :: t)[s]!) * o ≤ 2 ^ 32 * l[s]! ∧
    2 ^ 32 * h[s]! < (t[s]! - (a :: t)[s]! + 1) * u
  | _, b :: t, l :: ls, h :: hs, e, s, hs' => by
    simp only [fits, Bool.and_eq_true, decide_eq_true_eq] at e
    cases s with
    | zero => exact ⟨e.1.1.1, e.1.1.2, e.1.2⟩
    | succ s => exact fits_get e.2 s (by simpa using hs')
  | _, [], _, _, _, _, h => by simp at h
  | _, _ :: _, [], _, e, _, _ => by simp [fits] at e
  | _, _ :: _, _ :: _, [], e, _, _ => by simp [fits] at e
theorem checked : table.length = 734 ∧ table[0]! * above ≤ 2 ^ 31 * 2 ^ 200 ∧ 2 ^ 31 * 2 ^ 200 < (table[0]! + 1) * below ∧
    fits below above table[0]! table.tail (lows 734).tail (highs 734).tail = true := by decide +kernel
theorem floor_of {d k l h : ℕ} {ρ : ℝ} (a : d * above ≤ k * l) (b : k * h < (d + 1) * below) (hl : (l : ℝ) ≤ 2 ^ 200 * ρ) (hh : 2 ^ 200 * ρ ≤ h) :
    d = ⌊k * (ρ / (2 * ∑' n : ℕ, q ^ (n ^ 2) - 1))⌋₊ := by
  obtain ⟨t1, t2⟩ := total
  generalize 2 * ∑' n : ℕ, q ^ (n ^ 2) - 1 = Z at t1 t2 ⊢
  generalize above = o at a t2
  generalize below = u at b t1
  have a : (d : ℝ) * o ≤ k * l := by exact_mod_cast a
  have b : (k : ℝ) * h < (d + 1) * u := by exact_mod_cast b
  have d0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have kl := mul_le_mul_of_nonneg_left hl k0; have kh := mul_le_mul_of_nonneg_left hh k0
  have u1 := mul_le_mul_of_nonneg_left t1 (show (0 : ℝ) ≤ d + 1 by linarith); have u2 := mul_le_mul_of_nonneg_left t2 d0
  have z : 0 < Z := by
    by_contra c
    have : (0 : ℝ) ≤ k * h := by positivity
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ d + 1 by linarith) (neg_nonneg.2 (not_lt.1 c))]
  have lo : (d : ℝ) ≤ k * (ρ / Z) := by rw [← mul_div_assoc, le_div_iff₀ z]; nlinarith
  exact ((Nat.floor_eq_iff (d0.trans lo)).2 ⟨lo, by rw [← mul_div_assoc, div_lt_iff₀ z]; nlinarith⟩).symm
theorem _root_.Refine.GlazeLasting.Matrix.tabled : Tabled := by
  obtain ⟨c1, c2, c3, c4⟩ := checked
  refine ⟨c1, ?_, fun s hs => ?_⟩
  · rw [mass, whole, rho_eq, show (2 : ℝ) ^ 31 = (2 ^ 31 : ℕ) by norm_num]
    exact floor_of c2 c3 (by norm_num) (by norm_num)
  · obtain ⟨a, b, c⟩ := fits_get c4 s (by rw [List.length_tail, c1]; exact hs)
    have tl (l : List ℕ) : l.tail[s]! = l[s + 1]! := by cases l <;> simp
    have hd : (table[0]! :: table.tail)[s]! = table[s]! := by
      obtain ⟨x, t, e⟩ := List.exists_cons_of_length_pos (l := table) (by omega); rw [e]; rfl
    simp only [tl, hd] at a b c
    have e := floor_of b c (between (n := 734) (by omega)).1 (between (n := 734) (by omega)).2
    rw [mass, whole, rho_eq, show (2 : ℝ) ^ 32 = (2 ^ 32 : ℕ) by norm_num, ← e]; omega
end Refine.GlazeLasting.Matrix.Table
