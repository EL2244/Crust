import Ml87.Glaze.Moulin.Proof.Engine.FactsCell
import Ml87.Glaze.Moulin.Proof.Engine.SoundRing
-- A copy of `Moulin.Proof.Engine.SoundLaneSize`, cut to what is used here, with no constant changed.
noncomputable section
namespace Moulin.Engine.Sound
open Classical Finset
variable {G : Setup} {ι : Type} {N : ℕ} {x y : O}

theorem nth_fin {α : Type} [Zero α] {n : ℕ} (v : Fin n → α) (i : Fin n) : nth v i = v i := by simp [nth]
theorem nth_of_lt {α : Type} [Zero α] {n i : ℕ} (v : Fin n → α) (h : i < n) : nth v i = v ⟨i, h⟩ := by simp [nth, h]
def const (x : O) : ℤ := co (fold x) 0
theorem const_eq (x : O) : const x = co x 0 := by
  rw [const, fold, co_strand (by norm_num), if_pos ⟨dvd_zero _, by norm_num⟩, zero_add]
theorem const_add (x y : O) : const (x + y) = const x + const y := by simp only [const_eq, co_add]
theorem const_zero : const 0 = 0 := by simp only [const_eq, co_zero]
theorem const_smul (a : ℤ) (x : O) : const (a • x) = a * const x := by simp only [const_eq, co_smul]
theorem const_sum (s : Finset ι) (f : ι → O) : const (∑ i ∈ s, f i) = ∑ i ∈ s, const (f i) := by
  simp only [const_eq, co_sum]
theorem modEq_sum (s : Finset ι) {f g : ι → ℤ} {n : ℤ} (h : ∀ i ∈ s, f i ≡ g i [ZMOD n]) :
    ∑ i ∈ s, f i ≡ ∑ i ∈ s, g i [ZMOD n] := by
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))
theorem const_cong (h : Cong N x y) : const x ≡ const y [ZMOD N] := by
  rw [const_eq, const_eq]; exact (cong_iff N x y).1 h 0
theorem abs_const_le (x : O) : |const x| ≤ size x := by rw [const_eq]; exact abs_co_le x 0
theorem lenSq_le_of_size {b : ℕ} (h : size x ≤ b) : lenSq x ≤ 16384 * (b : ℤ) ^ 2 := by
  have : ∀ i ∈ range 16384, co x i ^ 2 ≤ (b : ℤ) ^ 2 := fun i _ =>
    sq_le_sq' (by have := abs_le.1 (abs_co_le x i); omega) (by have := abs_le.1 (abs_co_le x i); omega)
  have := sum_le_card_nsmul _ _ _ this
  rwa [card_range, nsmul_eq_mul] at this
theorem len1_le (x : O) : len1 x ≤ 16384 * size x := by
  have := sum_le_card_nsmul (range 16384) (fun i => (co x i).natAbs) _ fun i _ => co_le_size x i
  rwa [card_range, smul_eq_mul] at this
theorem size_digit (d : ℕ) (x : O) : size (onCo (digit55 d) x) ≤ 22 := size_le_of_abs fun i hi => by
  rw [co_onCo, if_pos hi, digit55, abs_le]; omega
theorem const_digits_le {u : O} (hu : size u ≤ 22) (x y : O) :
    |(const (u * (x * y)) : ℝ)| ≤ 11586 * 22 * (√(lenSq x) * √(lenSq y)) := by
  have hb : ∀ k < 16384, ‖embed u k‖ ^ 2 ≤ (11586 * 22 : ℝ) ^ 2 := fun k _ => by
    have h2 : (lenSq u : ℝ) ≤ 16384 * 22 ^ 2 := by exact_mod_cast lenSq_le_of_size hu
    have := embed_sq_le u k
    linarith
  have h1 := lenSq_mul_le_of hb y
  have h2 : (size (x * (u * y)) : ℝ) ^ 2 ≤ lenSq x * lenSq (u * y) := by exact_mod_cast size_mul_sq_le x (u * y)
  have h3 : |(const (u * (x * y)) : ℝ)| ≤ size (x * (u * y)) := by
    rw [mul_left_comm]; exact_mod_cast abs_const_le _
  have hx : (0 : ℝ) ≤ lenSq x := by exact_mod_cast lenSq_nonneg x
  have hy : (0 : ℝ) ≤ lenSq y := by exact_mod_cast lenSq_nonneg y
  refine h3.trans (le_of_pow_le_pow_left₀ (n := 2) two_ne_zero
    (mul_nonneg (by norm_num) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))) (h2.trans ?_))
  rw [mul_pow, mul_pow (√_), Real.sq_sqrt hx, Real.sq_sqrt hy, mul_left_comm]
  exact mul_le_mul_of_nonneg_left h1 hx
theorem const_weights_le (v : Cell → Fq) (hx : size x ≤ 2 ^ 71) : |const (uncell v * x)| ≤ 2 ^ 128 := by
  have h1 := size_mul_le (uncell v) x
  have h2 := len1_le (uncell v)
  have h3 : size (uncell v) ≤ 2 ^ 43 := by have : _ < 16476570255361 := size_uncell v; omega
  have h4 : len1 (uncell v) * size x ≤ (16384 * 2 ^ 43) * 2 ^ 71 := Nat.mul_le_mul (by omega) hx
  have := abs_const_le (uncell v * x)
  omega

variable (D : Scene G)
def weight (l : ℕ) (v : Cell → Var) : O := uncell fun c => 16384 * (nth D.lane l).1.1 (v c)
theorem co_weigh (l d : ℕ) (J : Fin 192 → O) (ph : Fin 176 → O) : co (D.weigh l d J ph) 0 =
    ∑ p ∈ D.pairs, const (onCo (digit55 d) (weight D l fun c => .inr (p, c)) * J p) +
      if d = 0 then ∑ k ∈ D.cts, const ((weight D l fun c => .inl (k, c)) * ph k) else 0 := by
  have : co (D.weigh l d J ph) 0 = const (∑ p ∈ D.pairs, onCo (digit55 d) (weight D l fun c => .inr (p, c)) * J p +
      if d = 0 then ∑ k ∈ D.cts, (weight D l fun c => .inl (k, c)) * ph k else 0) := rfl
  rw [this, const_add, const_sum]
  split_ifs
  · rw [const_sum]
  · rw [const_zero]
theorem sum_pairs (h : D.L.pairs.length ≤ 192) (f : Fin 176 × Fin 176 → ℝ) :
    ∑ p ∈ D.pairs, f (D.pair p) = (D.L.pairs.map f).sum := by
  have e : D.pairs.image Fin.val = range D.L.pairs.length := by
    ext i; simp only [Scene.pairs, mem_image, mem_filter, mem_univ, true_and, mem_range]
    exact ⟨fun ⟨a, ha, e⟩ => e ▸ ha, fun hi => ⟨⟨i, by omega⟩, hi, rfl⟩⟩
  have h1 := sum_image (s := D.pairs) (g := Fin.val) (f := fun i => f (D.L.pairs.getD i 0)) (fun a _ b _ e => Fin.ext e)
  rw [e] at h1
  rw [show ∑ p ∈ D.pairs, f (D.pair p) = ∑ p ∈ D.pairs, f (D.L.pairs.getD p.val 0) from rfl, ← h1,
    ← Fin.sum_univ_eq_sum_range (fun i => f (D.L.pairs.getD i 0))]
  conv_rhs => rw [← List.ofFn_getElem (xs := D.L.pairs)]
  rw [List.map_ofFn, List.sum_ofFn]
  exact sum_congr rfl fun i _ => by simp [List.getD_eq_getElem?_getD]
theorem sum_counts (a : Fin 176 → ℝ) (l : List (Fin 176 × Fin 176)) : 2 * (l.map fun y => a y.1 * a y.2).sum =
    ∑ k, a k * ∑ k', ((l.countP (fun p => p = (k, k')) : ℝ) + l.countP fun p => p = (k', k)) * a k' := by
  induction l with
  | nil => simp
  | cons y l ih =>
    obtain ⟨y1, y2⟩ := y
    have e1 : ∑ k, a k * ∑ k', (if (y1, y2) = (k, k') then (1 : ℝ) else 0) * a k' = a y1 * a y2 := by
      simp [Prod.ext_iff, ite_and]
    have e2 : ∑ k, a k * ∑ k', (if (y1, y2) = (k', k) then (1 : ℝ) else 0) * a k' = a y1 * a y2 := by
      simp [Prod.ext_iff, ite_and, mul_comm]
    simp only [List.map_cons, List.sum_cons, List.countP_cons, decide_eq_true_eq, mul_add, ih]
    rw [two_mul]
    nth_rw 1 [← e1]
    rw [← e2, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [← mul_add, ← mul_add, ← sum_add_distrib, ← sum_add_distrib]
    congr 1
    exact sum_congr rfl fun k' _ => by push_cast; ring
theorem pair_mem {p : Fin 192} (hp : p ∈ D.pairs) : D.pair p ∈ D.L.pairs := by
  have : p.val < D.L.pairs.length := by simpa [Scene.pairs] using hp
  rw [Scene.pair, List.getD_eq_getElem _ _ this]; exact List.getElem_mem _
variable {D}
theorem pair_cts (h : D.L.Fits D.t) {p : Fin 192} (hp : p ∈ D.pairs) : (D.pair p).1 ∈ D.cts ∧ (D.pair p).2 ∈ D.cts := by
  have := h.pairs.2.2 _ (pair_mem D hp)
  simp only [Scene.cts, mem_filter, mem_univ, true_and]
  exact ⟨lt_of_le_of_lt this.1 this.2, this.2⟩
theorem sum_pairs_le (h : D.L.Fits D.t) (a : Fin 176 → ℝ) :
    2 * ∑ p ∈ D.pairs, a (D.pair p).1 * a (D.pair p).2 ≤ 5 * ∑ k ∈ D.cts, a k ^ 2 := by
  let b (k : Fin 176) : ℝ := if k ∈ D.cts then a k else 0
  have h1 : ∑ p ∈ D.pairs, a (D.pair p).1 * a (D.pair p).2 = ∑ p ∈ D.pairs, b (D.pair p).1 * b (D.pair p).2 :=
    sum_congr rfl fun p hp => by simp only [b, if_pos (pair_cts h hp).1, if_pos (pair_cts h hp).2]
  have h2 : ∑ k ∈ D.cts, a k ^ 2 = ∑ k, b k ^ 2 := by
    simp only [b, ite_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    rw [← sum_filter, filter_mem_eq_inter, univ_inter]
  rw [h1, h2, sum_pairs D h.pairs.1 fun y => b y.1 * b y.2, sum_counts]
  have h3 := sum_mul_sq_le_sq_mul_sq univ b fun k => ∑ k', D.L.mat k k' * b k'
  have h4 : 0 ≤ ∑ k, b k ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  refine (abs_le_of_sq_le_sq' (h3.trans ?_) (by positivity)).2
  calc _ ≤ (∑ k, b k ^ 2) * (25 * ∑ k, b k ^ 2) := mul_le_mul_of_nonneg_left (h.norm b) h4
    _ = _ := by ring
theorem lane_le (h : D.L.Fits D.t) {ph : Fin 176 → O} (hs : 25 * ∑ k ∈ D.cts, lenSq (ph k) ≤ 128 ^ 2 * (17 * 2 ^ 127))
    (l d : ℕ) : |co (D.weigh l d (fun p => D.dot p ph ph) ph) 0| ≤ 4 * 2 ^ 158 := by
  have h0 : ∀ k, 0 ≤ lenSq (ph k) := fun k => lenSq_nonneg _
  have h1 : 2 * |∑ p ∈ D.pairs, const (onCo (digit55 d) (weight D l fun c => .inr (p, c)) * D.dot p ph ph)| ≤
      11586 * 22 * (5 * ∑ k ∈ D.cts, lenSq (ph k)) := by
    have h5 := sum_pairs_le h fun k => √(lenSq (ph k))
    rw [sum_congr rfl fun k _ => Real.sq_sqrt (Int.cast_nonneg (h0 k))] at h5
    have h6 : |∑ p ∈ D.pairs, (const (onCo (digit55 d) (weight D l fun c => .inr (p, c)) * D.dot p ph ph) : ℝ)| ≤
        11586 * 22 * ∑ p ∈ D.pairs, √(lenSq (ph (D.pair p).1)) * √(lenSq (ph (D.pair p).2)) := by
      rw [mul_sum]
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ => const_digits_le (size_digit d _) _ _)
    have h7 : 2 * |∑ p ∈ D.pairs, (const (onCo (digit55 d) (weight D l fun c => .inr (p, c)) * D.dot p ph ph) : ℝ)| ≤
        11586 * 22 * (5 * ∑ k ∈ D.cts, (lenSq (ph k) : ℝ)) := by linarith
    exact_mod_cast h7
  have h2 : |∑ k ∈ D.cts, const ((weight D l fun c => .inl (k, c)) * ph k)| ≤ 176 * 2 ^ 128 := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (2 ^ 128) fun k hk => const_weights_le _ ?_).trans ?_)
    · have := single_le_sum (f := fun k => lenSq (ph k)) (fun k _ => h0 k) hk
      exact size_le_of_lenSq (by push_cast; linarith)
    · have : #D.cts ≤ 176 := (card_le_univ _).trans (by simp)
      rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast this) (by norm_num)
  rw [co_weigh]
  refine (abs_add_le _ _).trans ?_
  split_ifs
  · linarith
  · rw [abs_zero]; linarith
end Moulin.Engine.Sound
