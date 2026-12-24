import Block.Engine.Proof.Caps
import Block.Engine.Proof.SoundRing
import Moulin.Proof.Engine.SoundLaneSize
noncomputable section
set_option maxRecDepth 4096
namespace MoulinBlock.Engine
export Moulin.Engine (Sound.abs_const_le Sound.const Sound.const_add Sound.const_digits_le Sound.const_sum
  Sound.const_zero Sound.len1_le Sound.lenSq_nonneg Sound.size_digit Sound.size_le_of_lenSq digit55 len1 len1_le lenSq
  lenSq_nonneg size_mul_le size_uncell)
end MoulinBlock.Engine
namespace MoulinBlock.Engine.Sound
open Classical Finset
variable {G : Setup} {ι : Type} {N : ℕ} {x y : O}

theorem const_weights_le (v : Cell → Fq) (hx : size x ≤ 2 ^ 72) : |const (uncell v * x)| ≤ 2 ^ 129 := by
  have h1 := size_mul_le (uncell v) x
  have h2 := len1_le (uncell v)
  have h3 : size (uncell v) ≤ 2 ^ 43 := by have : _ < 16476570255361 := size_uncell v; omega
  have h4 : len1 (uncell v) * size x ≤ (16384 * 2 ^ 43) * 2 ^ 72 := Nat.mul_le_mul (by omega) hx
  have := abs_const_le (uncell v * x)
  omega

variable (D : Scene G)
def weight (l : ℕ) (v : Cell → Var) : O := uncell fun c => 16384 * (nth D.lane l).1.1 (v c)
theorem co_weigh (l d : ℕ) (J : Fin 728 → O) (ph : Fin 656 → O) : co (D.weigh l d J ph) 0 =
    ∑ p ∈ D.pairs, const (onCo (digit55 d) (weight D l fun c => .inr (p, c)) * J p) +
      if d = 0 then ∑ k ∈ D.cts, const ((weight D l fun c => .inl (k, c)) * ph k) else 0 := by
  have : co (D.weigh l d J ph) 0 = const (∑ p ∈ D.pairs, onCo (digit55 d) (weight D l fun c => .inr (p, c)) * J p +
      if d = 0 then ∑ k ∈ D.cts, (weight D l fun c => .inl (k, c)) * ph k else 0) := rfl
  rw [this, const_add, const_sum]
  split_ifs
  · rw [const_sum]
  · rw [const_zero]
theorem sum_pairs (h : D.L.pairs.length ≤ 728) (f : Fin 656 × Fin 656 → ℝ) :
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
theorem sum_counts (a : Fin 656 → ℝ) (l : List (Fin 656 × Fin 656)) : 2 * (l.map fun y => a y.1 * a y.2).sum =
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
theorem pair_mem {p : Fin 728} (hp : p ∈ D.pairs) : D.pair p ∈ D.L.pairs := by
  have : p.val < D.L.pairs.length := by simpa [Scene.pairs] using hp
  rw [Scene.pair, List.getD_eq_getElem _ _ this]; exact List.getElem_mem _
variable {D}
theorem pair_cts (h : D.L.Fits D.t) {p : Fin 728} (hp : p ∈ D.pairs) : (D.pair p).1 ∈ D.cts ∧ (D.pair p).2 ∈ D.cts := by
  have := h.pairs.2.2 _ (pair_mem D hp)
  simp only [Scene.cts, mem_filter, mem_univ, true_and]
  exact ⟨lt_of_le_of_lt this.1 this.2, this.2⟩
theorem sum_pairs_le (h : D.L.Fits D.t) (a : Fin 656 → ℝ) :
    2 * ∑ p ∈ D.pairs, a (D.pair p).1 * a (D.pair p).2 ≤ normCap D.L.block * ∑ k ∈ D.cts, a k ^ 2 := by
  let b (k : Fin 656) : ℝ := if k ∈ D.cts then a k else 0
  have h1 : ∑ p ∈ D.pairs, a (D.pair p).1 * a (D.pair p).2 = ∑ p ∈ D.pairs, b (D.pair p).1 * b (D.pair p).2 :=
    sum_congr rfl fun p hp => by simp only [b, if_pos (pair_cts h hp).1, if_pos (pair_cts h hp).2]
  have h2 : ∑ k ∈ D.cts, a k ^ 2 = ∑ k, b k ^ 2 := by
    simp only [b, ite_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    rw [← sum_filter, filter_mem_eq_inter, univ_inter]
  rw [h1, h2, sum_pairs D h.pairs.1 fun y => b y.1 * b y.2, sum_counts]
  have h3 := sum_mul_sq_le_sq_mul_sq univ b fun k => ∑ k', D.L.mat k k' * b k'
  have h4 : 0 ≤ ∑ k, b k ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  refine (abs_le_of_sq_le_sq' (h3.trans ?_) (mul_nonneg (normCap_pos _).le h4)).2
  calc _ ≤ (∑ k, b k ^ 2) * (normCap D.L.block ^ 2 * ∑ k, b k ^ 2) := mul_le_mul_of_nonneg_left (h.norm b) h4
    _ = _ := by ring
theorem lane_le (h : D.L.Fits D.t) {ph : Fin 656 → O}
    (hs : 25 * ∑ k ∈ D.cts, lenSq (ph k) ≤ 128 ^ 2 * projCap D.L.block)
    (l d : ℕ) : |co (D.weigh l d (fun p => D.dot p ph ph) ph) 0| ≤ 11 * 2 ^ 158 := by
  have h0 : ∀ k, 0 ≤ lenSq (ph k) := fun k => lenSq_nonneg _
  have hc := projCap_le D.L.block
  have h1 : 2 * |∑ p ∈ D.pairs, const (onCo (digit55 d) (weight D l fun c => .inr (p, c)) * D.dot p ph ph)| ≤
      21 * 2 ^ 158 := by
    have h5 := sum_pairs_le h fun k => √(lenSq (ph k))
    rw [sum_congr rfl fun k _ => Real.sq_sqrt (Int.cast_nonneg (h0 k))] at h5
    have h6 : |∑ p ∈ D.pairs, (const (onCo (digit55 d) (weight D l fun c => .inr (p, c)) * D.dot p ph ph) : ℝ)| ≤
        11586 * 22 * ∑ p ∈ D.pairs, √(lenSq (ph (D.pair p).1)) * √(lenSq (ph (D.pair p).2)) := by
      rw [mul_sum]
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ => const_digits_le (size_digit d _) _ _)
    have h8 : normCap D.L.block * ∑ k ∈ D.cts, (lenSq (ph k) : ℝ) ≤ 4.2 * (2 ^ 147 / 25) := by
      have hr : 25 * ∑ k ∈ D.cts, (lenSq (ph k) : ℝ) ≤ 128 ^ 2 * projCap D.L.block := by exact_mod_cast hs
      revert hr
      cases D.L.block <;> simp only [normCap, projCap] <;> push_cast <;> intro hr <;> linarith
    have h7 : 2 * |∑ p ∈ D.pairs, (const (onCo (digit55 d) (weight D l fun c => .inr (p, c)) * D.dot p ph ph) : ℝ)| ≤
        21 * 2 ^ 158 := by linarith
    exact_mod_cast h7
  have h2 : |∑ k ∈ D.cts, const ((weight D l fun c => .inl (k, c)) * ph k)| ≤ 656 * 2 ^ 129 := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (2 ^ 129) fun k hk => const_weights_le _ ?_).trans ?_)
    · have := single_le_sum (f := fun k => lenSq (ph k)) (fun k _ => h0 k) hk
      exact size_le_of_lenSq (by push_cast; linarith)
    · have : #D.cts ≤ 656 := (card_le_univ _).trans (by simp)
      rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast this) (by norm_num)
  rw [co_weigh]
  refine (abs_add_le _ _).trans ?_
  split_ifs
  · linarith
  · rw [abs_zero]; linarith
end MoulinBlock.Engine.Sound
