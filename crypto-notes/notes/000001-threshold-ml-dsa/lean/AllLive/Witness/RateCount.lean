import AllLive.Witness.RateEven
/-! # The counts of drawn places for three holders among five, and the bound of Cantelli -/
noncomputable section
namespace AllLive.Witness.Pass
open Classical Function Finset
open AllLive.Proof.Rate (Pl lags mem_lags card_lags)

/-- Place `a` of polynomial `l` is drawn by the party of number `n`. -/
def mask (n : ℕ) (p : J) : ℝ := if (n + (256 * p.1.val + p.2.val)) % 5 < 3 then 1 else 0
theorem mask_cases (n : ℕ) (p : J) : mask n p = 0 ∨ mask n p = 1 := by unfold mask; split_ifs <;> simp
def pairsAt (o d : ℕ) : ℕ := ∑ a ∈ range 256, if (o + a) % 5 < 3 ∧ (o + (a + d) % 256) % 5 < 3 then 1 else 0
def most (d : ℕ) : ℕ := [154 - d / 5, 103 + d / 5, 52 + d / 5, 52, 102 - d / 5].getD (d % 5) 0
theorem pairs_ok : ∀ o < 5, ∀ d < 128, most d ≤ pairsAt o d + 2 ∧ pairsAt o d ≤ most d := by decide +kernel
theorem sums_ok : ∑ d ∈ lags, most d.val = 11755 ∧ ∑ d ∈ lags, most d.val ^ 2 = 1227663 := by unfold lags; decide +kernel
theorem M_eq (n : ℕ) (l : Fin 11) (d : Pl) : M (mask n) l d = pairsAt ((n + 256 * l.val) % 5) d := by
  rw [pairsAt, ← Fin.sum_univ_eq_sum_range (fun a => if ((n + 256 * l.val) % 5 + a) % 5 < 3 ∧
    ((n + 256 * l.val) % 5 + (a + d) % 256) % 5 < 3 then 1 else 0) 256, Nat.cast_sum]
  refine sum_congr rfl fun a _ => ?_
  simp only [mm, mask, Fin.val_add]
  split_ifs <;> first | omega | simp
theorem M_mem (n : ℕ) (l : Fin 11) {d : Pl} (h : d.val < 128) : (most d : ℝ) - 2 ≤ M (mask n) l d ∧ M (mask n) l d ≤ most d := by
  have := pairs_ok _ (Nat.mod_lt (n + 256 * l.val) (by decide)) d h
  rw [M_eq, sub_le_iff_le_add]; exact_mod_cast this
theorem cnt_mem (n : ℕ) (l : Fin 11) : 152 ≤ cnt (mask n) l ∧ cnt (mask n) l ≤ 154 := by
  have e : cnt (mask n) l = M (mask n) l 0 := sum_congr rfl fun a _ => by
    rw [mm, add_zero]; rcases mask_cases n (l, a) with e | e <;> simp [e]
  have := M_mem n l (d := 0) (by decide)
  rw [e]; norm_num [most] at this ⊢; exact this
theorem sum_w (k : ℕ) : ∑ l, w l ^ k = 5 + 6 * 32 ^ k := by simp [w, Fin.sum_univ_succ]; ring
def κ₀ : ℝ := 53000
def ν₀ : ℝ := 49 * 10 ^ 8
def centre : ℝ := 1146368 * 10 ^ 9
def edge : ℝ := 1533254404968000 - 5 * 10 ^ 19 / (4 * κ₀)
theorem around_le (n : ℕ) : E (mask n) (fun c => (κ₀ * G c + ν₀ * A c - centre) ^ 2) ≤ (edge - centre) ^ 2 / 10 := by
  have hm := mask_cases n
  have lt {d : Pl} (h : d ∈ lags) : d.val < 128 := by have := mem_lags.1 h; omega
  have M0 (l d) : 0 ≤ M (mask n) l d := sum_nonneg fun a _ => mm_nonneg hm l d a
  have S1 : ∑ d ∈ lags, (most d.val : ℝ) = 11755 := by exact_mod_cast sums_ok.1
  have S2 : ∑ d ∈ lags, (most d.val : ℝ) ^ 2 = 1227663 := by exact_mod_cast sums_ok.2
  have up (k : ℕ) {d : Pl} (h : d ∈ lags) : ∑ l, w l ^ k * M (mask n) l d ≤ (5 + 6 * 32 ^ k) * most d := by
    rw [← sum_w, sum_mul]; exact sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (M_mem n l (lt h)).2 (pow_pos (w_pos l) _).le
  have n1 : ∑ d ∈ lags, ∑ l, w l ^ 2 * M (mask n) l d ≤ 6149 * 11755 := by
    refine (sum_le_sum fun d h => up 2 h).trans_eq ?_; rw [← mul_sum, S1]; norm_num
  have n1' : 6149 * (11755 - 254) ≤ ∑ d ∈ lags, ∑ l, w l ^ 2 * M (mask n) l d := by
    refine le_of_eq_of_le ?_ (sum_le_sum (f := fun d => (5 + 6 * 32 ^ 2) * ((most d.val : ℝ) - 2)) fun d h => ?_)
    · rw [← mul_sum, sum_sub_distrib, S1, sum_const, card_lags]; norm_num
    · rw [← sum_w, sum_mul]; exact sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (M_mem n l (lt h)).1 (pow_pos (w_pos l) _).le
  have n4 : ∑ d ∈ lags, ∑ l, w l ^ 4 * M (mask n) l d ≤ 6291461 * 11755 := by
    refine (sum_le_sum fun d h => up 4 h).trans_eq ?_; rw [← mul_sum, S1]; norm_num
  have n3 : ∑ d ∈ lags, ∑ l, w l ^ 4 * M (mask n) l d ^ 2 ≤ 6291461 * 1227663 := by
    refine (sum_le_sum (g := fun d => (5 + 6 * 32 ^ 4) * (most d.val : ℝ) ^ 2) fun d h => ?_).trans_eq ?_
    · rw [← sum_w, sum_mul]
      exact sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (M0 l d) (M_mem n l (lt h)).2 2) (pow_pos (w_pos l) _).le
    · rw [← mul_sum, S2]; norm_num
  have n2 : ∑ d ∈ lags, (∑ l, w l ^ 2 * M (mask n) l d) ^ 2 ≤ 6149 ^ 2 * 1227663 := by
    refine (sum_le_sum (g := fun d => 6149 ^ 2 * (most d.val : ℝ) ^ 2) fun d h => ?_).trans_eq (by rw [← mul_sum, S2])
    refine (pow_le_pow_left₀ (sum_nonneg fun l _ => mul_nonneg (sq_nonneg _) (M0 l d)) (up 2 h) 2).trans_eq (by ring)
  have w1 : ∑ l, w l = 197 := by have := sum_w 1; simp only [pow_one] at this; rw [this]; norm_num
  have nA : 197 * 152 ≤ ∑ l, w l * cnt (mask n) l ∧ ∑ l, w l * cnt (mask n) l ≤ 197 * 154 := by
    rw [← w1, sum_mul, sum_mul]
    exact ⟨sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (cnt_mem n l).1 (w_pos l).le,
      sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (cnt_mem n l).2 (w_pos l).le⟩
  have n5 : ∑ p : J, (κ₀ * s2 * w p.1 ^ 2 * near (mask n) p.1 p.2 + ν₀ * w p.1) ^ 2 * (mask n p * (s4 - s2 ^ 2)) ≤
      ∑ l, (κ₀ * s2 * w l ^ 2 * 154 + ν₀ * w l) ^ 2 * (154 * (s4 - s2 ^ 2)) := by
    rw [Fintype.sum_prod_type]
    refine sum_le_sum fun l _ => ?_
    have τ : 0 ≤ s4 - s2 ^ 2 := by norm_num [s4, s2]
    have k : 0 ≤ κ₀ * s2 * w l ^ 2 := by unfold κ₀ s2; positivity
    have v : 0 ≤ ν₀ * w l := mul_nonneg (by norm_num [ν₀]) (w_pos l).le
    refine (sum_le_sum (g := fun a => (κ₀ * s2 * w l ^ 2 * 154 + ν₀ * w l) ^ 2 * (mask n (l, a) * (s4 - s2 ^ 2))) fun a _ => ?_).trans ?_
    · have := near_mem hm l a
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (add_nonneg (mul_nonneg k this.1) v)
        (add_le_add_left (mul_le_mul_of_nonneg_left (this.2.trans (cnt_mem n l).2) k) _) 2) (mul_nonneg (m_nonneg hm _) τ)
    · rw [← mul_sum, ← sum_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (cnt_mem n l).2 τ) (sq_nonneg _)
  refine (E_around hm _ _ _).trans ?_
  simp only [sum_add_distrib, ← mul_sum]
  have n5' := n5.trans_eq (show _ = (5 * (κ₀ * s2 * 154 + ν₀) ^ 2 + 6 * (κ₀ * s2 * 1024 * 154 + ν₀ * 32) ^ 2) * (154 * (s4 - s2 ^ 2)) by
    simp [w, Fin.sum_univ_succ]; ring)
  generalize ∑ p : J, (κ₀ * s2 * w p.1 ^ 2 * near (mask n) p.1 p.2 + ν₀ * w p.1) ^ 2 * (mask n p * (s4 - s2 ^ 2)) = x5 at n5' ⊢
  generalize ∑ d ∈ lags, ∑ l, w l ^ 2 * M (mask n) l d = x1 at n1 n1' ⊢
  generalize ∑ l, w l * cnt (mask n) l = xA at nA ⊢
  have h0 : (κ₀ * s2 ^ 2 * x1 + ν₀ * s2 * xA - centre) ^ 2 ≤ (14937 * 10 ^ 9) ^ 2 := by
    refine sq_le_sq' ?_ ?_ <;> norm_num [κ₀, ν₀, s2, centre] <;> linarith [nA.1, nA.2]
  norm_num [κ₀, ν₀, s2, s4, centre, edge] at h0 n5' ⊢
  linarith
/-- Nine draws in ten lie under the edge. -/
theorem share (n : ℕ) : 9 / 10 ≤ E (mask n) fun c => if κ₀ * G c + ν₀ * A c ≤ edge then 1 else 0 := by
  have p : 0 < edge - centre := by norm_num [edge, centre, κ₀]
  have h := E_mono (m := mask n) (f := fun c => 1 - ((edge - centre) ^ 2)⁻¹ * (κ₀ * G c + ν₀ * A c - centre) ^ 2)
    (g := fun c => if κ₀ * G c + ν₀ * A c ≤ edge then 1 else 0) fun c => by
      split_ifs with e
      · exact sub_le_self _ (by positivity)
      · rw [sub_nonpos, ← div_eq_inv_mul, one_le_div (by positivity)]
        exact pow_le_pow_left₀ p.le (by linarith [not_le.1 e]) 2
  rw [E_sub, E_const, E_mul] at h
  have := mul_le_mul_of_nonneg_left (around_le n) (show 0 ≤ ((edge - centre) ^ 2)⁻¹ by positivity)
  rw [← mul_div_assoc, inv_mul_cancel₀ (by positivity)] at this
  linarith
end AllLive.Witness.Pass
