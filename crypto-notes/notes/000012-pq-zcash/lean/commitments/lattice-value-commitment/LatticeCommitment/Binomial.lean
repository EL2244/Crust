import LatticeCommitment.Leftover

/-! Upper bounds on E(a) and g by exact integer sums, which the kernel evaluates. -/
open Finset

namespace LatticeCommitment

/-- Application that makes the kernel evaluate the argument first. -/
def force (x : ℕ) (f : ℕ → ℕ) : ℕ := Nat.rec (f 0) (fun n _ => f n.succ) x

theorem force_eq (x : ℕ) (f : ℕ → ℕ) : force x f = f x := by cases x <;> rfl

/-- Adds n terms C(m, w) T(w), starting at w with c = C(m, w). -/
def addTerms (m : ℕ) (T : ℕ → ℕ) (n : ℕ) : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (fun _ _ acc => acc) (fun _ ih w c acc =>
    force (acc + c * T w) fun acc' => force (c * (m - w) / (w + 1)) fun c' => force (w + 1) fun w' => ih w' c' acc') n

theorem addTerms_eq (m : ℕ) (T : ℕ → ℕ) (n : ℕ) : ∀ w acc,
    addTerms m T n w (m.choose w) acc = acc + ∑ i ∈ range n, m.choose (w + i) * T (w + i) := by
  induction n with
  | zero => intro w acc; rfl
  | succ n ih =>
    intro w acc
    have : addTerms m T (n + 1) w (m.choose w) acc
        = addTerms m T n (w + 1) (m.choose w * (m - w) / (w + 1)) (acc + m.choose w * T w) := by
      simp only [addTerms, force_eq]
    rw [this, ← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ w.succ_pos, ih, sum_range_succ']
    simp only [add_assoc, add_comm 1, add_zero]; ring

theorem binomialMean_le {m : ℕ} {F : ℕ → ℝ} (T : ℕ → ℕ) (hF : ∀ w ≤ m, F w ≤ T w / 2 ^ m) {a e : ℕ}
    (h : addTerms m T (m + 1) 0 1 0 * 2 ^ e ≤ a * 2 ^ (2 * m)) : binomialMean m F ≤ a / 2 ^ e := by
  have := addTerms_eq m T (m + 1) 0 0
  rw [Nat.choose_zero_right] at this
  simp only [this, zero_add] at h
  have h' : (∑ i ∈ range (m + 1), (m.choose i * T i : ℝ)) * 2 ^ e ≤ a * 2 ^ (2 * m) := by exact_mod_cast h
  calc _ ≤ ∑ w ∈ range (m + 1), (m.choose w : ℝ) / 2 ^ m * (T w / 2 ^ m) :=
        sum_le_sum fun w hw => by gcongr; exact hF w (Nat.lt_succ_iff.1 (mem_range.1 hw))
    _ = (∑ i ∈ range (m + 1), (m.choose i * T i : ℝ)) / 2 ^ (2 * m) := by
        rw [sum_div]; exact sum_congr rfl fun w _ => by ring
    _ ≤ _ := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; exact h'

theorem g_le {L : ℝ} {M m a e : ℕ} (hM : 2 ^ L = (M : ℝ))
    (h : addTerms m (fun w => min (2 ^ m) (M * 2 ^ (m - w))) (m + 1) 0 1 0 * 2 ^ e ≤ a * 2 ^ (2 * m)) :
    g L m ≤ a / 2 ^ e := by
  refine binomialMean_le _ (fun w hw => le_of_eq ?_) h
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hw
  rw [Real.rpow_sub two_pos, hM, Real.rpow_natCast, Nat.add_sub_cancel_left]
  push_cast
  rw [← min_div_div_right (by positivity)]
  congr 1 <;> field_simp
  ring

theorem E_le {L s : ℝ} {M m a e : ℕ} (c₀ c₁ : ℕ) (hM : 2 ^ (s + L) = (M : ℝ)) (h₀ : M ≤ c₀ ^ 2) (h₁ : M ≤ 2 * c₁ ^ 2)
    (hm : 2 ≤ m) (h : addTerms m (fun w => min (2 ^ m) ((if w % 2 = 0 then c₀ else c₁) * 2 ^ (m - (w / 2 + 1))))
      (m + 1) 0 1 0 * 2 ^ e ≤ a * 2 ^ (2 * m)) : E L m s ≤ a / 2 ^ e := by
  refine binomialMean_le _ (fun w hw => ?_) h
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show w / 2 + 1 ≤ m by omega)
  push_cast
  rw [← min_div_div_right (by positivity), div_self (by positivity)]
  refine min_le_min le_rfl (le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_)
  have e1 : ((2 : ℝ) ^ ((s + L - w) / 2 - 1)) ^ 2 = M / 2 ^ (w + 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, ← hM, ← Real.rpow_natCast, ← Real.rpow_sub two_pos]
    congr 1; push_cast; ring
  have h₀' : (M : ℝ) ≤ c₀ ^ 2 := by exact_mod_cast h₀
  have h₁' : (M : ℝ) ≤ 2 * c₁ ^ 2 := by exact_mod_cast h₁
  rw [e1, show m - (w / 2 + 1) = d by omega, hd]
  generalize hj : w / 2 = j
  split_ifs with hp
  · obtain rfl : w = 2 * j := by omega
    calc _ ≤ (c₀ : ℝ) ^ 2 / 2 ^ (2 * j + 2) := by gcongr
      _ = _ := by field_simp; ring
  · obtain rfl : w = 2 * j + 1 := by omega
    calc _ ≤ (2 * c₁ ^ 2 : ℝ) / 2 ^ (2 * j + 1 + 2) := by gcongr
      _ = _ := by field_simp; ring

end LatticeCommitment
