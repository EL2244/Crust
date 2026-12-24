import LatticeCommitment.Binomial
import LatticeCommitment.Parameters

/-! The bounds on ε₁, ε₂ and g at the parameter sets of Sections G and H. -/
open Finset BigOperators FiniteLaw

namespace LatticeCommitment

theorem two_pow_bitsL (κ : ℕ) : (2 : ℝ) ^ bitsL q₀ κ = (q₀ ^ (64 * κ + 4) : ℕ) := by
  rw [← card_out_eq, card_out]; push_cast; rfl

theorem bitsL_le {κ b : ℕ} (h : q₀ ^ (64 * κ + 4) ≤ 2 ^ b) : bitsL q₀ κ ≤ b := by
  rw [← Real.rpow_le_rpow_left_iff one_lt_two, two_pow_bitsL, Real.rpow_natCast]; exact_mod_cast h

theorem two_pow_tail (κ m : ℕ) : (2 : ℝ) ^ (64 + Real.logb 2 (m + 1) + bitsL q₀ κ)
    = (2 ^ 64 * (m + 1) * q₀ ^ (64 * κ + 4) : ℕ) := by
  rw [Real.rpow_add two_pos, Real.rpow_add two_pos, Real.rpow_logb two_pos (by norm_num) (by positivity), two_pow_bitsL]
  push_cast; norm_num

theorem L_smaller : bitsL q₀ 2 ≤ 4750 := bitsL_le (b := 4750) (by decide +kernel)
theorem L_larger : bitsL q₀ 3 ≤ 7052 := bitsL_le (b := 7052) (by decide +kernel)

/-- Adds n terms C(m, w) t(w) 2^s(w) in Horner form: at step w the sum so far is kept divided by 2^s(w). -/
def hornerTerms (m : ℕ) (t s : ℕ → ℕ) (n : ℕ) : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (fun _ _ acc => acc) (fun _ ih w c acc => force ((acc + c * t w) * 2 ^ (s w - s (w + 1))) fun acc' =>
    force (c * (m - w) / (w + 1)) fun c' => force (w + 1) fun w' => ih w' c' acc') n

theorem addTerms_le_horner {m : ℕ} {T t s : ℕ → ℕ} (h : ∀ w, T w ≤ t w * 2 ^ s w) (n : ℕ) : ∀ w c {x y}, x ≤ y * 2 ^ s w →
    addTerms m T n w c x ≤ hornerTerms m t s n w c y * 2 ^ s (w + n) := by
  induction n with
  | zero => exact fun _ _ _ _ => id
  | succ n ih =>
    intro w c x y e
    simp only [addTerms, hornerTerms, force_eq] at ih ⊢
    rw [← add_assoc, add_right_comm]
    refine ih _ _ ?_
    calc _ ≤ (y + c * t w) * 2 ^ s w := by rw [add_mul, mul_assoc]; gcongr; exact h w
      _ ≤ _ := by rw [mul_assoc _ _ (2 ^ s (w + 1)), ← pow_add]; gcongr <;> omega

/-- A bound on the sum of C(m, w) min(2^m, t(w) 2^s(w)), by the first argument below w₀ and the second from w₀ on. -/
def minTerms (m : ℕ) (t s : ℕ → ℕ) (w₀ : ℕ) : ℕ := let s' (w : ℕ) := if w < w₀ then m else s w
  hornerTerms m (fun w => if w < w₀ then 1 else t w) s' (m + 1) 0 1 0 * 2 ^ s' (0 + (m + 1))

theorem addTerms_le_min (m : ℕ) (t s : ℕ → ℕ) (w₀ : ℕ) :
    addTerms m (fun w => min (2 ^ m) (t w * 2 ^ s w)) (m + 1) 0 1 0 ≤ minTerms m t s w₀ :=
  addTerms_le_horner (fun w => by split_ifs <;> simp) _ _ _ (Nat.zero_le _)

theorem g_le_min {L : ℝ} {M m a e : ℕ} (w₀ : ℕ) (hM : 2 ^ L = (M : ℝ))
    (h : minTerms m (fun _ => M) (m - ·) w₀ * 2 ^ e ≤ a * 2 ^ (2 * m)) : g L m ≤ a / 2 ^ e :=
  g_le hM ((Nat.mul_le_mul_right _ (addTerms_le_min ..)).trans h)

/-- Below, c₀ and c₁ are taken odd, so that the partial sums do not end in long runs of zero bits. -/
theorem E_le_min {L s : ℝ} {M m a e : ℕ} (w₀ c₀ c₁ : ℕ) (hM : 2 ^ (s + L) = (M : ℝ)) (h₀ : M ≤ c₀ ^ 2) (h₁ : M ≤ 2 * c₁ ^ 2) (hm : 2 ≤ m)
    (h : minTerms m (fun w => if w % 2 = 0 then c₀ else c₁) (fun w => m - (w / 2 + 1)) w₀ * 2 ^ e ≤ a * 2 ^ (2 * m)) : E L m s ≤ a / 2 ^ e :=
  E_le c₀ c₁ hM h₀ h₁ hm ((Nat.mul_le_mul_right _ (addTerms_le_min ..)).trans h)

theorem E_smaller_mean : E (bitsL q₀ 2) 11072 0 ≤ 1 / 2 ^ 165 := by
  simpa using E_le_min (a := 1) (e := 165) 4748 (778173 * 2 ^ 2355 + 1) (550252 * 2 ^ 2355 + 1)
    (by rw [zero_add]; exact two_pow_bitsL 2) (by decide +kernel) (by decide +kernel) (by norm_num) (by decide +kernel)

theorem E_smaller : E (bitsL q₀ 2) 11072 (64 + Real.logb 2 ((11072 : ℕ) + 1)) ≤ 1 / 2 ^ 135 := by
  simpa using E_le_min (a := 1) (e := 135) 4825 (639734 * 2 ^ 2394 + 1) (904720 * 2 ^ 2393 + 1)
    (two_pow_tail 2 11072) (by decide +kernel) (by decide +kernel) (by norm_num) (by decide +kernel)

theorem E_larger_mean : E (bitsL q₀ 3) 16704 0 ≤ 1 / 2 ^ 296 := by
  simpa using E_le_min (a := 1) (e := 296) 7050 (962394 * 2 ^ 3506 + 1) (680516 * 2 ^ 3506 + 1)
    (by rw [zero_add]; exact two_pow_bitsL 3) (by decide +kernel) (by decide +kernel) (by norm_num) (by decide +kernel)

theorem E_larger : E (bitsL q₀ 3) 16704 (64 + Real.logb 2 ((16704 : ℕ) + 1)) ≤ 5 / 2 ^ 265 := by
  simpa using E_le_min (a := 5) (e := 265) 7128 (971776 * 2 ^ 3545 + 1) (687150 * 2 ^ 3545 + 1)
    (two_pow_tail 3 16704) (by decide +kernel) (by decide +kernel) (by norm_num) (by decide +kernel)

theorem g_smaller : g (bitsL q₀ 2) 11072 ≤ 1 / 2 ^ 166 := by
  simpa using g_le_min (m := 11072) (a := 1) (e := 166) 4750 (two_pow_bitsL 2) (by decide +kernel)

theorem g_larger : g (bitsL q₀ 3) 16704 ≤ 1 / 2 ^ 298 := by
  simpa using g_le_min (m := 16704) (a := 1) (e := 298) 7052 (two_pow_bitsL 3) (by decide +kernel)

theorem rpow_le {x : ℝ} {e : ℕ} (h : x ≤ -e) : (2 : ℝ) ^ x ≤ 1 / 2 ^ e := by
  rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg two_pos.le]
  exact Real.rpow_le_rpow_of_exponent_le one_le_two h

/-- The smaller set: rank 2 and m = 64 · 173 = 11,072. -/
theorem leftover_smaller :
    𝔼 Kh : Key q₀ 2 173, eps2 (hash Kh) ≤ 1 / 2 ^ 165 ∧
    prob (fun Kh : Key q₀ 2 173 => ¬ (eps1 (hash Kh) ≤ 1 / 2 ^ 3000 ∧ eps2 (hash Kh) ≤ 1 / 2 ^ 135)) ≤ 1 / 2 ^ 63 := by
  obtain ⟨-, h2, h3⟩ := leftover (q := q₀) (κ := 2) (n := 173) (by norm_num) 64
  refine ⟨h2.trans E_smaller_mean, (prob_mono fun Kh => mt fun h => ?_).trans (h3.trans (rpow_le (by norm_num)))⟩
  exact ⟨h.1.trans (rpow_le (by have := L_smaller; push_cast; linarith)), h.2.trans E_smaller⟩

/-- The larger set: rank 3 and m = 64 · 261 = 16,704. The bound 5 / 2^265 is below 2^(-262). -/
theorem leftover_larger :
    𝔼 Kh : Key q₀ 3 261, eps2 (hash Kh) ≤ 1 / 2 ^ 296 ∧
    prob (fun Kh : Key q₀ 3 261 => ¬ (eps1 (hash Kh) ≤ 1 / 2 ^ 3000 ∧ eps2 (hash Kh) ≤ 5 / 2 ^ 265)) ≤ 1 / 2 ^ 63 := by
  obtain ⟨-, h2, h3⟩ := leftover (q := q₀) (κ := 3) (n := 261) (by norm_num) 64
  refine ⟨h2.trans E_larger_mean, (prob_mono fun Kh => mt fun h => ?_).trans (h3.trans (rpow_le (by norm_num)))⟩
  exact ⟨h.1.trans (rpow_le (by have := L_larger; push_cast; linarith)), h.2.trans E_larger⟩

/-- The narrow set of Section H, with m = 64 · 79 = 5,056, hides from an outsider. -/
theorem leftover_narrow :
    𝔼 Kh : Key q₀ 2 79, eps1 (hash Kh) ≤ 1 / 2 ^ 154 ∧
    prob (fun Kh : Key q₀ 2 79 => ¬ eps1 (hash Kh) ≤ 1 / 2 ^ 122) ≤ 1 / 2 ^ 63 := by
  obtain ⟨h1, -, h3⟩ := leftover (q := q₀) (κ := 2) (n := 79) (by norm_num) 64
  have := L_smaller
  exact ⟨h1.trans (rpow_le (by push_cast; linarith)), (prob_mono fun Kh => mt fun h =>
    h.1.trans (rpow_le (by push_cast; linarith))).trans (h3.trans (rpow_le (by norm_num)))⟩

theorem narrow_count : (3 / 2 : ℝ) ^ Fintype.card (Pos 79) / Fintype.card (Out (Top q₀ 2) q₀) ≤ 1 / 2 ^ 1790 := by
  rw [card_out, show Fintype.card (Pos 79) = 5056 by simp, div_pow, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast (by decide +kernel : 3 ^ 5056 * 2 ^ 1790 ≤ 1 * (2 ^ 5056 * q₀ ^ (64 * 2 + 4)))

/-- In the narrow set, Kr is far from uniform for a closer who sees r + r', whatever the key. -/
theorem narrow_eps2 (Kh : Key q₀ 2 79) : 1 - 1 / 2 ^ 1790 ≤ eps2 (hash Kh) :=
  le_trans (sub_le_sub_left narrow_count _) (eps2_ge _)

#print axioms leftover_smaller
#print axioms leftover_larger
#print axioms leftover_narrow
#print axioms narrow_eps2
#print axioms g_smaller
#print axioms g_larger
end LatticeCommitment
