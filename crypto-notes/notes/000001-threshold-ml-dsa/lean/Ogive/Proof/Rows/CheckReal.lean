import Ogive.Proof.Rows.Check
/-! # The parts of the program bound real numbers -/
noncomputable section
namespace Ogive.Ints
open Common Real
open scoped ENNReal

theorem le_powUp {s x k : ℕ} {y : ℝ} (h0 : 0 ≤ y) (h : y ≤ x / 2 ^ s) : y ^ k - 1 ≤ powUp s x k / 2 ^ s := by
  have p : (0 : ℝ) < 2 ^ s := by positivity
  have a : x ^ k * 2 ^ s ≤ (powUp s x k + 2 ^ s) * 2 ^ (s * k) := by
    have := Nat.lt_mul_div_succ (x ^ k * 2 ^ s) (show 0 < 2 ^ (s * k) by positivity)
    rw [mul_comm _ (2 ^ (s * k))]
    exact this.le.trans (Nat.mul_le_mul_left _ (by unfold powUp; omega))
  have a' : (x : ℝ) ^ k * 2 ^ s ≤ (powUp s x k + 2 ^ s) * 2 ^ (s * k) := by exact_mod_cast a
  have b : y ^ k ≤ x ^ k / 2 ^ (s * k) := by rw [pow_mul, ← div_pow]; exact pow_le_pow_left₀ h0 h k
  have c : (x : ℝ) ^ k / 2 ^ (s * k) ≤ (powUp s x k + 2 ^ s) / 2 ^ s := by rwa [div_le_div_iff₀ (by positivity) p]
  rw [add_div, div_self p.ne'] at c
  linarith
/-- The excess of r^n over 1. -/
def surplus (r : ℝ) (n : ℤ) : ℝ := max (r ^ n - 1) 0
section
variable {r : ℝ} (h0 : 0 < r) (h1 : r ≤ 1)
include h0 h1
theorem surplus_anti {m n : ℤ} (h : m ≤ n) : surplus r n ≤ surplus r m :=
  max_le_max (sub_le_sub_right (zpow_le_zpow_right_of_le_one₀ h0 h1 h) _) le_rfl
theorem surplus_le_lack {R : ℕ} (hR : r⁻¹ ≤ R / 2 ^ 64) (B i : ℕ) : surplus r (i - B) ≤ lack R B i / 2 ^ 64 := by
  refine max_le ?_ (by positivity)
  rw [lack]
  split_ifs with c
  · rw [show (i - B : ℤ) = -((B - i : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast, ← inv_pow]
    exact le_powUp (by positivity) hR
  · have := zpow_le_one₀ h0 h1 (show (0 : ℤ) ≤ i - B by omega)
    simpa using this
end
theorem le_surplus {u c : ℝ} (hc : c ≤ u) (B i : ℕ) : c * (B - i : ℕ) ≤ surplus (exp (-u)) (i - B) := by
  by_cases h : i < B
  · rw [show (i - B : ℤ) = -((B - i : ℕ) : ℤ) by omega, surplus, zpow_neg, zpow_natCast, ← inv_pow, ← exp_neg, neg_neg, ← exp_nat_mul]
    have := add_one_le_exp (((B - i : ℕ) : ℝ) * u)
    exact le_max_of_le_left (by nlinarith [Nat.cast_nonneg (α := ℝ) (B - i)])
  · rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero, mul_zero]; exact le_max_right _ _

/-! ## Real means -/
theorem tsum_eq (P : PMF ℤ) {F : ℤ → ℝ} (h : ∀ n, 0 ≤ F n) : ∑' n, (P n).toReal * F n = (mean P fun n => .ofReal (F n)).toReal := by
  rw [mean, ENNReal.tsum_toReal_eq fun n => ENNReal.mul_ne_top (P.apply_ne_top n) ENNReal.ofReal_ne_top]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (h _)]
theorem dot_cast {c : ℝ} (hc : 0 ≤ c) (g : ℕ → ℕ) (l : List ℕ) (i : ℕ) :
    ENNReal.ofReal (c * dotN g l i 0) = dot l fun j => .ofReal (c * g (i + j)) := by
  simp only [ENNReal.ofReal_mul hc, ENNReal.ofReal_natCast, dot_mul, dotN_eq, Nat.cast_zero, zero_add]
variable {r x c C y : ℝ} {P : PMF ℤ} {l : List ℕ} {k : ℤ} {s : ℝ≥0∞} {F : ℤ → ℝ} {g : ℕ → ℕ} {i : ℕ}
theorem dot_le (hx : 0 ≤ x) (hc : 0 ≤ c) (hg : ∀ j : ℕ, F (k + j) ≤ c * g (i + j)) :
    .ofReal x * dot l (fun j => .ofReal (F (k + j))) ≤ .ofReal (x * (c * dotN g l i 0)) := by
  rw [ENNReal.ofReal_mul hx, dot_cast hc]
  exact mul_le_mul_right (dot_mono _ fun j => ENNReal.ofReal_le_ofReal (hg j)) _
theorem Above.mean_le (a : Above r P l k (.ofReal x) s (.ofReal y)) (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : 0 ≤ c) (hC : 0 ≤ C)
    (hF : ∀ n, F n ≤ C * (1 + r ^ n)) (hg : ∀ j : ℕ, F (k + j) ≤ c * g (i + j)) :
    mean P (fun n => .ofReal (F n)) ≤ .ofReal (x * (c * dotN g l i 0) + y * C) := by
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hy]
  refine (a.le _ (.ofReal C) fun n => ?_).trans (add_le_add (dot_le hx hc hg) le_rfl)
  rw [grow, ← ENNReal.ofReal_mul hC]; exact ENNReal.ofReal_le_ofReal (hF n)
theorem Above.tsum_le (a : Above r P l k (.ofReal x) s (.ofReal y)) (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : 0 ≤ c) (hC : 0 ≤ C)
    (h0 : ∀ n, 0 ≤ F n) (hF : ∀ n, F n ≤ C * (1 + r ^ n)) (hg : ∀ j : ℕ, F (k + j) ≤ c * g (i + j)) :
    ∑' n, (P n).toReal * F n ≤ x * (c * dotN g l i 0) + y * C := by
  rw [tsum_eq P h0]; exact ENNReal.toReal_le_of_le_ofReal (by positivity) (a.mean_le hx hy hc hC hF hg)
theorem Below.le_tsum (b : Below P l k (.ofReal x)) (hx : 0 ≤ x) (hc : 0 ≤ c) (h0 : ∀ n, 0 ≤ F n)
    (fin : mean P (fun n => .ofReal (F n)) ≠ ⊤) (hg : ∀ j : ℕ, c * g (i + j) ≤ F (k + j)) :
    x * (c * dotN g l i 0) ≤ ∑' n, (P n).toReal * F n := by
  rw [tsum_eq P h0, ← ENNReal.ofReal_le_iff_le_toReal fin, ENNReal.ofReal_mul hx, dot_cast hc]
  exact (mul_le_mul_right (dot_mono _ fun j => ENNReal.ofReal_le_ofReal (hg j)) _).trans (b fun n => .ofReal (F n))
theorem Above.tail {u : ℕ} (a : Above r P l k (.ofReal (1 / 2 ^ u)) s (.ofReal (1 / 2 ^ 220))) (hr : 0 < r) (hu : 220 ≤ u)
    (E : ℤ → Prop) [DecidablePred E] (h : tailOk (fun n => decide (E n)) l k u = true) : chance P E ≤ 1 / 2 ^ 200 := by
  have e : chance P E = ∑' n, (P n).toReal * if E n then 1 else 0 := by
    rw [tsum_eq P fun n => by positivity, chance, ← mean_ind]
    exact congrArg (fun f => (mean P f).toReal) (funext fun n => by unfold ind; split_ifs <;> simp)
  have b := a.tsum_le (F := fun n => if E n then 1 else 0) (g := fun j => if decide (E (k + j)) then 1 else 0) (i := 0) (c := 1) (C := 1)
    (by positivity) (by positivity) zero_le_one zero_le_one (fun n => by positivity)
    (fun n => by have := zpow_pos hr n; split_ifs <;> linarith) fun j => by by_cases c : E (k + j) <;> simp [c]
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le hu
  rw [tailOk, decide_eq_true_eq, show 220 + v - 220 = v by omega, show 220 + v - 200 = 20 + v by omega] at h
  have h' : (dotN (fun j => if decide (E (k + j)) then 1 else 0) l 0 0 : ℝ) + 2 ^ v ≤ 2 ^ (20 + v) := by exact_mod_cast h
  rw [e]; refine b.trans ?_
  rw [pow_add] at h' ⊢
  have p : (0 : ℝ) < 2 ^ v := by positivity
  generalize (dotN (fun j => if decide (E (k + j)) then 1 else 0) l 0 0 : ℝ) = N at *
  field_simp
  nlinarith
theorem le_exp_neg (m : ℕ) : (((768000 - m : ℕ) : ℝ) / 768000) ^ 256 ≤ exp (-(m / 3000)) := by
  by_cases h : m ≤ 768000
  · have h' : (m : ℝ) ≤ 768000 := by exact_mod_cast h
    have := one_sub_div_pow_le_exp_neg (n := 256) (t := m / 3000) (by push_cast; linarith)
    refine le_of_eq_of_le ?_ this
    congr 1; rw [Nat.cast_sub h]; push_cast; ring
  · rw [Nat.sub_eq_zero_of_le (by omega)]; simpa using (exp_pos _).le
end Ogive.Ints
