import NistP.Models.Link.PointSound
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Int
/-!
# A ladder over the windows of two numbers

The two digits of a window are added first; the ladder multiplies by 32 and adds the next window.  These are the additions that may be
exceptional, as combinations of registers and as pairs of coefficients.
-/
namespace NistP.Models.Vartime
open NistP.Link NistP.Sched

/-- The coefficient after `m` steps from `c`, with the digits `top, top - 1, ..`. -/
def up (d : ℕ → ℤ) (top : ℕ) (c : ℤ) : ℕ → ℤ
  | 0 => c
  | m + 1 => 32 * up d top c m + d (top - m)

/-- The same on registers: digit `i` of the two numbers is in `a + i` and `b + i`. -/
def ladder (a b top : ℕ) (start : PLin) : ℕ → PLin
  | 0 => start
  | m + 1 => scale 32 (ladder a b top start m) ++ [(1, a + (top - m)), (1, b + (top - m))]

/-- Sum and difference in each of `k` windows and in each of the `top + 1` steps. -/
def twoForbid (a b k top : ℕ) (start : PLin) : List PLin :=
  (List.range k).flatMap (fun i => [[(1, a + i), (1, b + i)], [(1, a + i), (-1, b + i)]]) ++
    (List.range (top + 1)).flatMap fun m => [ladder a b top start (m + 1),
      scale 32 (ladder a b top start m) ++ [(-1, a + (top - m)), (-1, b + (top - m))]]

def twoRels (d e : ℕ → ℤ) (k top : ℕ) (c c' : ℤ) : List (ℤ × ℤ) :=
  (List.range k).flatMap (fun i => [(d i, e i), (d i, -e i)]) ++
    (List.range (top + 1)).flatMap fun m => [(up d top c (m + 1), up e top c' (m + 1)),
      (32 * up d top c m - d (top - m), 32 * up e top c' m - e (top - m))]

theorem twoRels_length (d e k top c c') : (twoRels d e k top c c').length = 2 * k + 2 * (top + 1) := by
  simp [twoRels, List.length_flatMap]; omega

variable {G : Type} [AddCommGroup G] {E : List G} {A B : G} {d e : ℕ → ℤ} {a b k top : ℕ} {start : PLin} {c c' : ℤ}

theorem eval_ladder (hk : top < k) (hd : ∀ i < k, E.getD (a + i) 0 = d i • A) (he : ∀ i < k, E.getD (b + i) 0 = e i • B)
    (hs : Lin.eval E start = c • A + c' • B) : ∀ m, Lin.eval E (ladder a b top start m) = up d top c m • A + up e top c' m • B
  | 0 => hs
  | m + 1 => by
    rw [ladder, eval_append, eval_scale, eval_ladder hk hd he hs m]
    simp only [Lin.eval, up, hd (top - m) (by omega), he (top - m) (by omega)]
    module

theorem twoForbid_ne (hk : top < k) (hd : ∀ i < k, E.getD (a + i) 0 = d i • A) (he : ∀ i < k, E.getD (b + i) 0 = e i • B)
    (hs : Lin.eval E start = c • A + c' • B) (h : ∀ r ∈ twoRels d e k top c c', r.1 • A + r.2 • B ≠ 0) :
    ∀ f ∈ twoForbid a b k top start, Lin.eval E f ≠ 0 := by
  simp only [twoForbid, twoRels, List.forall_mem_append, List.forall_mem_flatMap, List.forall_mem_cons, List.mem_range,
    List.not_mem_nil, false_imp_iff, implies_true, and_true] at h ⊢
  refine ⟨fun i hi => ⟨?_, ?_⟩, fun m hm => ⟨?_, ?_⟩⟩
  · simpa only [Lin.eval, hd i hi, he i hi, one_smul, add_zero] using (h.1 i hi).1
  · simpa only [Lin.eval, hd i hi, he i hi, one_smul, add_zero, neg_smul] using (h.1 i hi).2
  · rw [eval_ladder hk hd he hs]; exact (h.2 m hm).1
  · refine fun z => (h.2 m hm).2 (Eq.trans ?_ z)
    rw [eval_append, eval_scale, eval_ladder hk hd he hs m]
    simp only [Lin.eval, hd (top - m) (by omega), he (top - m) (by omega)]
    module

theorem up_lt (h : ∀ i, |e i| < 32) (hc : |c'| < 32) : ∀ m, |up e top c' m| < 32 ^ (m + 1)
  | 0 => by simpa [up] using hc
  | m + 1 => by
    have := abs_lt.1 (up_lt h hc m)
    have := abs_lt.1 (h (top - m))
    rw [up, pow_succ, abs_lt]; omega

/-- With odd digits the second coefficient is odd and short. -/
theorem twoRels_odd (h : ∀ i, e i % 2 = 1 ∧ |e i| < 32) (hc : |c'| < 32) :
    ∀ r ∈ twoRels d e k top c c', r.2 % 2 = 1 ∧ |r.2| < 32 ^ (top + 2) := by
  have one : (32 : ℤ) ^ 1 ≤ 32 ^ (top + 2) := pow_le_pow_right₀ (by decide) (by omega)
  simp only [twoRels, List.forall_mem_append, List.forall_mem_flatMap, List.forall_mem_cons, List.mem_range,
    List.not_mem_nil, false_imp_iff, implies_true, and_true, abs_neg]
  refine ⟨fun i _ => ?_, fun m hm => ?_⟩
  · have := h i; omega
  · have p : (32 : ℤ) ^ (m + 1 + 1) ≤ 32 ^ (top + 2) := pow_le_pow_right₀ (by decide) (by omega)
    have u := abs_lt.1 (up_lt (top := top) (fun i => (h i).2) hc m)
    have v := (h (top - m)).1
    have w := abs_lt.1 (h (top - m)).2
    rw [pow_succ] at p
    simp only [up, abs_lt]
    omega

/-- The ladder on the odd digits of a number. -/
theorem up_digits {σ f : ℤ} {y : ℕ} (hd : ∀ i ≤ top, d i = σ * (2 * (y >>> (5 * i) % 32 : ℕ) - 31))
    (hc : c = σ * (2 * (y >>> (5 * (top + 1)) : ℕ) + 1 - f)) :
    ∀ m ≤ top + 1, up d top c m = σ * (2 * (y >>> (5 * (top + 1 - m)) : ℕ) + 1 - 32 ^ m * f)
  | 0, _ => by simpa [up] using hc
  | m + 1, h => by
    have e : y >>> (5 * (top + 1 - m)) = y >>> (5 * (top - m)) / 32 := by
      rw [show 5 * (top + 1 - m) = 5 * (top - m) + 5 by omega, Nat.shiftRight_add, Nat.shiftRight_eq_div_pow _ 5]
    rw [up, up_digits hd hc m (by omega), hd _ (by omega), e, show top + 1 - (m + 1) = top - m by omega]
    generalize y >>> (5 * (top - m)) = z
    have : (z : ℤ) = 32 * (z / 32 : ℕ) + (z % 32 : ℕ) := by omega
    rw [this]; ring

theorem not_dvd_of_odd {n : ℕ} {z : ℤ} (h : z % 2 = 1) (l : |z| < n) : ¬ (n : ℤ) ∣ z := fun d => by
  rw [Int.eq_zero_of_abs_lt_dvd d l] at h; cases h

end NistP.Models.Vartime
