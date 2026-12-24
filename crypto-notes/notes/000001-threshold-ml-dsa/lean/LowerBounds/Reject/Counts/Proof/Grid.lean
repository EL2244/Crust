import LowerBounds.Reject.Counts.Proof.Volume
/-! # A bound over all widths, checked on a grid

The kept fraction of the boxes rises with the width, and the share of sums within the bound falls. So between two
neighbouring widths of a grid the factor is at most the fraction at the upper one times the share at the lower one.
These are ratios of integers. -/
namespace LowerBounds.Reject.Counts
open Finset

/-- `n!` times the volume formula, on integers. -/
def ihInt (n : ℕ) (L s : ℤ) : ℤ :=
  ∑ i ∈ range (n + 1), ((n.descFactorial i / i.factorial : ℕ) : ℤ) *
    ((-1) ^ i * if 0 ≤ s - i * L then (s - i * L) ^ n else 0)

/-- `T! (2 m)^T` times the share at the width `m`. -/
def keepInt (T r m : ℕ) : ℤ := ihInt T (2 * m) (T * m + r) - ihInt T (2 * m) (T * m - r)

/-- The check along the grid: from `m` on, the factor is at most `c / 10^9`. -/
def walk (T β r c : ℕ) : ℕ → List ℕ → Bool
  | m, [] => keepInt T r m * 10 ^ 9 ≤ c * (T.factorial * (2 * m) ^ T : ℕ)
  | m, m' :: l => decide (m' ^ T * keepInt T r m * 10 ^ 9 ≤ c * ((m' + β) ^ T * (T.factorial * (2 * m) ^ T) : ℕ)) &&
      decide (0 < m') && walk T β r c m' l

theorem ihInt_cast (n : ℕ) (L s : ℤ) : (ihInt n L s : ℝ) = n.factorial * ih n n L s := by
  unfold ihInt ih pw
  rw [mul_sum]
  push_cast [← Nat.choose_eq_descFactorial_div_factorial]
  refine sum_congr rfl fun i _ => ?_
  have e : (0 ≤ s - i * L) ↔ (0 : ℝ) ≤ s - i * L := by exact_mod_cast Iff.rfl
  have : (n.factorial : ℝ) ≠ 0 := by positivity
  simp only [e]
  split_ifs
  · field_simp
  · simp

theorem share_eq (T r : ℕ) {m : ℕ} (hm : 0 < m) :
    share T r m = keepInt T r m / (T.factorial * (2 * m) ^ T) := by
  have h : (0 : ℝ) < m := by exact_mod_cast hm
  unfold keepInt share
  push_cast [ihInt_cast]
  rw [show (T : ℝ) * m + r = 2 * m * (T / 2 + r / (2 * m)) by field_simp,
    show (T : ℝ) * m - r = 2 * m * (T / 2 - r / (2 * m)) by field_simp, ih_scale _ (by positivity),
    ih_scale _ (by positivity)]
  field_simp

theorem kept_mono (T : ℕ) {β x y : ℝ} (hβ : 0 ≤ β) (hx : 0 < x) (h : x ≤ y) : (x / (x + β)) ^ T ≤ (y / (y + β)) ^ T := by
  refine pow_le_pow_left₀ (by positivity) ?_ T
  rw [div_le_div_iff₀ (by positivity) (by linarith)]
  nlinarith

theorem share_nonneg (T : ℕ) {r m : ℝ} (hr : 0 ≤ r) (hm : 0 < m) : 0 ≤ share T r m :=
  sub_nonneg.2 (ih_mono T (by linarith [show 0 ≤ r / (2 * m) by positivity]))

theorem walk_sound (T β r c : ℕ) : ∀ (l : List ℕ) (m : ℕ), 0 < m → walk T β r c m l = true → ∀ x : ℝ, m ≤ x →
    Widths.realFactor β (fun _ : Fin T => x) r ≤ c / 10 ^ 9
  | [], m, hm, h, x, hx => by
    have h0 : (0 : ℝ) < m := by exact_mod_cast hm
    have h1 : (keepInt T r m : ℝ) * 10 ^ 9 ≤ c * (T.factorial * (2 * m) ^ T) := by
      simp only [walk, decide_eq_true_eq] at h; exact_mod_cast h
    refine (realFactor_le (by positivity) (by positivity) h0 hx).trans ?_
    refine (mul_le_of_le_one_left (share_nonneg T (by positivity) h0)
      (pow_le_one₀ (by have := h0.trans_le hx; positivity) ?_)).trans ?_
    · have := h0.trans_le hx
      rw [div_le_one (by positivity)]; linarith [show (0 : ℝ) ≤ β by positivity]
    · rwa [share_eq T r hm, div_le_div_iff₀ (by positivity) (by positivity)]
  | m' :: l, m, hm, h, x, hx => by
    simp only [walk, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases le_total x m' with hx' | hx'
    · have h0 : (0 : ℝ) < m := by exact_mod_cast hm
      have h0' : (0 : ℝ) < m' := by exact_mod_cast h.1.2
      have h1 : (m' : ℝ) ^ T * keepInt T r m * 10 ^ 9 ≤ c * ((m' + β) ^ T * (T.factorial * (2 * m) ^ T)) := by
        exact_mod_cast h.1.1
      refine (realFactor_le (by positivity) (by positivity) h0 hx).trans
        ((mul_le_mul_of_nonneg_right (kept_mono T (by positivity) (h0.trans_le hx) hx')
          (share_nonneg T (by positivity) h0)).trans ?_)
      rwa [share_eq T r hm, div_pow, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    · exact walk_sound T β r c l m' h.1.2 h.2 x hx'

/-- The whole check: the first width, the walk, and the power `e` against `d / n`. -/
def checks (e T β c n d m : ℕ) (l : List ℕ) : Bool :=
  decide (0 < m) && decide (m ^ T * 10 ^ 9 ≤ c * (m + β) ^ T) && walk T β (524091 + T) c m l &&
    decide (0 < n) && decide (c ^ e * n ≤ d * (10 ^ 9) ^ e)

theorem checks_sound {e T β c n d m : ℕ} {l : List ℕ} (h : checks e T β c n d m l = true) {x : ℝ} (hx : 0 < x) :
    Widths.realFactor β (fun _ : Fin T => x) (524091 + T) ^ e ≤ d / n := by
  simp only [checks, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hm, h1⟩, h2⟩, hn⟩, h3⟩ := h
  have h0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hc : Widths.realFactor β (fun _ : Fin T => x) (524091 + T) ≤ c / 10 ^ 9 := by
    rcases le_total x m with hx' | hx'
    · refine (realFactor_le_kept (by positivity) hx).trans ((kept_mono T (by positivity) hx hx').trans ?_)
      rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      exact_mod_cast h1
    · exact_mod_cast walk_sound T β (524091 + T) c l m hm h2 x hx'
  have hp : 0 ≤ Widths.realFactor β (fun _ : Fin T => x) (524091 + T) :=
    mul_nonneg (prod_nonneg fun _ _ => by positivity) ENNReal.toReal_nonneg
  refine (pow_le_pow_left₀ hp hc _).trans ?_
  rw [div_pow, div_le_div_iff₀ (by positivity) hn']
  exact_mod_cast h3

end LowerBounds.Reject.Counts
