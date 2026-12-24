import Ogive.Statement.Row
import Common.Tools.Mean
/-! # Uniform bytes as integers and as digits, and digits by rejection -/
noncomputable section
namespace Ogive.Ints.Digits
open Classical Finset Common
open scoped ENNReal NNReal

/-! ## Bytes -/
theorem mean_bytes {n M : ℕ} [NeZero M] (h : 256 ^ n = M) (g : ℕ → ℝ≥0∞) :
    mean (unif (Rime.B n)) (fun b => g (Rime.le b)) = mean (unif (Fin M)) fun U => g U := by
  subst h
  rw [← mean_unif_congr finFunctionFinEquiv fun U => g U.val]
  simp only [finFunctionFinEquiv_apply]
  rfl
theorem map_le {β : Type} {n M : ℕ} [NeZero M] (h : 256 ^ n = M) (f : ℕ → β) :
    (fun b => f (Rime.le b)) <$> unif (Rime.B n) = (fun U : Fin M => f U) <$> unif _ :=
  ext_mean fun g => by simp only [mean_map']; exact mean_bytes h fun x => g (f x)
/-- The digits of uniform bytes in the base m are uniform. -/
theorem mean_places {n m l : ℕ} [NeZero m] (h : 256 ^ n = m ^ l) (g : (Fin l → Fin m) → ℝ≥0∞) :
    mean (unif (Rime.B n)) (fun b => g fun p => .ofNat m (Rime.le b / m ^ p.val)) = mean (unif _) g := by
  rw [mean_bytes h fun x => g fun p => .ofNat m (x / m ^ p.val), ← mean_unif_congr finFunctionFinEquiv.symm g]
  exact mean_congr _ fun U _ => congrArg g (funext fun p => Fin.ext (finFunctionFinEquiv_symm_apply_val U p).symm)
theorem mean_cast {M m l : ℕ} [NeZero M] [NeZero m] (h : M = m) (g : (Fin l → ZMod m) → ℝ≥0∞) :
    mean (unif (Fin l → Fin M)) (fun v => g fun p => (v p).val) = mean (unif _) g := by
  subst h
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne M)
  exact mean_congr _ fun v _ => congrArg g (funext fun p => ZMod.natCast_zmod_val (n := k + 1) (v p))
theorem mean_cons {α : Type} [Fintype α] [Nonempty α] (n : ℕ) (g : (Fin (n + 1) → α) → ℝ≥0∞) :
    mean (unif _) g = mean (unif α) fun x => mean (unif (Fin n → α)) fun v => g (Fin.cons x v) := by
  rw [← mean_unif_prod fun z : α × (Fin n → α) => g (Fin.cons z.1 z.2), ← mean_unif_congr (Fin.consEquiv fun _ => α) g]
  rfl
/-- A draw whose values have the law u, up to a factor. -/
theorem eq_unless {β : Type} {p : PMF (Option β)} {u : PMF β} {c : ℝ≥0∞} (h : ∀ g, mean p (·.elim 0 g) = c * mean u g) :
    p = unless' (Option.isNone <$> p) u := ext_mean fun g => by
  have split (G : Option β → ℝ≥0∞) (o : Option β) : G o = ind (o = none) * G none + o.elim 0 fun b => G (some b) := by cases o <;> simp [ind]
  simp only [unless', mean_bind', mean_map']
  rw [mean_congr _ fun o _ => split g o, mean_congr _ fun o _ => split (fun o => mean (if o.isNone then pure none else some <$> u) g) o,
    mean_add, mean_add, h, h]
  simp

/-! ## Rejection -/
variable (B : ℕ) [NeZero B]
/-- N uniform letters below B. -/
def letters (N : ℕ) : PMF (List ℕ) := (fun b : Fin N → Fin B => .ofFn fun i => (b i).val) <$> unif _
theorem mean_letters_zero (G : List ℕ → ℝ≥0∞) : mean (letters B 0) G = G [] := by simp [letters]
theorem mean_letters_succ (N : ℕ) (G : List ℕ → ℝ≥0∞) :
    mean (letters B (N + 1)) G = mean (unif (Fin B)) fun x => mean (letters B N) fun l => G (x.val :: l) := by
  simp only [letters, mean_map', mean_cons N, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]
variable (M : ℕ) [NeZero M]
/-- The first n letters below a, modulo M. -/
def kept (a : ℕ) (l : List ℕ) (n : ℕ) : Option (Fin n → Fin M) :=
  if (l.filter (· < a)).length < n then none else some fun p => .ofNat M ((l.filter (· < a)).getD p 0)
theorem kept_zero (a : ℕ) (l : List ℕ) : kept M a l 0 = some default := by
  rw [kept, if_neg (Nat.not_lt_zero _)]; exact congrArg _ (Subsingleton.elim _ _)
theorem kept_nil (a n : ℕ) : kept M a [] (n + 1) = none := by simp [kept]
theorem kept_cons (a x : ℕ) (l : List ℕ) (n : ℕ) :
    kept M a (x :: l) (n + 1) = if x < a then (kept M a l n).map (Fin.cons (.ofNat M x)) else kept M a l (n + 1) := by
  unfold kept
  by_cases h : x < a
  · simp only [List.filter_cons, h, decide_true, if_true, List.length_cons, Nat.add_lt_add_iff_right]
    split_ifs
    · rfl
    · exact congrArg some (funext fun p => by cases p using Fin.cases <;> rfl)
  · simp only [List.filter_cons, h, decide_false, Bool.false_eq_true, if_false]
theorem sum_mod (f : Fin M → ℝ≥0∞) : ∀ k, ∑ x ∈ range (k * M), f (.ofNat M x) = k * ∑ r, f r
  | 0 => by simp
  | k + 1 => by
    rw [Nat.succ_mul, sum_range_add, sum_mod f k, Nat.cast_succ, add_mul, one_mul, ← Fin.sum_univ_eq_sum_range fun x => f (.ofNat M (k * M + x))]
    exact congrArg _ (sum_congr rfl fun r _ => congrArg f (Fin.ext (by rw [Fin.val_ofNat, Nat.mul_add_mod', Nat.mod_eq_of_lt r.2])))
variable {B M} {k j : ℕ} (hB : B = k * M + j)
include hB
/-- A letter is kept with the chance k M / B, and its value is then uniform. -/
theorem mean_letter (f : Fin M → ℝ≥0∞) (c : ℝ≥0∞) : mean (unif (Fin B)) (fun x => if x.val < k * M then f (.ofNat M x) else c) =
    (k * M : ℕ) / B * mean (unif _) f + j / B * c := by
  have M0 : (M : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
  rw [mean_unif, mean_unif, Fin.sum_univ_eq_sum_range (fun x => if x < k * M then f (.ofNat M x) else c) B, Fintype.card_fin, Fintype.card_fin]
  conv_lhs => rw [hB, sum_range_add, ← hB]
  rw [sum_congr rfl fun x hx => if_pos (mem_range.1 hx), sum_congr rfl fun x _ => if_neg (by omega : ¬ k * M + x < k * M), sum_const,
    card_range, nsmul_eq_mul, sum_mod, Nat.cast_mul, ENNReal.add_div]
  simp only [div_eq_mul_inv]
  congr 1
  · rw [← mul_one (_ * _ * _), ← ENNReal.mul_inv_cancel M0 (ENNReal.natCast_ne_top M)]; ring
  · ring
/-- If the letters do not run out, the values are uniform. -/
theorem mean_kept : ∀ N n, ∃ c : ℝ≥0∞, ∀ g, mean (letters B N) (fun l => (kept M (k * M) l n).elim 0 g) = c * mean (unif _) g
  | N, 0 => ⟨1, fun g => by
    simp only [kept_zero, Option.elim, mean_const, one_mul]
    exact ((mean_congr _ fun v _ => congrArg g (Subsingleton.elim _ _)).trans (mean_const _ _)).symm⟩
  | 0, n + 1 => ⟨0, fun g => by simp [mean_letters_zero, kept_nil]⟩
  | N + 1, n + 1 => by
    obtain ⟨c, hc⟩ := mean_kept N n
    obtain ⟨c', hc'⟩ := mean_kept N (n + 1)
    refine ⟨(k * M : ℕ) / B * c + j / B * c', fun g => ?_⟩
    rw [mean_letters_succ, add_mul, mul_assoc, mul_assoc _ c', ← hc' g, mean_cons n g, ← mean_mul _ c, ← mean_letter hB]
    refine mean_congr _ fun x _ => ?_
    simp only [kept_cons]
    split_ifs
    · rw [← hc]
      exact mean_congr _ fun l _ => by cases kept M (k * M) l n <;> rfl
    · rfl
/-- An exponential moment bounds the chance to run out. -/
theorem fails_le {μ r : ℝ≥0∞} (h1 : 1 ≤ μ) (h : (k * M : ℕ) / B + j / B * μ ≤ r * μ) :
    ∀ N n, mean (letters B N) (fun l => μ * ind (kept M (k * M) l n = none)) ≤ r ^ N * μ ^ n
  | N, 0 => by simp [kept_zero]
  | 0, n + 1 => by simpa [mean_letters_zero, kept_nil, pow_succ] using le_mul_of_one_le_left' (one_le_pow₀ h1)
  | N + 1, n + 1 => by
    rw [mean_letters_succ]
    refine le_trans (mean_mono _ fun x _ => ?_) ((mean_letter hB (fun _ => r ^ N * μ ^ n) (r ^ N * μ ^ (n + 1))).trans_le ?_)
    · simp only [kept_cons]
      split_ifs
      · simpa only [Option.map_eq_none_iff] using fails_le h1 h N n
      · exact fails_le h1 h N (n + 1)
    · rw [mean_const]
      calc _ = r ^ N * μ ^ n * ((k * M : ℕ) / B + j / B * μ) := by ring
        _ ≤ r ^ N * μ ^ n * (r * μ) := by gcongr
        _ = _ := by ring
/-- The moment at the base u / w. -/
theorem fails_le_pow {N n K u w : ℕ} (w0 : 0 < w) (wu : w ≤ u) (h : (k * M * w + j * u) ^ N * u ^ n * (2 ^ K * w) ≤ u * ((B * u) ^ N * w ^ n)) :
    mean (letters B N) (fun l => ind (kept M (k * M) l n = none)) ≤ 1 / 2 ^ K := by
  have w0 : (0 : ℝ≥0) < w := by exact_mod_cast w0
  have wu : (w : ℝ≥0) ≤ u := by exact_mod_cast wu
  have u0 := w0.trans_le wu
  have B0 : (0 : ℝ≥0) < B := by exact_mod_cast NeZero.pos B
  have f := fails_le hB (μ := (u / w : ℝ≥0)) (r := ((k * M * w + j * u : ℕ) / (B * u : ℕ) : ℝ≥0))
    (ENNReal.one_le_coe_iff.2 ((one_le_div₀ w0).2 wu)) (le_of_eq ?_) N n
  · rw [mean_mul] at f
    refine (ENNReal.mul_le_mul_iff_right (ENNReal.coe_ne_zero.2 (div_pos u0 w0).ne') ENNReal.coe_ne_top).1 (f.trans ?_)
    rw [mul_one_div, ← ENNReal.coe_pow, ← ENNReal.coe_pow, ← ENNReal.coe_mul, ← ENNReal.coe_two, ← ENNReal.coe_pow, ← ENNReal.coe_div (by simp),
      ENNReal.coe_le_coe, div_pow, div_pow, div_mul_div_comm, div_div, div_le_div_iff₀ (by push_cast; positivity) (by positivity), mul_comm (w : ℝ≥0)]
    exact_mod_cast h
  · generalize k * M = a
    rw [← ENNReal.coe_natCast a, ← ENNReal.coe_natCast j, ← ENNReal.coe_natCast B, ← ENNReal.coe_div B0.ne', ← ENNReal.coe_div B0.ne',
      ← ENNReal.coe_mul, ← ENNReal.coe_mul, ← ENNReal.coe_add, ENNReal.coe_inj]
    push_cast
    field_simp
end Ogive.Ints.Digits
