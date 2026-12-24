import LowerBounds.Reject.Proof.Free
import LowerBounds.Reject.Proof.Quantile
/-! # Plays in which the first parties hold chosen states -/
noncomputable section
namespace LowerBounds.Reject.Check
open Classical Common Function Finset
open scoped ENNReal

variable {U R Z D : Type} {T : ℕ}

/-- Parties before `k` hold the states `s`; the others draw honest states. -/
def σk (A : Fin T → Party U R Z) (k : ℕ) (s : Fin T → U × R) : Fin T → PMF (U × R) :=
  fun i => if (i : ℕ) < k then PMF.pure (s i) else (A i).state

theorem passUnder_pure (s : Fin T → U × R) (acc : (Fin T → U × R) → ℝ≥0∞) :
    passUnder (fun i => PMF.pure (s i)) acc = acc s := by
  unfold passUnder
  rw [mean_each, tsum_eq_single s]
  · simp
  · intro x hx
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
    rw [prod_eq_zero (mem_univ i) (by simp [PMF.pure_apply, hi]), zero_mul]

theorem update_σk (A : Fin T → Party U R Z) (k : ℕ) (j : Fin T) (hj : (j : ℕ) = k) (s : Fin T → U × R)
    (y : U × R) : update (σk A k s) j (PMF.pure y) = σk A (k + 1) (update s j y) := by
  funext i
  by_cases h : i = j
  · subst h; simp [σk, hj]
  · have h' : (i : ℕ) ≠ k := fun e => h (Fin.ext (e.trans hj.symm))
    rw [update_of_ne h]
    simp only [σk, update_of_ne h]
    by_cases hi : (i : ℕ) < k
    · rw [if_pos hi, if_pos (by omega)]
    · rw [if_neg hi, if_neg (by omega)]

theorem step_eq (A : Fin T → Party U R Z) (k : ℕ) (j : Fin T) (hj : (j : ℕ) = k) (s : Fin T → U × R)
    (acc : (Fin T → U × R) → ℝ≥0∞) :
    passUnder (σk A k s) acc = mean (A j).state fun y => passUnder (σk A (k + 1) (update s j y)) acc := by
  unfold passUnder
  rw [mean_slice _ j]
  have : σk A k s j = (A j).state := by simp [σk, hj]
  rw [this]
  congr 1; funext y
  rw [slice_pure, update_σk A k j hj]

theorem σk_self (A : Fin T → Party U R Z) (j : Fin T) (s : Fin T → U × R) : σk A j s j = (A j).state := by
  simp [σk]

theorem σk_zero (A : Fin T → Party U R Z) (s : Fin T → U × R) : σk A 0 s = fun j => (A j).state := by
  funext i; simp [σk]

theorem σk_free (A : Fin T → Party U R Z) (k : ℕ) (s : Fin T → U × R) (hs : Possible A s) (i : Fin T) :
    (σk A k s i).support ⊆ (A i).state.support := by
  intro y hy
  simp only [σk] at hy
  split_ifs at hy
  · rw [PMF.support_pure] at hy; rw [hy]; exact hs i
  · exact hy

theorem possible_update (A : Fin T → Party U R Z) (s : Fin T → U × R) (hs : Possible A s) (j : Fin T) (y : U × R)
    (hy : y ∈ (A j).state.support) : Possible A (update s j y) := by
  intro i
  by_cases h : i = j
  · subst h; simpa using hy
  · simpa [update_of_ne h] using hs i

theorem possible_exists (A : Fin T → Party U R Z) : ∃ s, Possible A s :=
  ⟨fun i => (A i).state.support_nonempty.some, fun i => (A i).state.support_nonempty.some_mem⟩

theorem passUnder_le_one (σ : Fin T → PMF (U × R)) {acc : (Fin T → U × R) → ℝ≥0∞} (h : ∀ x, acc x ≤ 1) :
    passUnder σ acc ≤ 1 := mean_le_one _ h

/-- Averaging over the other parties does not raise the error of party `j`'s simulation. -/
theorem err_step (A : Fin T → Party U R Z) (j : Fin T) (s : Fin T → U × R) (acc : (Fin T → U × R) → ℝ≥0∞)
    (E : ErrorMeasure U Z) :
    E.err ((A j).shown fun y => passUnder (σk A (j + 1) (update s j y)) acc) ≤
      mean (each T (σk A j s)) fun x => E.err ((A j).shown fun y => acc (update x j y)) := by
  have e1 : (fun y => passUnder (σk A (j + 1) (update s j y)) acc) = slice (σk A j s) j acc := by
    funext y; rw [slice_pure, update_σk A j j rfl]; rfl
  rw [e1, shown_slice]
  exact E.mix _ _ _

theorem mean_mul_left (p : PMF D) (c : ℝ≥0∞) (f : D → ℝ≥0∞) : mean p (fun d => c * f d) = c * mean p f := by
  unfold mean
  rw [← ENNReal.tsum_mul_left]
  exact tsum_congr fun d => by ring

theorem mean_tsum (p : PMF D) (w : Z → ℝ≥0∞) (f : D → Z → ℝ≥0∞) :
    mean p (fun d => ∑' z, w z * f d z) = ∑' z, w z * mean p fun d => f d z := by
  unfold mean
  simp only [← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  exact tsum_congr fun z => tsum_congr fun d => by ring

theorem pass_le_one (g : Game D U R Z T) (σ : D → Fin T → PMF (U × R)) : g.passWith σ ≤ 1 :=
  mean_le_one _ fun d => mean_le_one _ fun x => g.acc_le d x

end LowerBounds.Reject.Check
