import LatticeCommitment.Basic
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.Distributions.Uniform

/-! Statistical distance for distributions with infinite support, such as the random limbs. -/
open Finset ENNReal FiniteLaw

namespace LatticeCommitment
variable {A B : Type*}

/-- The mean of g under p. -/
noncomputable def mean (p : PMF A) (g : A → ℝ≥0∞) : ℝ≥0∞ := ∑' x, p x * g x

/-- Every test, which accepts x with probability g(x), accepts a sample from p with probability at most ε above that
for q. This says that the statistical distance is at most ε. -/
def Near (ε : ℝ) (p q : PMF A) : Prop := ∀ g : A → ℝ≥0∞, (∀ x, g x ≤ 1) → mean p g ≤ mean q g + .ofReal ε

theorem mean_pure (a : A) (g : A → ℝ≥0∞) : mean (.pure a) g = g a := by
  rw [mean, tsum_eq_single a fun b hb => by simp [hb]]; simp

theorem mean_bind (p : PMF A) (f : A → PMF B) (g : B → ℝ≥0∞) : mean (p.bind f) g = mean p fun a => mean (f a) g := by
  simp only [mean, PMF.bind_apply, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left, mul_assoc]
  exact ENNReal.tsum_comm

theorem mean_map (p : PMF A) (f : A → B) (g : B → ℝ≥0∞) : mean (p.map f) g = mean p fun a => g (f a) := by
  simp [PMF.map, mean_bind, mean_pure]

theorem mean_comm (p : PMF A) (q : PMF B) (g : A → B → ℝ≥0∞) :
    mean p (fun a => mean q (g a)) = mean q fun b => mean p fun a => g a b := by
  simp only [mean, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]; simp only [mul_left_comm]

theorem mean_const (p : PMF A) (c : ℝ≥0∞) : mean p (fun _ => c) = c := by simp [mean, ENNReal.tsum_mul_right]

theorem mean_add (p : PMF A) (g h : A → ℝ≥0∞) : mean p (fun a => g a + h a) = mean p g + mean p h := by
  simp [mean, mul_add, ENNReal.tsum_add]

theorem mean_mono {p : PMF A} {g h : A → ℝ≥0∞} (H : ∀ a ∈ p.support, g a ≤ h a) : mean p g ≤ mean p h :=
  ENNReal.tsum_le_tsum fun a => by
    by_cases e : p a = 0
    · simp [e]
    · exact mul_le_mul_right (H a e) _

theorem mean_le_one (p : PMF A) {g : A → ℝ≥0∞} (H : ∀ a, g a ≤ 1) : mean p g ≤ 1 :=
  (mean_mono fun a _ => H a).trans (mean_const p 1).le

theorem mean_compl (p : PMF A) {g : A → ℝ≥0∞} (H : ∀ a, g a ≤ 1) : mean p g + mean p (fun a => 1 - g a) = 1 := by
  rw [← mean_add]; simp only [add_tsub_cancel_of_le (H _), mean_const]

namespace Near
variable {ε ε' : ℝ} {p q r : PMF A}

theorem refl (p : PMF A) : Near 0 p p := fun _ _ => by simp

theorem mono (h : Near ε p q) (H : ε ≤ ε') : Near ε' p q := fun g hg => (h g hg).trans (by gcongr)

theorem trans (h : Near ε p q) (h' : Near ε' q r) (h0 : 0 ≤ ε) (h0' : 0 ≤ ε') : Near (ε + ε') p r := fun g hg => by
  rw [ofReal_add h0 h0', add_comm (ENNReal.ofReal ε), ← add_assoc]
  exact (h g hg).trans (by gcongr; exact h' g hg)

theorem symm (h : Near ε p q) : Near ε q p := fun g hg => by
  have := h (fun a => 1 - g a) fun _ => tsub_le_self
  have fin : mean q (fun a => 1 - g a) ≠ ⊤ := ne_top_of_le_ne_top one_ne_top (mean_le_one q fun _ => tsub_le_self)
  refine (ENNReal.add_le_add_iff_right fin).1 ?_
  rw [mean_compl q hg, add_assoc, add_comm (ENNReal.ofReal ε)]
  refine (mean_compl p hg).ge.trans ?_
  gcongr

theorem of_dominated (h : ∀ g, .ofReal (1 - ε) * mean p g ≤ mean q g) : Near ε p q := fun g hg =>
  calc mean p g ≤ (.ofReal (1 - ε) + .ofReal ε) * mean p g :=
        le_mul_of_one_le_left' (by simpa using ofReal_add_le (p := 1 - ε) (q := ε))
    _ ≤ _ := by
        rw [add_mul]; gcongr
        exacts [h g, mul_le_of_le_one_right' (mean_le_one p hg)]

theorem bind_left (h : Near ε p q) (f : A → PMF B) : Near ε (p.bind f) (q.bind f) := fun g hg => by
  rw [mean_bind, mean_bind]; exact h _ fun a => mean_le_one _ hg

theorem map (h : Near ε p q) (f : A → B) : Near ε (p.map f) (q.map f) := h.bind_left _

theorem bind_right (p : PMF A) {f f' : A → PMF B} (h : ∀ a ∈ p.support, Near ε (f a) (f' a)) :
    Near ε (p.bind f) (p.bind f') := fun g hg => by
  rw [mean_bind, mean_bind, ← mean_const p (.ofReal ε), ← mean_add]
  exact mean_mono fun a m => h a m g hg
end Near

/-- On finite types, Near is the statistical distance SD. -/
theorem near_iff_SD [Fintype A] (p q : PMF A) {ε : ℝ} (h0 : 0 ≤ ε) :
    Near ε p q ↔ SD (fun a => (p a).toReal) (fun a => (q a).toReal) ≤ ε := by
  have dist : ∀ p : PMF A, IsDist fun a => (p a).toReal := fun p => ⟨fun _ => toReal_nonneg, by
    rw [← toReal_sum fun a _ => p.apply_ne_top a, ← tsum_fintype (L := .unconditional _), p.tsum_coe, toReal_one]⟩
  have real : ∀ (p : PMF A) (g : A → ℝ≥0∞), (∀ a, g a ≤ 1) → mean p g = .ofReal (∑ a, (p a).toReal * (g a).toReal) :=
    fun p g hg => by
      rw [ofReal_sum_of_nonneg fun _ _ => by positivity, mean, tsum_fintype]
      refine sum_congr rfl fun a _ => ?_
      rw [← toReal_mul, ofReal_toReal (mul_ne_top (p.apply_ne_top a) (ne_top_of_le_ne_top one_ne_top (hg a)))]
  constructor
  · intro h
    classical
    have hg : ∀ a, (if q a ≤ p a then (1 : ℝ≥0∞) else 0) ≤ 1 := fun a => by split_ifs <;> simp
    have := h _ hg
    rw [real p _ hg, real q _ hg, ← ofReal_add (by positivity) h0, ofReal_le_ofReal_iff (by positivity)] at this
    have e : ∑ a, |(p a).toReal - (q a).toReal| = ∑ a, (2 * ((p a).toReal * (if q a ≤ p a then (1 : ℝ≥0∞) else 0).toReal
        - (q a).toReal * (if q a ≤ p a then (1 : ℝ≥0∞) else 0).toReal) - (p a).toReal + (q a).toReal) :=
      sum_congr rfl fun a _ => by
        have := toReal_le_toReal (q.apply_ne_top a) (p.apply_ne_top a)
        split_ifs with c
        · rw [abs_of_nonneg (sub_nonneg.2 (this.2 c))]; simp; ring
        · rw [abs_of_nonpos (sub_nonpos.2 (not_le.1 (mt this.1 c)).le)]; simp; ring
    rw [SD, e, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_sub_distrib, (dist p).sum_one, (dist q).sum_one]
    linarith
  · intro h g hg
    rw [real p g hg, real q g hg, ← ofReal_add (by positivity) h0]
    have := advantage_le_SD (dist p) (dist q) (fun a => (g a).toReal) (fun _ => toReal_nonneg)
      fun a => by simpa using toReal_mono one_ne_top (hg a)
    exact ofReal_le_ofReal (by linarith)

theorem toReal_map_uniform [Fintype A] [Nonempty A] [DecidableEq B] (f : A → B) :
    (fun b => ((PMF.uniformOfFintype A).map f b).toReal) = law (unif A) f := by
  funext b
  rw [PMF.map_apply, tsum_fintype, toReal_sum fun a _ => by split_ifs <;> simp]
  exact sum_congr rfl fun a _ => by by_cases e : f a = b <;> simp [e, eq_comm (a := b), unif]

#print axioms near_iff_SD
end LatticeCommitment
