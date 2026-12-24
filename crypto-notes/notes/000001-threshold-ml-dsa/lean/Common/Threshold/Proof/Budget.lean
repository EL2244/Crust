import Common.Threshold.Proof.Fixed
import Common.Threshold.Proof.Control
/-! # Chances of failure that add up along a program

The results of a distribution `μ` that fail a property `P` have chance at most `ε`: this is written `Bnd μ P ε`. Such
bounds add up along a sequence of steps, and a bound that depends on the first result of a sequence is paid on average. The
last part gives the marginal of independent draws: a mean over `each n f` of a value of its `j`-th draw is the mean over
`f j`. -/
noncomputable section
namespace Common.Threshold.Witness
open Classical Function Common
open scoped ENNReal

variable {α β : Type}

/-- The results of `μ` that fail `P` have chance at most `ε`. -/
def Bnd (μ : PMF α) (P : α → Prop) (ε : ℝ≥0∞) : Prop := μ.toOuterMeasure {a | ¬ P a} ≤ ε

theorem bnd_of_support {μ : PMF α} {P : α → Prop} (h : ∀ a ∈ μ.support, P a) : Bnd μ P 0 := by
  unfold Bnd
  rw [nonpos_iff_eq_zero, PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
  exact fun a ha hn => hn (h a ha)

theorem bnd_le_one (μ : PMF α) (P : α → Prop) : Bnd μ P 1 := by
  unfold Bnd
  calc μ.toOuterMeasure {a | ¬ P a} ≤ μ.toOuterMeasure Set.univ := μ.toOuterMeasure.mono (Set.subset_univ _)
    _ = 1 := (PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (Set.subset_univ _)

theorem Bnd.mono {μ : PMF α} {P P' : α → Prop} {ε ε' : ℝ≥0∞} (h : Bnd μ P ε) (hP : ∀ a ∈ μ.support, P a → P' a)
    (hε : ε ≤ ε') : Bnd μ P' ε' := by
  unfold Bnd at *
  refine le_trans (PMF.toOuterMeasure_mono μ fun a ⟨ha, hs⟩ => ?_) (h.trans hε)
  exact fun hp => ha (hP a hs hp)

/-- Bounds add up along a sequence. -/
theorem Bnd.bind {μ : PMF α} {k : α → PMF β} {A : α → Prop} {P : β → Prop} {ε₁ ε₂ : ℝ≥0∞} (h₁ : Bnd μ A ε₁)
    (h₂ : ∀ a ∈ μ.support, A a → Bnd (k a) P ε₂) : Bnd (μ.bind k) P (ε₁ + ε₂) := by
  unfold Bnd at *
  rw [PMF.toOuterMeasure_bind_apply]
  have pt : ∀ a, μ a * (k a).toOuterMeasure {b | ¬ P b} ≤ {a | ¬ A a}.indicator μ a + μ a * ε₂ := by
    intro a
    by_cases hs : a ∈ μ.support
    · by_cases hA : A a
      · have : a ∉ {a | ¬ A a} := fun h => h hA
        rw [Set.indicator_of_notMem this, zero_add]
        gcongr; exact h₂ a hs hA
      · rw [Set.indicator_of_mem (show a ∈ {a | ¬ A a} from hA)]
        refine le_trans ?_ le_self_add
        calc μ a * (k a).toOuterMeasure {b | ¬ P b} ≤ μ a * 1 := by gcongr; exact bnd_le_one (k a) P
          _ = μ a := mul_one _
    · rw [PMF.mem_support_iff, not_not] at hs
      simp [hs]
  calc ∑' a, μ a * (k a).toOuterMeasure {b | ¬ P b} ≤ ∑' a, ({a | ¬ A a}.indicator μ a + μ a * ε₂) :=
        ENNReal.tsum_le_tsum pt
    _ = μ.toOuterMeasure {a | ¬ A a} + ε₂ := by
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, PMF.toOuterMeasure_apply]
    _ ≤ ε₁ + ε₂ := by gcongr

/-- A bound that depends on the first result is paid on average. -/
theorem Bnd.bind_mean {μ : PMF α} {k : α → PMF β} {P : β → Prop} {ε : α → ℝ≥0∞}
    (h : ∀ a ∈ μ.support, Bnd (k a) P (ε a)) : Bnd (μ.bind k) P (∑' a, μ a * ε a) := by
  unfold Bnd at *
  rw [PMF.toOuterMeasure_bind_apply]
  refine ENNReal.tsum_le_tsum fun a => ?_
  by_cases hs : a ∈ μ.support
  · gcongr; exact h a hs
  · rw [PMF.mem_support_iff, not_not] at hs
    simp [hs]

theorem bnd_map {μ : PMF α} {f : α → β} {P : β → Prop} {ε : ℝ≥0∞} : Bnd (μ.map f) P ε ↔ Bnd μ (fun a => P (f a)) ε := by
  unfold Bnd
  rw [PMF.toOuterMeasure_map_apply]
  rfl

/-- A sequence whose first part fails with chance at most `ε`, and whose rest always holds after a good first result. -/
theorem Bnd.then {μ : PMF α} {k : α → PMF β} {A : α → Prop} {P : β → Prop} {ε : ℝ≥0∞} (h₁ : Bnd μ A ε)
    (h₂ : ∀ a ∈ μ.support, A a → ∀ b ∈ (k a).support, P b) : Bnd (μ.bind k) P ε := by
  simpa using h₁.bind fun a ha hA => bnd_of_support (h₂ a ha hA)

/-- A proposition that fails with chance at most `ε` holds with chance at least `1 - ε`. -/
theorem Bnd.true_ge {μ : PMF Prop} {ε : ℝ≥0∞} (h : Bnd μ (fun b => b) ε) : 1 - ε ≤ μ True := by
  unfold Bnd at h
  have e : {b : Prop | ¬ b} = {False} := by
    ext b; show ¬ b ↔ b = False
    exact ⟨fun h => propext ⟨fun x => (h x).elim, False.elim⟩, fun h => h ▸ id⟩
  rw [e, PMF.toOuterMeasure_apply_singleton] at h
  have one : μ True + μ False = 1 := by
    have cover : μ.support ⊆ ({True, False} : Finset Prop) := fun b _ => by
      by_cases hb : b
      · simp [eq_true hb]
      · simp [eq_false hb]
    have t := (PMF.toOuterMeasure_apply_eq_one_iff μ _).2 cover
    rw [PMF.toOuterMeasure_apply_finset] at t
    rwa [Finset.sum_pair (by simp)] at t
  rw [tsub_le_iff_right, ← one]
  gcongr

/-- The mean over independent draws of a value of the `j`-th draw is the mean over that draw alone. -/
theorem mean_each {Q : Type} {R : Q → Type} (g : (x : Q) → R x) {n : ℕ} (f : Fin n → Prog Q R α) (j : Fin n)
    (φ : α → ℝ≥0∞) : ∑' v, fixed g (each n f) v * φ (v j) = ∑' a, fixed g (f j) a * φ a := by
  rw [fixed_each_swap g f j]
  simp only [PMF.bind_apply]
  simp_rw [← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun a => ?_
  have hv : ∀ v, fixed g (f j) a * fixed g (each n fun i => if i = j then Prog.ret a else f i) v * φ (v j) =
      fixed g (f j) a * fixed g (each n fun i => if i = j then Prog.ret a else f i) v * φ a := by
    intro v
    by_cases hs : v ∈ (fixed g (each n fun i => if i = j then Prog.ret a else f i)).support
    · have := mem_support_each g _ v hs j
      simp only [if_true, fixed_ret, PMF.support_pure, Set.mem_singleton_iff] at this
      rw [this]
    · rw [PMF.mem_support_iff, not_not] at hs
      simp [hs]
  simp_rw [hv, mul_assoc]
  rw [ENNReal.tsum_mul_left]
  simp_rw [mul_comm _ (φ a)]
  rw [ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one, mul_comm]
end Common.Threshold.Witness
