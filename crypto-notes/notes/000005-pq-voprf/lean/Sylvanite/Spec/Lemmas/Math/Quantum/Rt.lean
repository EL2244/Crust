import Sylvanite.Spec.Lemmas.Math.Oracle.Basic
import Sylvanite.Spec.Lemmas.Math.Quantum.Defs
import Sylvanite.Spec.Lemmas.Eqns.Math.Quantum.Defs
/-!
The square root `rt` on ℝ≥0∞ with triangle inequalities under sums and expectations `Ex`, and the squared norm `nsq`
of vectors and its splitting by projections `proj`.
-/
open ENNReal
namespace Sylvanite.Quantum
variable {B : Type} [Fintype B] {α ι : Type}

theorem rt_sq (x : ℝ≥0∞) : rt x ^ 2 = x := by
  rw [rt, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
theorem rt_of_sq (x : ℝ≥0∞) : rt (x ^ 2) = x := by
  rw [rt, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
theorem rt_mul (x y : ℝ≥0∞) : rt (x * y) = rt x * rt y :=
  ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
theorem rt_mono {x y : ℝ≥0∞} (h : x ≤ y) : rt x ≤ rt y := ENNReal.rpow_le_rpow h (by norm_num)
@[simp] theorem rt_zero : rt 0 = 0 := by simp [rt]
@[simp] theorem rt_one : rt 1 = 1 := by simp [rt]
theorem le_sq_of_rt_le {x y : ℝ≥0∞} (h : rt x ≤ y) : x ≤ y ^ 2 := by
  rw [← rt_sq x]; gcongr
theorem rt_le_of_le_sq {x y : ℝ≥0∞} (h : x ≤ y ^ 2) : rt x ≤ y := (rt_mono h).trans_eq (rt_of_sq y)
theorem rt_sq_mul (c x : ℝ≥0∞) : rt (c ^ 2 * x) = c * rt x := by rw [rt_mul, rt_of_sq]
theorem rt_add_le (x y : ℝ≥0∞) : rt (x + y) ≤ rt x + rt y := by
  refine rt_le_of_le_sq ?_
  rw [add_sq, rt_sq, rt_sq]; gcongr; exact le_self_add

theorem rt_sum_le (s : Finset ι) {f g e : ι → ℝ≥0∞}
    (h : ∀ i ∈ s, rt (f i) ≤ rt (g i) + rt (e i)) :
    rt (∑ i ∈ s, f i) ≤ rt (∑ i ∈ s, g i) + rt (∑ i ∈ s, e i) := by
  have := ENNReal.Lp_add_le s (fun i => rt (g i)) (fun i => rt (e i)) (p := 2) one_le_two
  simp only [ENNReal.rpow_two, rt_sq] at this
  exact (rt_mono (Finset.sum_le_sum fun i hi => le_sq_of_rt_le (h i hi))).trans this

theorem rt_tsum_le {ι : Type*} {f g e : ι → ℝ≥0∞} (h : ∀ i, rt (f i) ≤ rt (g i) + rt (e i)) :
    rt (∑' i, f i) ≤ rt (∑' i, g i) + rt (∑' i, e i) := by
  refine rt_le_of_le_sq ?_
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => le_sq_of_rt_le ?_
  have := ENNReal.Lp_add_le s (fun i => rt (g i)) (fun i => rt (e i)) (p := 2) one_le_two
  simp only [ENNReal.rpow_two, rt_sq] at this
  refine ((rt_mono (Finset.sum_le_sum fun i _ => le_sq_of_rt_le (h i))).trans this).trans ?_
  exact add_le_add (rt_mono (ENNReal.sum_le_tsum s)) (rt_mono (ENNReal.sum_le_tsum s))

theorem rt_Ex_le (p : PMF α) {f g e : α → ℝ≥0∞}
    (h : ∀ a ∈ p.support, rt (f a) ≤ rt (g a) + rt (e a)) :
    rt (Ex p f) ≤ rt (Ex p g) + rt (Ex p e) := by
  refine rt_tsum_le fun a => ?_
  by_cases ha : p a = 0
  · simp [ha]
  · rw [rt_mul, rt_mul, rt_mul, ← mul_add]; gcongr; exact h a ha

/-- The same with a constant error. -/
theorem rt_Ex_le_add (p : PMF α) {f g : α → ℝ≥0∞} {d : ℝ≥0∞}
    (h : ∀ a ∈ p.support, rt (f a) ≤ rt (g a) + d) : rt (Ex p f) ≤ rt (Ex p g) + d := by
  have := rt_Ex_le p (f := f) (g := g) (e := fun _ => d ^ 2) (by simpa only [rt_of_sq] using h)
  rwa [ex_const, rt_of_sq] at this

theorem nsq_smul (c : ℂ) (ψ : Vec B) : nsq (c • ψ) = ‖c‖ₑ ^ 2 * nsq ψ := by
  simp [nsq, Finset.mul_sum, mul_pow, enorm_mul]
theorem nsq_eq_ofReal (ψ : Vec B) : nsq ψ = ENNReal.ofReal (∑ b, ‖ψ b‖ ^ 2) := by
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
  simp [nsq, ENNReal.ofReal_pow]
theorem nsq_eq_zero {ψ : Vec B} : nsq ψ = 0 ↔ ψ = 0 := by
  simp [nsq, funext_iff]
theorem Ket.nsq_eq (ψ : Ket B) : nsq ψ.1 = 1 := by rw [nsq_eq_ofReal, ψ.2, ofReal_one]

theorem rt_nsq_add (ψ φ : Vec B) : rt (nsq (ψ + φ)) ≤ rt (nsq ψ) + rt (nsq φ) :=
  rt_sum_le _ fun b _ => by simp only [rt_of_sq]; exact enorm_add_le _ _

theorem nsq_par (ψ φ : Vec B) : nsq (ψ + φ) + nsq (ψ - φ) = 2 * nsq ψ + 2 * nsq φ := by
  simp only [nsq, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  have := parallelogram_law_with_nnnorm ℂ (ψ b) (φ b)
  simp only [enorm_eq_nnnorm, Pi.add_apply, Pi.sub_apply]
  rw [← mul_add]
  exact_mod_cast this

omit [Fintype B] in
theorem proj_apply (p : B → Prop) [DecidablePred p] (ψ : Vec B) (b : B) :
    proj p ψ b = if p b then ψ b else 0 := by by_cases h : p b <;> simp [proj, h]

omit [Fintype B] in
theorem proj_add_not (p : B → Prop) (ψ : Vec B) : proj p ψ + proj (fun b => ¬ p b) ψ = ψ := by
  funext b; by_cases h : p b <;> simp [proj, h]

theorem nsq_proj_add (p : B → Prop) (ψ : Vec B) :
    nsq (proj p ψ) + nsq (proj (fun b => ¬ p b) ψ) = nsq ψ := by
  simp only [nsq, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun b _ => by by_cases h : p b <;> simp [proj, h]

theorem nsq_proj_le (p : B → Prop) (ψ : Vec B) : nsq (proj p ψ) ≤ nsq ψ :=
  le_self_add.trans_eq (nsq_proj_add p ψ)

/-- The projections on the fibres of `g` split the weight. -/
theorem sum_nsq_proj {β : Type} [Fintype β] (g : B → β) (ψ : Vec B) :
    ∑ i, nsq (proj (fun b => g b = i) ψ) = nsq ψ := by
  classical
  simp only [nsq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single (g b)] <;> simp +contextual [proj_apply, eq_comm]

end Sylvanite.Quantum
