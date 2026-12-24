import Quantum.Proof.RangePlan
import Common.Prog
import Common.Oracle
/-! # Tables: a program inside a finite set of points has the law of uniform tables drawn whole -/
noncomputable section
namespace Quantum.Range
open Classical Common Function
open scoped ENNReal

/-- A new uniform value at one place keeps a uniform table uniform. -/
theorem resample {ι α : Type} [Fintype ι] [DecidableEq ι] {U : ι → Type} [∀ i, Fintype (U i)] [∀ i, Nonempty (U i)] (i : ι)
    (G : ((i : ι) → U i) → PMF α) :
    ((unif (U i)).bind fun v => (unif ((i : ι) → U i)).bind fun u => G (update u i v)) = (unif ((i : ι) → U i)).bind G := by
  let e : U i × ((i : ι) → U i) ≃ U i × ((i : ι) → U i) :=
    Involutive.toPerm (fun x => (x.2 i, update x.2 i x.1)) fun x => by simp
  ext a
  simp only [PMF.bind_apply, PMF.uniformOfFintype_apply, tsum_fintype, ← Finset.mul_sum]
  have key : ∑ v, ∑ u, G (update u i v) a = Fintype.card (U i) * ∑ u, G u a := by
    rw [← Fintype.sum_prod_type' fun v u => G (update u i v) a]
    refine (e.sum_comp fun x => G x.2 a).trans ?_
    rw [Fintype.sum_prod_type' fun (_ : U i) u => G u a, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [key, mul_left_comm, ← mul_assoc (_ : ℝ≥0∞)⁻¹ (Fintype.card (U i)),
    ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]

variable {Z α : Type} {V : Z → Type} [∀ z, Fintype (V z)] [∀ z, Nonempty (V z)] (F : Finset Z) (v₀ : (z : Z) → V z)

/-- The oracle that answers from T, then from u on F, and then from v₀. -/
def overT (T : (z : Z) → Option (V z)) (u : (z : F) → V z) (z : Z) : V z :=
  (T z).getD (if h : z ∈ F then u ⟨z, h⟩ else v₀ z)

theorem lazy_tables (p : Prog Z V α) (T : (z : Z) → Option (V z)) (hp : Within (fun _ => Set.univ) F p) :
    lazy (fun z => unif (V z)) p T = (unif ((z : F) → V z)).bind fun u => fixed (overT F v₀ T u) p := by
  induction p generalizing T with
  | ret a => simp [lazy, fixed]
  | draw q k ih =>
    simp only [lazy, fixed]
    rw [PMF.bind_comm]
    ext a
    simp only [PMF.bind_apply q]
    refine tsum_congr fun b => ?_
    by_cases hb : b ∈ q.support
    · rw [ih b T (hp.2 b hb)]
    · simp [PMF.apply_eq_zero_iff q b |>.2 hb]
  | ask z k ih =>
    have hz : z ∈ F := hp.1
    cases h : T z with
    | some v =>
      rw [lazy, h]
      simp only [fixed]
      rw [ih v T (hp.2 v trivial)]
      simp only [overT, h, Option.getD_some]
    | none =>
      rw [lazy, h, ← resample (U := fun z : F => V z) ⟨z, hz⟩]
      refine congrArg (unif (V z)).bind (funext fun v => ?_)
      rw [ih v _ (hp.2 v trivial)]
      refine congrArg _ (funext fun u => ?_)
      have e : overT F v₀ T (update u ⟨z, hz⟩ v) = overT F v₀ (update T z (some v)) u := by
        funext y
        by_cases hy : y = z
        · subst hy; simp [overT, h, hz]
        · by_cases hF : y ∈ F
          · simp [overT, hF, update_of_ne hy, update_of_ne (show (⟨y, hF⟩ : F) ≠ ⟨z, hz⟩ from fun e => hy (congrArg Subtype.val e))]
          · simp [overT, hF, update_of_ne hy]
      rw [e, fixed]
      simp [overT]

theorem tables : Tables := by
  intro Z α V _ _ F p v₀ φ hp
  rw [lazy_tables F v₀ p _ hp]
  simp only [PMF.bind_apply, PMF.uniformOfFintype_apply, ← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm, tsum_fintype, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← ENNReal.tsum_mul_right]
  exact tsum_congr fun a => by rw [mul_assoc, mul_comm]; rfl
end Quantum.Range
