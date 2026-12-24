import Whiteout.Hints.Defs
/-! # Measurable choices of matrices -/

open MeasureTheory ProbabilityTheory Matrix
namespace AdaptiveHints.Proof
variable {H : Type} [MeasurableSpace H] {ι κ : Type}
namespace MeasM

theorem add {S T : H → Matrix ι κ ℝ} (hS : MeasM S) (hT : MeasM T) :
    MeasM (fun h => S h + T h) := fun i j => (hS i j).add (hT i j)

theorem ite {p : H → Prop} [DecidablePred p] (hp : MeasurableSet {h | p h})
    {S T : H → Matrix ι κ ℝ} (hS : MeasM S) (hT : MeasM T) :
    MeasM (fun h => if p h then S h else T h) := fun i j => by
  have : (fun h => (if p h then S h else T h) i j) = fun h => if p h then S h i j else T h i j := by
    funext h; split_ifs <;> rfl
  rw [this]
  exact Measurable.ite hp (hS i j) (hT i j)

theorem measurableSet_closed [Fintype ι] [Fintype κ] {S : H → Matrix ι κ ℝ} (hS : MeasM S)
    {K : Set (Matrix ι κ ℝ)} (hK : IsClosed K) : MeasurableSet {h | S h ∈ K} := by
  have hK' : IsClosed {A : ι → κ → ℝ | Matrix.of A ∈ K} := hK
  exact hS.measurable_pi hK'.measurableSet

end MeasM
section
variable [Fintype ι]

theorem measurableSet_posSemidef {S : H → Matrix ι ι ℝ} (hS : MeasM S) :
    MeasurableSet {h | (S h).PosSemidef} :=
  hS.measurableSet_closed isClosed_posSemidef

theorem measurableSet_posDef [DecidableEq ι] {S : H → Matrix ι ι ℝ} (hS : MeasM S) :
    MeasurableSet {h | (S h).PosDef} := by
  have : {h | (S h).PosDef} = {h | (S h).PosSemidef} ∩ {h | (S h).det = 0}ᶜ := by
    ext h
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_compl_iff]
    constructor
    · intro hp
      exact ⟨hp.posSemidef, hp.posSemidef.posDef_iff_det_ne_zero.1 hp⟩
    · rintro ⟨hp, hd⟩
      exact hp.posDef_iff_det_ne_zero.2 hd
  rw [this]
  exact (measurableSet_posSemidef hS).inter
    (measurableSet_eq_fun hS.det measurable_const).compl

end
end AdaptiveHints.Proof
