import LowerBounds.Reject.Talk.Calls.Held.Statement
import LowerBounds.Reject.Talk.Calls.Held.Proof.Shift
import LowerBounds.Reject.Gauss.Proof.Local
/-! # The terms given their sums -/
noncomputable section
namespace LowerBounds.Reject.Talk.Held
open MeasureTheory ProbabilityTheory Real Function Finset
open LowerBounds.Reject.Gauss (Vec State hell Weights level gain discount rarity)
open scoped ENNReal NNReal

variable {T R n J : ℕ} {D Ω Msg C Γ : Type} [MeasurableSpace D] [MeasurableSpace Ω] [MeasurableSpace Γ] [Fintype C]
  {P : Held T R n J D Ω Msg C Γ}

theorem measurable_fit (j : Fin T) : Measurable fun p : State R n × (Option C → State R n) => P.fit j p.1 p.2 :=
  Measurable.of_eval fun e => by
    unfold fit
    split_ifs
    · exact (Measurable.of_eval fun rk => by fun_prop).prodMk (Measurable.of_eval fun rk => by fun_prop)
    · fun_prop

theorem mem_reach {j : Fin T} {e : Option C} : e ∈ P.reach j ↔ ∀ c ∈ e, j ∈ P.parties c := by simp [reach]

omit [Fintype C] in
theorem keyVar_nonneg (j : Fin T) (e : Option C) (r : Fin R) : 0 ≤ P.keyVar j e r := sq_nonneg _

theorem pieceVar_nonneg (h : P.PiecesOk) (j : Fin T) (e : Option C) (r : Fin R) : 0 ≤ P.pieceVar j e r := by
  refine mul_nonneg ?_ (sq_nonneg _)
  cases e
  exacts [h.2.1 j r, h.2.2.1 _ r]

theorem sums_stateDist (j : Fin T) : P.sums.gauss.stateDist j =
    gaussState (fun r => ∑ e ∈ P.reach j, P.keyVar j e r) fun r => ∑ e ∈ P.reach j, P.pieceVar j e r := by
  unfold Gauss.Model.stateDist Gauss.Model.keyDist Gauss.Model.pieceDist Gauss.Model.pieceVar gaussState
  congr 2 <;> funext rk <;> congr 2
  · exact sq_sqrt (sum_nonneg fun e _ => keyVar_nonneg j e _)
  · exact sum_mul _ _ _

open Classical in
theorem fit_eq (j : Fin T) (s : State R n) (f : Option C → State R n) (e : Option C) : P.fit j s f e =
    (shift (P.reach j) (fun e rk => P.keyVar j e rk.1) s.1 (fun e => (f e).1) e,
      shift (P.reach j) (fun e rk => P.pieceVar j e rk.1) s.2 (fun e => (f e).2) e) := by
  unfold fit
  split_ifs with he
  · exact Prod.ext (funext fun rk => (if_pos (mem_reach.2 he)).symm) (funext fun rk => (if_pos (mem_reach.2 he)).symm)
  · exact Prod.ext (funext fun rk => (if_neg (mt mem_reach.1 he)).symm) (funext fun rk => (if_neg (mt mem_reach.1 he)).symm)

/-- Keys and pieces apart: the sums and the fresh terms, sorted by kind. -/
theorem preserving_sort (j : Fin T) :
    MeasurePreserving (fun p : State R n × (Option C → State R n) =>
        ((p.1.1, fun e => (p.2 e).1), (p.1.2, fun e => (p.2 e).2))) ((P.sums.gauss.stateDist j).prod (P.fresh j))
      (((Measure.pi fun rk : Fin R × Fin n => gaussianReal 0 (∑ e ∈ P.reach j, P.keyVar j e rk.1).toNNReal).prod
          (Measure.pi fun e => Measure.pi fun rk : Fin R × Fin n => gaussianReal 0 (P.keyVar j e rk.1).toNNReal)).prod
        ((Measure.pi fun rk : Fin R × Fin n => gaussianReal 0 (∑ e ∈ P.reach j, P.pieceVar j e rk.1).toNNReal).prod
          (Measure.pi fun e => Measure.pi fun rk : Fin R × Fin n => gaussianReal 0 (P.pieceVar j e rk.1).toNNReal))) := by
  rw [sums_stateDist]
  exact (preserving_middle _ _ _ _).comp ((MeasurePreserving.id _).prod
    (measurePreserving_arrowProdEquivProdArrow (Vec R n) (Vec R n) (Option C) _ _))

theorem preserving_fit (h : P.PiecesOk) (j : Fin T) :
    MeasurePreserving (fun p => P.fit j p.1 p.2) ((P.sums.gauss.stateDist j).prod (P.fresh j)) (P.fresh j) := by
  classical
  have h1 := (((measurePreserving_arrowProdEquivProdArrow (Vec R n) (Vec R n) (Option C) _ _).symm _).comp
    ((preserving_shift (P.reach j) (fun e (rk : Fin R × Fin n) => P.keyVar j e rk.1)
      fun e rk => keyVar_nonneg j e rk.1).prod
    (preserving_shift (P.reach j) (fun e (rk : Fin R × Fin n) => P.pieceVar j e rk.1)
      fun e rk => pieceVar_nonneg h j e rk.1))).comp (preserving_sort j)
  convert h1 using 1
  · funext p e
    rw [fit_eq]; congr
  · rfl

theorem fits_holds : Fits := by
  intro T R n J D Ω Msg C Γ _ _ _ _ P j h
  classical
  refine ⟨preserving_fit h j, ?_⟩
  have h1 := (measurePreserving_fst.comp (preserving_sort (P := P) j)).quasiMeasurePreserving.ae
    (sum_shift (P.reach j) (fun e (rk : Fin R × Fin n) => P.keyVar j e rk.1) fun e rk => keyVar_nonneg j e rk.1)
  have h2 := (measurePreserving_snd.comp (preserving_sort (P := P) j)).quasiMeasurePreserving.ae
    (sum_shift (P.reach j) (fun e (rk : Fin R × Fin n) => P.pieceVar j e rk.1) fun e rk => pieceVar_nonneg h j e rk.1)
  filter_upwards [h1, h2] with p k1 k2
  simp only [fit_eq]
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_sum]; convert k1 <;> rfl
  · rw [Prod.snd_sum]; convert k2 <;> rfl

end LowerBounds.Reject.Talk.Held
