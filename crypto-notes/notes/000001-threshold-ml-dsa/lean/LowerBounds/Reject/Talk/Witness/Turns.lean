import LowerBounds.Reject.Talk.Statement
import LowerBounds.Reject.Gauss.Witness.Mldsa
/-! # Parties that keep or drop their states in turn

The parties speak in turn. Each says whether it keeps its state, by a private coin that is uniform on the unit
interval. The protocol stops at the first drop, and passes if all keep. -/
noncomputable section
namespace LowerBounds.Reject.Talk
open MeasureTheory ProbabilityTheory Real Function Set
open LowerBounds.Reject.Gauss (Vec State hell lintegral_pi_prod)
open scoped ENNReal NNReal

variable {T R n : ℕ} {D : Type} [MeasurableSpace D]

/-- A coin that is uniform on the unit interval. -/
def uniform : Measure ℝ := volume.restrict (Ioc 0 1)

instance : IsProbabilityMeasure uniform := ⟨by simp [uniform]⟩

theorem uniform_le {a : ℝ} (ha : a ≤ 1) : uniform {ω | ω ≤ a} = ENNReal.ofReal a := by
  have e : Iic a ∩ Ioc 0 1 = Ioc 0 a := by
    ext ω; simp only [mem_inter_iff, mem_Iic, mem_Ioc]
    exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans ha⟩⟩
  change uniform (Iic a) = _
  rw [uniform, Measure.restrict_apply measurableSet_Iic, e, Real.volume_Ioc, sub_zero]

/-- Party `j` keeps the state `s` with chance `keep j d s`, and says so when its turn comes. -/
def turns (S : Setting T R n 1 D ℝ) (keep : Fin T → D → State R n → ℝ) : Plain T R n 1 D ℝ Bool where
  toSetting := S
  next _ tr := if h : tr.length < T ∧ tr = List.replicate tr.length true then some ⟨tr.length, h.1⟩ else none
  send j d _ p := decide (p.2 ≤ keep j d p.1)
  verdict _ tr := if tr = List.replicate T true then some 0 else none

variable {S : Setting T R n 1 D ℝ} {keep : Fin T → D → State R n → ℝ}

theorem kept_of_run (d : D) (x : Fin T → Hold R n ℝ) (t m : ℕ) (h : (turns S keep).run d x t = List.replicate m true)
    (i : Fin T) (hi : i.val < m) : (x i).2 ≤ keep i d (x i).1 := by
  induction t generalizing m with
  | zero => cases m with
    | zero => omega
    | succ m => simp [Plain.run, List.replicate_succ] at h
  | succ t ih =>
    rw [Plain.run] at h
    split at h
    · exact ih m h hi
    · rename_i j hj
      cases m with
      | zero => omega
      | succ m =>
        rw [List.replicate_succ, List.cons.injEq] at h
        rcases (Nat.lt_succ_iff.1 hi).eq_or_lt with e | e
        · have : j = i := by
            rw [h.2] at hj
            simp only [turns] at hj
            split_ifs at hj
            exact Fin.ext (by rw [← Option.some.inj hj]; simp [e])
          subst this
          exact of_decide_eq_true h.1
        · exact ih m h.2 e

theorem run_of_kept (d : D) (x : Fin T → Hold R n ℝ) (h : ∀ i, (x i).2 ≤ keep i d (x i).1) (t : ℕ) (ht : t ≤ T) :
    (turns S keep).run d x t = List.replicate t true := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have e : (turns S keep).next d (List.replicate t true) = some ⟨t, ht⟩ := by
      simp only [turns, List.length_replicate, and_true]; rw [dif_pos (show t < T from ht)]
    rw [Plain.run, ih (by omega), e, List.replicate_succ]
    exact congrArg (· :: _) (decide_eq_true (h _))

theorem passes_turns (d : D) (x : Fin T → Hold R n ℝ) (tr : List Bool) (k : Fin 1) :
    (turns S keep).Passes d x tr k ↔ tr = List.replicate T true ∧ ∀ i, (x i).2 ≤ keep i d (x i).1 := by
  constructor
  · rintro ⟨⟨t, ht⟩, -, hv⟩
    have e : tr = List.replicate T true := by
      by_contra hne
      simp [turns, hne] at hv
    exact ⟨e, fun i => kept_of_run d x t T (ht.trans e) i i.2⟩
  · rintro ⟨rfl, h⟩
    exact ⟨⟨T, run_of_kept d x h T le_rfl⟩, by simp [turns], by simp [turns, Subsingleton.elim k 0]⟩

theorem ok_turns (hS : S.Ok) (hk : ∀ j, Measurable fun p : D × State R n => keep j p.1 p.2) : (turns S keep).Ok := by
  refine ⟨hS, fun tr a => by simp only [turns]; exact MeasurableSet.const _,
    fun tr a => by simp only [turns]; exact MeasurableSet.const _, fun j tr m => ?_⟩
  have h : MeasurableSet {p : D × Hold R n ℝ | p.2.2 ≤ keep j p.1 p.2.1} :=
    measurableSet_le measurable_snd.snd ((hk j).comp (measurable_fst.prodMk measurable_snd.fst))
  cases m
  · convert h.compl using 1
    ext p; simp [turns]
  · convert h using 1
    ext p; simp [turns]

end LowerBounds.Reject.Talk
