import LowerBounds.Reject.Talk.Proof.Cells
/-! # Parties that open values until a question is decided

Each party has a value in a separable metric space. The parties speak in turn, and each names a smaller and smaller
ball around its value. The protocol stops and passes once every tuple of values that fits the messages lies in a given
open set. So it passes exactly when the tuple of values lies in that set. It never rejects, and else talks forever. -/
noncomputable section
namespace LowerBounds.Reject.Talk
open MeasureTheory Function Set TopologicalSpace

variable {X : Type} [PseudoMetricSpace X] [SeparableSpace X] [Nonempty X]

variable {T R n : ℕ} {D Ω : Type} [MeasurableSpace D] [MeasurableSpace Ω]

/-- The party that speaks at turn `t`. -/
def turn (hT : 0 < T) (t : ℕ) : Fin T := ⟨t % T, Nat.mod_lt _ hT⟩

/-- The first `t` messages when the values are `v`. -/
def said (hT : 0 < T) (v : Fin T → X) : ℕ → List ℕ
  | 0 => []
  | t + 1 => cell t (v (turn hT t)) :: said hT v t

/-- Every tuple of values that fits the messages lies in `O`. -/
def Decided (hT : 0 < T) (O : Set (Fin T → X)) (tr : List ℕ) : Prop := ∀ v, said hT v tr.length = tr → v ∈ O

open Classical in
/-- Party `j`'s value is `f j d p` when it holds `p`. The parties open their values until the question is decided. -/
def opening (hT : 0 < T) (S : Setting T R n 1 D Ω) (f : Fin T → D → Hold R n Ω → X) (O : Set (Fin T → X)) :
    Plain T R n 1 D Ω ℕ where
  toSetting := S
  next _ tr := if Decided hT O tr then none else some (turn hT tr.length)
  send j d tr p := cell tr.length (f j d p)
  verdict _ _ := some 0

variable {hT : 0 < T} {S : Setting T R n 1 D Ω} {f : Fin T → D → Hold R n Ω → X} {O : Set (Fin T → X)}

theorem length_said (v : Fin T → X) (t : ℕ) : (said hT v t).length = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [said, ih]

theorem cell_of_said {v v' : Fin T → X} {t : ℕ} (h : said hT v' t = said hT v t) {m : ℕ} (hm : m < t) :
    cell m (v' (turn hT m)) = cell m (v (turn hT m)) := by
  induction t with
  | zero => omega
  | succ t ih =>
    simp only [said, List.cons.injEq] at h
    rcases (Nat.lt_succ_iff.1 hm).eq_or_lt with rfl | e
    exacts [h.1, ih h.2 e]

theorem exists_decided (hO : IsOpen O) {v : Fin T → X} (hv : v ∈ O) : ∃ t, Decided hT O (said hT v t) := by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hO v hv
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (half_pos hε)
  refine ⟨N * T + T, fun v' h => hb ((dist_pi_lt_iff hε).2 fun i => ?_)⟩
  rw [length_said] at h
  have e : turn hT (N * T + i) = i := Fin.ext (by simp [turn, Nat.mod_eq_of_lt i.2])
  have h1 := cell_of_said h (m := N * T + i) (by have := i.2; omega)
  rw [e] at h1
  refine (dist_of_cell h1).trans_le ?_
  have h2 : (N : ℝ) ≤ ((N * T + i : ℕ) : ℝ) := by exact_mod_cast (Nat.le_mul_of_pos_right N hT).trans (Nat.le_add_right _ _)
  calc 2 / (((N * T + i : ℕ) : ℝ) + 1) ≤ 2 / (N + 1 : ℝ) := by gcongr
    _ = 2 * (1 / (N + 1 : ℝ)) := by ring
    _ ≤ ε := by linarith

theorem run_opening (d : D) (x : Fin T → Hold R n Ω) (t : ℕ) :
    ∃ m, (opening hT S f O).run d x t = said hT (fun i => f i d (x i)) m ∧
      (m = t ∨ Decided hT O (said hT (fun i => f i d (x i)) m)) := by
  induction t with
  | zero => exact ⟨0, rfl, .inl rfl⟩
  | succ t ih =>
    obtain ⟨m, h, hm⟩ := ih
    by_cases hd : Decided hT O (said hT (fun i => f i d (x i)) m)
    · have e : (opening hT S f O).next d (said hT (fun i => f i d (x i)) m) = none := if_pos hd
      exact ⟨m, by rw [Plain.run, h, e], .inr hd⟩
    · have e : (opening hT S f O).next d (said hT (fun i => f i d (x i)) m) =
          some (turn hT (said hT (fun i => f i d (x i)) m).length) := if_neg hd
      refine ⟨m + 1, ?_, .inl (by rw [hm.resolve_right hd])⟩
      rw [Plain.run, h, e]
      simp only [opening, length_said, said]

/-- Some transcript passes exactly when the tuple of values lies in the open set. -/
theorem passes_opening (hO : IsOpen O) (d : D) (x : Fin T → Hold R n Ω) (k : Fin 1) :
    (∃ tr, (opening hT S f O).Passes d x tr k) ↔ (fun i => f i d (x i)) ∈ O := by
  constructor
  · rintro ⟨tr, ⟨t, rfl⟩, hn, -⟩
    obtain ⟨m, h, -⟩ := run_opening (hT := hT) (S := S) (f := f) (O := O) d x t
    rw [h] at hn
    have hd : Decided hT O (said hT (fun i => f i d (x i)) m) := by
      by_contra hd
      exact absurd ((if_neg hd).symm.trans hn) (by simp)
    exact hd _ (by rw [length_said])
  · intro hv
    obtain ⟨t, ht⟩ := exists_decided (hT := hT) hO hv
    obtain ⟨m, h, hm⟩ := run_opening (hT := hT) (S := S) (f := f) (O := O) d x t
    refine ⟨_, ⟨t, h⟩, if_pos (hm.elim (fun e => e ▸ ht) id), ?_⟩
    rw [Subsingleton.elim k 0]; rfl

theorem ok_opening [MeasurableSpace X] [OpensMeasurableSpace X] (hS : S.Ok)
    (hf : ∀ j, Measurable fun p : D × Hold R n Ω => f j p.1 p.2) : (opening hT S f O).Ok :=
  ⟨hS, fun tr a => by simp only [opening]; exact MeasurableSet.const _,
    fun tr a => by simp only [opening]; exact MeasurableSet.const _,
    fun j tr m => ((measurable_cell tr.length).comp (hf j)) (measurableSet_singleton m)⟩

end LowerBounds.Reject.Talk
