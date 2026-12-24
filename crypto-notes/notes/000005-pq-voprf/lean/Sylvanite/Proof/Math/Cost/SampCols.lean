import Sylvanite.Proof.Math.Cost.SampLaw
/-! The hybrid argument over columns, with one distinguisher for each column. -/
open scoped ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Cost
open Privacy Matrix

theorem adv_le_of_close {p p' q q' : PMF Bool} {δ : ℝ≥0∞} (h : Close δ p q) (h' : Close δ p' q') :
    p true ≤ p' true + (adv q q' + 2 * δ) := by
  have h1 := (h (· = true)).1
  have h2 := (h' (· = true)).2
  simp only [pr_true_eq] at h1 h2
  calc p true ≤ q true + δ := h1
    _ ≤ q' true + adv q q' + δ := by gcongr; exact le_add_adv _ _
    _ ≤ p' true + δ + adv q q' + δ := by gcongr
    _ = _ := by ring

theorem mix_law {C κ : Type} [Fintype κ] [DecidableEq κ] {c : ℕ} (ix : κ ≃ Fin c) (i : Fin c)
    (D U R : PMF C) :
    (D.bind fun b => (piPMF fun _ : κ => U).bind fun X => (piPMF fun _ : κ => R).map fun Y k =>
      if ix k < i then X k else if ix k = i then b else Y k) =
      piPMF fun k => if ix k = i then D else if ix k < i then U else R := by
  have h (b : C) : ((piPMF fun _ : κ => U).bind fun X => (piPMF fun _ : κ => R).map fun Y k =>
      if ix k < i then X k else if ix k = i then b else Y k) =
      piPMF fun k => if k = ix.symm i then PMF.pure b else if ix k < i then U else R := by
    have h1 (X : κ → C) := piPMF_map (fun _ : κ => R)
      fun k y => if ix k < i then X k else if ix k = i then b else y
    simp only [h1]
    rw [piPMF_bind (fun _ : κ => U) fun k x => R.map fun y =>
      if ix k < i then x else if ix k = i then b else y]
    congr 1; funext k
    by_cases h2 : ix k = i
    · have : k = ix.symm i := by simp [← h2]
      simp [this]
      exact PMF.map_const _ _
    · have : k ≠ ix.symm i := fun e => h2 (by simp [e])
      by_cases h3 : ix k < i
      · simp only [h3, this, if_true, if_false]
        exact (congrArg _ (funext fun x => PMF.map_const _ _)).trans (PMF.bind_pure _)
      · simp only [h2, h3, this, if_false]
        exact (PMF.bind_const _ _).trans (PMF.map_id _)
  simp only [h]
  rw [piPMF_bind_update]
  congr 1; funext k
  simp only [Equiv.eq_symm_apply]

variable (P : Params) (η : PMF P.Rz) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
  [DecidableEq κ] {c : ℕ} (ix : κ ≃ Fin c)

/-- The distinguisher for column `i` with exactly uniform earlier columns. -/
noncomputable def column (B : Matrix ι (Fin P.n) P.Rq → Matrix ι κ P.Rq → PMF Bool) (i : Fin c)
    (A : Matrix ι (Fin P.n) P.Rq) (b : ι → P.Rq) : PMF Bool :=
  (iidMat η (Fin P.n) κ).bind fun S => (iidMat η ι κ).bind fun E =>
    (PMF.uniformOfFintype (Matrix ι κ P.Rq)).bind fun X =>
      B A (mix ix i X b (A * S.map P.red + E.map P.red))

/-- One sample column. -/
noncomputable def sampleCol (A : Matrix ι (Fin P.n) P.Rq) : PMF (ι → P.Rq) :=
  (piPMF fun _ => η).bind fun s => (piPMF fun _ => η).map fun e => A *ᵥ (P.red ∘ s) + P.red ∘ e

theorem ex_samples (A : Matrix ι (Fin P.n) P.Rq) (f : Matrix ι κ P.Rq → ℝ≥0∞) :
    (Ex (iidMat η (Fin P.n) κ) fun S => Ex (iidMat η ι κ) fun E =>
      f (A * S.map P.red + E.map P.red)) =
    Ex (piPMF fun _ : κ => sampleCol P η A) fun x => f (Matrix.of fun r c => x c r) := by
  unfold sampleCol
  rw [ex_pi_transpose, ← piPMF_bind, ex_bind]
  congr 1; funext s
  rw [ex_pi_transpose, ← piPMF_map, ex_map]
  congr 1

theorem ex_uniform_cols (f : Matrix ι κ P.Rq → ℝ≥0∞) :
    Ex (PMF.uniformOfFintype _) f =
    Ex (piPMF fun _ : κ => PMF.uniformOfFintype (ι → P.Rq)) fun x =>
      f (Matrix.of fun r c => x c r) := by
  rw [piPMF_uniform]
  exact ex_unif_equiv (α := κ → ι → P.Rq) ((Equiv.piComm fun _ _ => P.Rq).trans Matrix.of) f

theorem column_eq (B : Matrix ι (Fin P.n) P.Rq → Matrix ι κ P.Rq → PMF Bool) (i : Fin c) (A)
    (D : PMF (ι → P.Rq)) : D.bind (column P η ix B i A) true =
      Ex (piPMF fun k => if ix k = i then D else if ix k < i then PMF.uniformOfFintype _
        else sampleCol P η A) fun x => B A (Matrix.of fun r c => x c r) true := by
  rw [← mix_law, bind_apply_ex, ex_bind]
  congr 1; funext b
  simp only [column, bind_apply_ex, ex_bind, ex_map]
  rw [ex_samples P η A fun Y => Ex (PMF.uniformOfFintype _) fun X => B A (mix ix i X b Y) true,
    ex_swap, ex_uniform_cols]
  congr 1; funext X; congr 1; funext Y
  congr 2; ext r k
  simp only [mix, Matrix.of_apply]
  split_ifs <;> rfl

/-- **Many secrets.** If each `B' i` is within `δ` of the distinguisher for column `i`, the real game exceeds the
uniform one by at most the sum of the `mlweAdv` of the `B' i` plus `c * (2 * δ)`. -/
theorem mlwe_sum (B : Matrix ι (Fin P.n) P.Rq → Matrix ι κ P.Rq → PMF Bool)
    (B' : Fin c → Matrix ι (Fin P.n) P.Rq → (ι → P.Rq) → PMF Bool) {δ : ℝ≥0∞}
    (hB : ∀ i A b, Close δ (column P η ix B i A b) (B' i A b)) :
    (Ex (PMF.uniformOfFintype _) fun A =>
      Ex (iidMat η (Fin P.n) κ) fun S => Ex (iidMat η ι κ) fun E =>
        B A (A * S.map P.red + E.map P.red) true)
      ≤ (Ex (PMF.uniformOfFintype _) fun A => Ex (PMF.uniformOfFintype _) fun Y => B A Y true)
        + (∑ i, mlweAdv P η ι (B' i) + c * (2 * δ)) := by
  let h : ℕ → ℝ≥0∞ := fun j => Ex (PMF.uniformOfFintype _) fun A =>
    Ex (piPMF fun k => if (ix k).val < j then PMF.uniformOfFintype _ else sampleCol P η A)
      fun x => B A (Matrix.of fun r c => x c r) true
  have step (i : Fin c) : h i ≤ h (i + 1) + (mlweAdv P η ι (B' i) + 2 * δ) := by
    have h1 := adv_le_of_close
      (Close.bind_left (p := PMF.uniformOfFintype _) fun A _ =>
        Close.bind_left (p := sampleCol P η A) fun b _ => hB i A b)
      (Close.bind_left (p := PMF.uniformOfFintype _) fun A _ =>
        Close.bind_left (p := PMF.uniformOfFintype (ι → P.Rq)) fun b _ => hB i A b)
    refine le_of_eq_of_le ?_ (h1.trans_eq ?_)
    · rw [bind_apply_ex]
      refine congrArg (Ex _) (funext fun A => ?_)
      rw [column_eq]; congr 2; funext k
      by_cases e : ix k = i
      · simp [e]
      · simp only [e, if_false, Fin.lt_def]
    · congr 1
      · rw [bind_apply_ex]
        refine congrArg (Ex _) (funext fun A => ?_)
        rw [column_eq]; congr 2; funext k
        by_cases e : ix k = i
        · simp [e]
        · have : (ix k).val ≠ i.val := fun hh => e (Fin.ext hh)
          simp only [e, if_false, Fin.lt_def]
          congr 1; apply propext; omega
      · unfold mlweAdv sampleCol
        congr 3
        funext A
        rw [PMF.bind_bind]
        congr 1; funext s
        rw [PMF.bind_map]; rfl
  have all (j : ℕ) (hj : j ≤ c) : h 0 ≤ h j + ∑ i : Fin c with i.val < j,
      (mlweAdv P η ι (B' i) + 2 * δ) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have e : (Finset.univ.filter fun i : Fin c => i.val < j + 1) =
          insert ⟨j, hj⟩ (Finset.univ.filter fun i : Fin c => i.val < j) := by
        ext i; simp [Fin.ext_iff]; omega
      rw [e, Finset.sum_insert (by simp), ← add_assoc]
      exact (ih (by omega)).trans (add_le_add (step ⟨j, hj⟩) le_rfl)
  have := all c le_rfl
  simp only [Fin.is_lt, Finset.filter_true, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, h, Nat.not_lt_zero, if_false, if_true] at this
  refine le_of_eq_of_le ?_ (this.trans_eq ?_)
  · exact congrArg (Ex _) (funext fun A => ex_samples P η A fun Y => B A Y true)
  · congr 2; funext A; exact (ex_uniform_cols P fun Y => B A Y true).symm

end Sylvanite.Cost
