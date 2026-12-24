import Sylvanite.Spec.Reductions
import Sylvanite.Proof.Math.Oracle.Basic
/-! From many Module-LWE secrets to one. -/
open Matrix ENNReal
namespace Sylvanite
open Privacy

section Ex
variable {α β : Type}

theorem ex_swap (p : PMF α) (q : PMF β) (f : α → β → ℝ≥0∞) :
    (Ex p fun a => Ex q fun b => f a b) = Ex q fun b => Ex p fun a => f a b := by
  simp only [Ex, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  exact tsum_congr fun b => tsum_congr fun a => mul_left_comm _ _ _

theorem bind_apply_ex (p : PMF α) (k : α → PMF β) (b : β) : p.bind k b = Ex p fun a => k a b := rfl

theorem ex_unif_equiv [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (e : α ≃ β)
    (f : β → ℝ≥0∞) :
    Ex (PMF.uniformOfFintype β) f = Ex (PMF.uniformOfFintype α) fun a => f (e a) := by
  simp only [Ex, PMF.uniformOfFintype_apply, Fintype.card_congr e]
  exact (e.tsum_eq fun b => _ * f b).symm

theorem ex_unif_prod [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (f : α × β → ℝ≥0∞) :
    Ex (PMF.uniformOfFintype (α × β)) f
      = Ex (PMF.uniformOfFintype α) fun a => Ex (PMF.uniformOfFintype β) fun b => f (a, b) := by
  simp only [Ex, PMF.uniformOfFintype_apply, ENNReal.tsum_prod', ← ENNReal.tsum_mul_left,
    Fintype.card_prod, Nat.cast_mul, ← mul_assoc]
  rw [ENNReal.mul_inv (by simp) (by simp)]

theorem card_mul_ex_unif [Fintype α] [Nonempty α] (f : α → ℝ≥0∞) :
    Fintype.card α * Ex (PMF.uniformOfFintype α) f = ∑ a, f a := by
  simp only [Ex, PMF.uniformOfFintype_apply, tsum_fintype, ← Finset.mul_sum, ← mul_assoc]
  rw [ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]

theorem piPMF_bind_update {κ : Type} [Fintype κ] [DecidableEq κ] (D : PMF α) (X : κ → PMF α)
    (i : κ) : (D.bind fun b => piPMF fun c => if c = i then PMF.pure b else X c)
      = piPMF fun c => if c = i then D else X c := by
  classical
  ext x
  simp only [PMF.bind_apply, piPMF_apply]
  rw [tsum_eq_single (x i)]
  · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    simp only [if_true, PMF.pure_apply, one_mul]
    congr 1
    exact Finset.prod_congr rfl fun c hc => by simp [Finset.ne_of_mem_erase hc]
  · intro b hb
    rw [Finset.prod_eq_zero (Finset.mem_univ i), mul_zero]
    simp [PMF.pure_apply, Ne.symm hb]

/-- A matrix with independent entries from `η`. -/
noncomputable def iidMat (η : PMF α) (ι κ : Type) [Fintype ι] [Fintype κ] : PMF (Matrix ι κ α) :=
  piPMF fun _ => piPMF fun _ => η

theorem ex_pi_transpose {ι κ : Type} [Fintype ι] [Fintype κ] (η : PMF α)
    (f : Matrix ι κ α → ℝ≥0∞) :
    Ex (iidMat η ι κ) f = Ex (piPMF fun _ : κ => piPMF fun _ : ι => η) fun x =>
      f (Matrix.of fun r c => x c r) := by
  refine ((Equiv.piComm fun (_ : κ) (_ : ι) => α).trans Matrix.of).tsum_eq _ |>.symm.trans ?_
  refine tsum_congr fun x => ?_
  congr 1
  exact Finset.prod_comm

theorem ex_iid_rows {ι ι' κ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] (η : PMF α)
    (f : Matrix ι κ α → Matrix ι' κ α → ℝ≥0∞) :
    (Ex (iidMat η (ι ⊕ ι') κ) fun E => f E.toRows₁ E.toRows₂)
      = Ex (iidMat η ι κ) fun a => Ex (iidMat η ι' κ) fun b => f a b := by
  have h := piPMF_sum (α := fun _ : ι ⊕ ι' => κ → α) fun _ => piPMF fun _ : κ => η
  refine (congrArg (fun p => Ex p fun E : ι ⊕ ι' → κ → α =>
    f (Matrix.toRows₁ E) (Matrix.toRows₂ E)) h).trans ?_
  simp only [ex_bind, ex_map]; rfl
end Ex

/-- The hybrid argument over columns, for any two column laws. -/
theorem columns_le {Mt C κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ] (μ : PMF Mt)
    (Rl : Mt → PMF C) (U : PMF C) (f : Mt → (κ → C) → PMF Bool) :
    (Ex μ fun A => Ex (piPMF fun _ => Rl A) fun x => f A x true)
      ≤ (Ex μ fun A => Ex (piPMF fun _ => U) fun x => f A x true) + Fintype.card κ *
        adv (μ.bind fun A => (Rl A).bind fun b => (PMF.uniformOfFintype κ).bind fun i =>
            (piPMF fun c => if c = i then PMF.pure b
              else if Fintype.equivFin κ c < Fintype.equivFin κ i then U else Rl A).bind (f A))
          (μ.bind fun A => U.bind fun b => (PMF.uniformOfFintype κ).bind fun i =>
            (piPMF fun c => if c = i then PMF.pure b
              else if Fintype.equivFin κ c < Fintype.equivFin κ i then U else Rl A).bind (f A)) := by
  set e := Fintype.equivFin κ
  let h : ℕ → ℝ≥0∞ := fun j => Ex μ fun A =>
    Ex (piPMF fun c => if (e c).val < j then U else Rl A) fun x => f A x true
  have key : ∀ (D : Mt → PMF C) (s : ℕ),
      (∀ A i, (fun c => if c = i then D A else if e c < e i then U else Rl A)
        = fun c => if (e c).val < (e i).val + s then U else Rl A) →
      Fintype.card κ * (μ.bind fun A => (D A).bind fun b => (PMF.uniformOfFintype κ).bind fun i =>
        (piPMF fun c => if c = i then PMF.pure b
          else if e c < e i then U else Rl A).bind (f A)) true
        = ∑ j ∈ Finset.range (Fintype.card κ), h (j + s) := by
    intro D s hD
    have : ∀ A, ((D A).bind fun b => (PMF.uniformOfFintype κ).bind fun i =>
        (piPMF fun c => if c = i then PMF.pure b else if e c < e i then U else Rl A).bind (f A))
        = (PMF.uniformOfFintype κ).bind fun i =>
          (piPMF fun c => if (e c).val < (e i).val + s then U else Rl A).bind (f A) := fun A => by
      rw [PMF.bind_comm]
      congr 1; funext i
      rw [← PMF.bind_bind, piPMF_bind_update, hD]
    simp only [this]
    rw [PMF.bind_comm, bind_apply_ex, card_mul_ex_unif, ← Fin.sum_univ_eq_sum_range (fun j => h (j + s)),
      ← e.sum_comp]
    rfl
  have k0 := key Rl 0 fun A i => by
    funext c
    by_cases hc : c = i
    · simp [hc]
    · simp only [hc, if_false, Fin.lt_def, add_zero]
  have k1 := key (fun _ => U) 1 fun A i => by
    funext c
    by_cases hc : c = i
    · simp [hc]
    · have : (e c).val ≠ (e i).val := fun hh => hc (e.injective (Fin.ext hh))
      simp only [hc, if_false, Fin.lt_def]
      congr 1; apply propext; omega
  have h0 : (Ex μ fun A => Ex (piPMF fun _ => Rl A) fun x => f A x true) = h 0 := by simp [h]
  have hK : (Ex μ fun A => Ex (piPMF fun _ => U) fun x => f A x true) = h (Fintype.card κ) := by
    simp [h]
  rw [h0, hK]
  generalize (μ.bind fun A => (Rl A).bind _) = p at k0 ⊢
  generalize (μ.bind fun A => U.bind _) = p' at k1 ⊢
  have hfin : ∑ j ∈ Finset.range (Fintype.card κ), h (j + 1) ≠ ∞ := by
    rw [← k1]; exact ENNReal.mul_ne_top (by simp) (p'.apply_ne_top _)
  rw [← ENNReal.add_le_add_iff_left hfin, ← Finset.sum_range_succ', Finset.sum_range_succ]
  simp only [add_zero] at k0
  rw [← k0, ← k1, add_comm (h _), ← add_assoc, ← mul_add]
  gcongr
  exact le_add_adv p p'

variable (P : Params) (η : PMF P.Rz) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
  [DecidableEq κ] [Nonempty κ]

/-- **Many secrets.** `A S + E` may be replaced by a uniform matrix at one MLWE term per column. -/
theorem mlwe_columns (B : Matrix ι (Fin P.n) P.Rq → Matrix ι κ P.Rq → PMF Bool) :
    (Ex (PMF.uniformOfFintype _) fun A =>
      Ex (iidMat η (Fin P.n) κ) fun S => Ex (iidMat η ι κ) fun E =>
        B A (A * S.map P.red + E.map P.red) true)
      ≤ (Ex (PMF.uniformOfFintype _) fun A => Ex (PMF.uniformOfFintype _) fun Y => B A Y true)
        + Fintype.card κ * mlweAdv P η ι (Suite.oneColumn P η B) := by
  have h := columns_le (κ := κ) (PMF.uniformOfFintype (Matrix ι (Fin P.n) P.Rq))
    (fun A => (piPMF fun _ => η).bind fun s => (piPMF fun _ => η).map fun e =>
      A *ᵥ (P.red ∘ s) + P.red ∘ e) (PMF.uniformOfFintype (ι → P.Rq))
    fun A x => B A (Matrix.of fun r c => x c r)
  refine le_of_eq_of_le ?_ (h.trans_eq ?_)
  · congr 1; funext A
    rw [ex_pi_transpose, ← piPMF_bind, ex_bind]
    congr 1; funext s
    rw [ex_pi_transpose, ← piPMF_map, ex_map]
    congr 1
  congr 2
  · funext A
    rw [piPMF_uniform]
    exact (ex_unif_equiv (α := κ → ι → P.Rq) ((Equiv.piComm fun _ _ => P.Rq).trans Matrix.of)
      fun Y => B A Y true).symm
  · unfold mlweAdv Suite.oneColumn
    congr 2
    funext A
    rw [PMF.bind_bind]
    congr 1; funext s
    rw [PMF.bind_map]; rfl

end Sylvanite
