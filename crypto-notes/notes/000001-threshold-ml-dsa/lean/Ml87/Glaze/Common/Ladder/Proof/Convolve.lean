import Ml87.Glaze.Common.Hardness
import Ml87.Glaze.Common.Ladder.Proof.Law
-- A copy of `Common.Ladder.Proof.Convolve`, cut to what is used here, with no constant changed. It reads ML-DSA-87 through its imports.
/-! # Convolution and independent draws -/
noncomputable section
namespace Common.Ladder
open Classical Finset Function
open scoped ENNReal
variable {Q A S T α β γ : Type} {R : Q → Type}

theorem pmf_bind (p : PMF α) (f : α → PMF β) : p >>= f = p.bind f := rfl
theorem pmf_pure (a : α) : (pure a : PMF α) = PMF.pure a := rfl
theorem conv_eq [Add β] (p p' : PMF β) : conv p p' = p.bind fun x => p'.map (x + ·) := rfl
theorem unif_map_equiv [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (e : α ≃ β) : (unif α).map e = unif β := by
  ext b
  rw [PMF.map_apply, tsum_eq_single (e.symm b) fun i hi => if_neg fun h => hi (by rw [h, Equiv.symm_apply_apply])]
  simp only [Equiv.apply_symm_apply, if_true, PMF.uniformOfFintype_apply, Fintype.card_congr e]
theorem unif_prod [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] :
    unif (α × β) = (unif α).bind fun a => (unif β).map (a, ·) := by
  ext ⟨a, b⟩
  rw [PMF.bind_apply, tsum_eq_single a fun i hi => by
    rw [PMF.map_apply]; simp [Prod.ext_iff, Ne.symm hi]]
  rw [PMF.map_apply, tsum_eq_single b fun i hi => by simp [Prod.ext_iff, Ne.symm hi]]
  simp only [if_true, PMF.uniformOfFintype_apply, Fintype.card_prod, Nat.cast_mul]
  rw [ENNReal.mul_inv (by simp) (by simp)]
/-! ## Independent coordinates -/
theorem each_succ (n : ℕ) (p : Fin (n + 1) → PMF β) :
    each (n + 1) p = (p 0).bind fun a => (each n fun i => p i.succ).map (Fin.cons a) := rfl
theorem each_map (n : ℕ) (p : Fin n → PMF α) (g : Fin n → α → β) :
    each n (fun i => (p i).map (g i)) = (each n p).map fun v i => g i (v i) := by
  induction n with
  | zero => simp only [each, pmf_pure, PMF.pure_map]; congr 1; exact Subsingleton.elim _ _
  | succ n ih =>
    simp only [each_succ, ih, PMF.bind_map, PMF.map_bind, PMF.map_comp]
    congr 1; funext a; simp only [Function.comp_def]; congr 1; funext v i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp
theorem each_conv [Add β] (n : ℕ) (p p' : Fin n → PMF β) :
    each n (fun i => conv (p i) (p' i)) = conv (each n p) (each n p') := by
  induction n with
  | zero => simp only [each, pmf_pure, conv_eq, PMF.pure_bind, PMF.pure_map]; congr 1; exact Subsingleton.elim _ _
  | succ n ih =>
    rw [each_succ, each_succ, each_succ, ih]
    simp only [conv_eq, PMF.bind_map, PMF.map_bind, PMF.map_comp, PMF.bind_bind, Function.comp_def]
    congr 1; funext a
    rw [PMF.bind_comm]
    congr 1; funext v; congr 1; funext a'; congr 1; funext v' i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp
theorem each_unif [Fintype β] [Nonempty β] (n : ℕ) : each n (fun _ => unif β) = unif (Fin n → β) := by
  induction n with
  | zero => ext v; simp [each, pmf_pure, PMF.pure_apply, Subsingleton.elim v Fin.elim0]
  | succ n ih =>
    rw [each_succ, ih, ← unif_map_equiv (Fin.consEquiv fun _ : Fin (n + 1) => β), unif_prod, PMF.map_bind]
    simp only [PMF.map_comp]; rfl
theorem indep₂_eq (p1 p2) : indep₂ p1 p2 = (each _ p1).bind fun x => (each _ p2).map (x, ·) := rfl
theorem indep₂_conv (p1 p1' p2 p2') : indep₂ (fun i => conv (p1 i) (p1' i)) (fun i => conv (p2 i) (p2' i)) =
    conv (indep₂ p1 p2) (indep₂ p1' p2') := by
  simp only [indep₂_eq, each_conv]
  simp only [conv_eq, PMF.bind_map, PMF.map_bind, PMF.map_comp, PMF.bind_bind, Function.comp_def]
  congr 1; funext a
  rw [PMF.bind_comm]; rfl

end Common.Ladder
