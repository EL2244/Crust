import Graupel.Keygen.Whole.Proof.Groups
import Graupel.Statement.IdealKeygen.Game
import Common.Tools.LatticeSum
import Common.Tools.Product
/-! # Key generation: the errors of the groups are the noise of the rows -/
noncomputable section
namespace Graupel.Keygen.Whole.Start
open Classical Finset Function Common Common.Subgaussian
open IdealKeygen (narrowError narrowErrors narrowSk narrowOk)
open scoped ENNReal
attribute [local irreducible] rowsUnderSk rowsUnderOk indep

section
variable {ι κ β γ : Type} [Fintype ι] [Fintype κ]
theorem indep_eq_pi (P : ι → PMF β) : indep P = pi P := PMF.ext (indep_apply P)
theorem mean_pi_equiv (e : κ ≃ ι) (P : ι → PMF β) (G : (ι → β) → ℝ≥0∞) :
    mean (pi P) G = mean (pi fun k => P (e k)) fun y => G fun i => y (e.symm i) := by
  rw [mean, mean, ← (e.arrowCongr (.refl β)).tsum_eq]
  refine tsum_congr fun y => congrArg (· * _) ?_
  rw [pi_apply, pi_apply, ← e.prod_comp]
  simp
theorem mean_each_map {n : ℕ} (c : PMF β) (f : β → γ) (G : (Fin n → γ) → ℝ≥0∞) :
    mean (each n fun _ => c.map f) G = mean (each n fun _ => c) fun v => G fun i => f (v i) := by
  rw [← pi_eq_each, ← pi_eq_each, pi_map, mean_map]
theorem mean_each_succ {n : ℕ} (P : Fin (n + 1) → PMF β) (G : (Fin (n + 1) → β) → ℝ≥0∞) :
    mean (each (n + 1) P) G = mean (P 0) fun a => mean (each n fun i => P i.succ) fun v => G (Fin.cons a v) := by
  simp only [each, mean_bind', mean_pure']
theorem mean_each_grid (c : PMF β) (G : (Fin 20 → β) → ℝ≥0∞) : mean (each 20 fun _ => c) G =
    mean (each 5 fun _ => each 4 fun _ => c) fun d => G fun r => d ⟨r / 4, by omega⟩ ⟨r % 4, by omega⟩ := by
  let E : (Fin 5 → Fin 4 → β) ≃ (Fin (5 * 4) → β) := (Equiv.curry ..).symm.trans (finProdFinEquiv.arrowCongr (.refl β))
  rw [mean, mean, ← E.tsum_eq]
  refine tsum_congr fun d => congrArg₂ (· * ·) ?_ rfl
  simp only [each_apply]
  rw [← Fintype.prod_prod_type', ← (finProdFinEquiv (m := 5) (n := 4)).prod_comp]
  simp [E, uncurry]
end

/-- The groups as three lists. -/
def groups : Fin rowsUnderSk.length ⊕ Fin rowsUnderOk.length ⊕ Fin 6 ≃ Group where
  toFun | .inl i => .sk i | .inr (.inl i) => .ok i | .inr (.inr j) => Fin.cases .small .lock j
  invFun | .sk i => .inl i | .ok i => .inr (.inl i) | .small => .inr (.inr 0) | .lock j => .inr (.inr j.succ)
  left_inv := by
    rintro (i | i | j)
    exacts [rfl, rfl, Fin.cases rfl (fun _ => rfl) j]
  right_inv := by rintro (i | i | _ | j) <;> rfl

theorem mean_groups {β : Type} (P : Group → PMF β) (G : (Group → β) → ℝ≥0∞) : mean (indep P) G =
    mean (each _ fun i => P (.sk i)) fun a => mean (each _ fun i => P (.ok i)) fun b => mean (P .small) fun c =>
      mean (each 5 fun j => P (.lock j)) fun d => G fun | .sk i => a i | .ok i => b i | .small => c | .lock j => d j := by
  rw [indep_eq_pi, mean_pi_equiv groups, pi_sum, mean_bind, pi_eq_each]
  refine congrArg _ (funext fun a => ?_)
  rw [mean_map, pi_sum, mean_bind, pi_eq_each]
  refine congrArg _ (funext fun b => ?_)
  rw [mean_map, pi_eq_each, mean_each_succ]
  refine congrArg _ (funext fun c => congrArg _ (funext fun d => congrArg G (funext fun g => ?_)))
  cases g <;> rfl

theorem element_zero : RingSk.element 0 = 0 := by
  simp only [RingSk.element, partsValue, Pi.zero_apply, zero_smul, sum_const_zero]
theorem error_sk (i : Fin rowsUnderSk.length) :
    (if (Group.sk i).Seed then pure 0 else partsOf (gauss 3.2)) = narrowError rowsUnderSk[i] := by
  have := Groups.seed_sk i
  unfold narrowError
  generalize rowsUnderSk[i].kind = k at this
  cases k
  case seed b => exact if_pos (this.2 ⟨b, rfl⟩)
  all_goals exact if_neg fun h => nomatch this.1 h
theorem not_seed {g : Group} (h : ∀ i, g ≠ .sk i) : ¬ g.Seed := fun s => let ⟨i, _, e, _⟩ := (Groups.seed_iff g).1 s; h i e
unseal rowsUnderOk in
theorem error_ok (i : Fin rowsUnderOk.length) : narrowError rowsUnderOk[i] = partsOf (gauss 3.2) := by
  have : rowsUnderOk[i].kind = .switch := of_decide_eq_true (List.mem_filter.1 (List.getElem_mem i.isLt)).2
  rw [narrowError, this]

/-- The rows of independent errors of width 3.2 have the law of the noise in the ideal key generation. -/
theorem mean_noise (G : Halves → ℝ≥0∞) :
    mean (indep fun g : Group => if g.Seed then pure 0 else partsOf (gauss 3.2)) (fun e => G (Errors.rows e)) =
      mean narrowSk.noise fun e => mean narrowOk.noise fun e' => G (e, e') := by
  rw [mean_groups]
  have ok (i) : ¬ (Group.ok i).Seed := not_seed nofun
  have small : ¬ Group.small.Seed := not_seed nofun
  have lock (j) : ¬ (Group.lock j).Seed := not_seed nofun
  simp only [error_sk, ok, small, lock, if_false, narrowErrors, Seal.wrap_eq, error_ok, mean_map, mean_bind', mean_pure', mean_each_map]
  refine mean_congr _ fun a ha => congrArg _ (funext fun b => ?_)
  rw [partsOf, mean_each_succ]
  refine congrArg _ (funext fun c => congrArg _ (funext fun v => ?_))
  rw [mean_each_grid]
  refine congrArg _ (funext fun d => congrArg G (Prod.ext (funext fun i => ?_) rfl))
  refine ite_eq_right_iff.2 fun s => ?_
  have : a i ∈ (narrowError rowsUnderSk[i]).support := fun z =>
    ha (by rw [each_apply]; exact prod_eq_zero (mem_univ i) z)
  rw [← error_sk, if_pos s] at this
  show 0 = RingSk.reduce _ (RingSk.element (a i))
  rw [(PMF.mem_support_pure_iff ..).1 this, element_zero, map_zero]
end Graupel.Keygen.Whole.Start
