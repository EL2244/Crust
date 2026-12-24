import Common.Tools.Prog
import Shared.Gauss.Lemmas.WhiteoutGDefs
import Shared.Gauss.Hints.HintRing
noncomputable section
namespace Shared.Gauss.Core
open Classical Function Common
open scoped ENNReal
variable {α β γ : Type} {n : ℕ}

theorem each_succ (P : Fin (n + 1) → PMF α) :
    each (n + 1) P = (P 0).bind fun b => (each n fun i => P i.succ).map (Fin.cons (α := fun _ => α) b) := rfl
theorem each_bind : ∀ {n : ℕ} (P : Fin n → PMF α) (K : Fin n → α → PMF β),
    (each n fun i => (P i).bind (K i)) = (each n P).bind fun x => each n fun i => K i (x i)
  | 0, P, K => (PMF.pure_bind Fin.elim0 fun x : Fin 0 → α => each 0 fun i => K i (x i)).symm
  | n + 1, P, K => by
    simp only [each_succ, each_bind, PMF.bind_bind, PMF.bind_map, PMF.map_bind, Function.comp_def, Fin.cons_zero, Fin.cons_succ]
    exact congrArg _ (funext fun a => PMF.bind_comm _ _ _)
theorem each_pmf_pure : ∀ {n : ℕ} (v : Fin n → α), (each n fun i => (PMF.pure (v i))) = PMF.pure v
  | 0, _ => congrArg PMF.pure (Subsingleton.elim _ _)
  | n + 1, v => by rw [each_succ, PMF.pure_bind, each_pmf_pure, PMF.pure_map, ← Fin.tail_def, Fin.cons_self_tail]
theorem each_pmf_map (P : Fin n → PMF α) (f : Fin n → α → β) :
    (each n fun i => (P i).map (f i)) = (each n P).map fun x i => f i (x i) :=
  (each_bind P fun i a => PMF.pure (f i a)).trans (congrArg _ (funext fun _ => each_pmf_pure _))
theorem unif_each (n : ℕ) (β : Type) [Fintype β] [Nonempty β] : unif (Fin n → β) = each n fun _ => unif β := by
  ext v
  simp only [each_apply, PMF.uniformOfFintype_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fun, Nat.cast_pow,
    ENNReal.inv_pow]
theorem mem_support_each {P : Fin n → PMF α} {v : Fin n → α} (h : v ∈ (each n P).support) (i : Fin n) : v i ∈ (P i).support :=
  fun z => h (by rw [each_apply]; exact Finset.prod_eq_zero (Finset.mem_univ i) z)
end Shared.Gauss.Core
