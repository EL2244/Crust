import Graupel.LockHides.Proof.Law
/-! # The support of a secret -/
noncomputable section
namespace Graupel.Lock
open Classical Finset Function Common
theorem each_coordinate {β : Type} : ∀ {n : ℕ} (p : Fin n → PMF β) (i : Fin n), (each n p).map (· i) = p i
  | n + 1, p, i => by
    show ((p 0).bind fun a => (each n fun j => p j.succ).bind fun w => PMF.pure (Fin.cons (α := fun _ => β) a w)).map _ = _
    simp only [PMF.map_bind, PMF.pure_map]
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cons_zero, PMF.bind_const, PMF.bind_pure]
    · simp only [Fin.cons_succ, PMF.bind_const]
      exact each_coordinate (fun j => p j.succ) j
theorem support : Support := by
  refine ⟨by decide +kernel, fun D h i hi => ?_, fun i hi => (each_coordinate _ i).trans (if_pos hi)⟩
  have e : lockSecret.map (· i) = PMF.pure 0 := (each_coordinate _ i).trans (if_neg (not_lt.2 hi))
  exact (PMF.mem_support_pure_iff ..).1 (e ▸ (PMF.mem_support_map_iff ..).2 ⟨D, h, rfl⟩)
end Graupel.Lock
