import Seed.Statement.Phase
import Seed.Proof.PhasePoly
/-! # True values by interpolation -/
noncomputable section
namespace Seed.Phase.Game
open Core
open Classical Finset
variable {F : Type} [Field F] {A : Kinds} {K G Col I V Dg Tl Root : Type} {k f : ℕ}
  {w : Game F A K G Col I V Dg Tl Root k f} {σ : w.State} {m : Member F w.τ} {W : F → V → F}

/-- With more than f holders in the committee, the family is the one that passes through all points. -/
theorem Through.family_eq (h : Through σ m W) {J : Finset F} (hJ : J ⊆ w.base.committee) (hf : f < #J)
    (e : ∀ j ∈ J, (σ.mem j).values.isSome ∧ countedOf w.plan (σ.mem j) = countedOf w.plan m) : family σ m = W :=
  h.1.through_eq (fun j hj => mem_filter.2 ⟨hJ hj, e j hj⟩) hf fun j hj => by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (mem_filter.1 hj).2.1
    rw [hy, ← h.2 j y hy (mem_filter.1 hj).2.2]
    rfl
end Seed.Phase.Game
