import Moulin.Proof.First.Mean.Base
import MoulinUnaided.Proof.Whole.Channels.KeyPlan
open Common
noncomputable section
namespace MoulinUnaided.Whole.Pairwise.OnHosts
open Classical Finset
variable {G : Moulin.Engine.Setup} {T : Kinds} {I₀ Q₀ : Type} {R₀ : Q₀ → Type} {B : Net G T I₀ R₀} [Under B] {g : Ghost B.sight}
  {z z' : B.sight.St} {H : Bytes → Out}
  {x : B.Q} {a : Aim G T}

theorem fitted_mem (hg : Lawful' H g) {y} (hz : g.Good z) (hA : g.Aims z x (some a)) {o} (ho : o ∈ (B.goes B.below H x y z).support) {n}
    (hn : g.drew z o.1.2 = some n) (π) : B.sight.fitted x a.task n π o ∈ (B.goes B.below H x y z).support := by
  rw [hg.fresh x y z a hz hA]
  refine (PMF.mem_support_bind_iff _ _ _).2 ⟨o, ho, ?_⟩
  rw [hn]
  exact (PMF.mem_support_map_iff _ _ _).2 ⟨π, Moulin.Base.mem_support_flat π, rfl⟩
end MoulinUnaided.Whole.Pairwise.OnHosts
