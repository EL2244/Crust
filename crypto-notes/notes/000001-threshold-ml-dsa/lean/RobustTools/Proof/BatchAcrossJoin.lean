import RobustTools.Proof.BatchAcrossRun
import RobustTools.Proof.BatchAcrossLuck
/-! The wider engine under the layer, from the shadow and the counts. -/
noncomputable section
namespace RobustTools.Proof.Batch
open Finset Function Classical Common
open SeedEngine (Setting parts residues lagrange)
open SeedEngine.Setting SeedEngine.Proof.Game Extra
open scoped ENNReal
variable {G : Setting} [G.Chosen]

theorem across_of (shades : ∀ (G : Setting) [G.Chosen] (y₀ : G.Entry) (X : G.Profile) (M : G.Program → G.Matching), Sure X M → Shades y₀ X M)
    (counts : ∀ (G : Setting) [G.Chosen] (E : Extra G) (X : G.Profile) (M : G.Program → G.Matching), Fine E X M →
      ∀ (α : Type) (A : Prog E.Call (Call.Ans E) α) (N : Extra.Counts), N.Bound A →
      ∀ r ∈ (runMidP E.entry X M true (layered X M A)).support,
        r.2.2.2.names + r.2.2.2.chains + r.2.2.2.links + r.2.2.2.coins ≤ (N.engine G).calls G ∧ r.2.2.2.drawn ≤ N.salts ∧
        #{rid | (r.2.2.1.F.records rid).isSome} ≤ N.names) : Across := by
  intro G _ E X M fine link hl α A N hN g hg
  have sure : Sure X M := ⟨fine.ok, fine.profile, fine.robust⟩
  have sh := shades G E.entry X M sure
  refine (toMidP sure sh _ hg).trans ((midP_le sure hl _ _ _ _ (counts G E X M fine α A N hN) (noFoulP sure sh _) hg).trans
    (add_le_add le_rfl ?_))
  rw [ofReal_bound (N.engine G) fine.one]
  exact add_le_add (add_le_add le_self_add le_rfl) le_rfl

end RobustTools.Proof.Batch
