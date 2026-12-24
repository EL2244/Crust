import Common.Hops.Proof.ToolsHold
import MoulinMajority.Strong.Proof.Forms
import MoulinMajority.Strong.Proof.Shapes
/-! # The ending in the stock signer, and the solvers as algorithms -/
open Common Moulin.Proof
noncomputable section
namespace MoulinMajority.Strong
open Finset
open Common.Hop (tools)
open Common.Hop (ShapedAbove)

theorem fromStock_of : UnforgeableFromStock := fun G A n M h L pre S l₁ l₂ => (unforgeable_of G A n M h).trans (add_le_add
  (add_le_add le_rfl (sum_le_sum fun κ _ => keyLoss_mono (add_nonneg (Forms.nma_eq _ ▸ KeyOnly.nma_nonneg _) (by unfold fixedPoint; positivity))
    (add_le_add (((LowBits.Main.keyOnly .rom true Stock.key L _).trans_le ((LowBits.Main.forStockKeys L l₁ l₂).1 pre S (2 ^ 38) _).1).trans
      (add_le_add le_rfl LowBits.Main.total)) le_rfl))) le_rfl)
theorem leads_simulator (G : Setup) :
    ShapedAbove (simulator G) Move.isOra IdealSigner.Call.isOra (fun _ => ()) (fun _ => True) id 1024 32 1 False :=
  let ⟨ans, Inv, r, a, b, c, _⟩ := leads_sim profiles G 1 False
  ⟨ans, Inv, ⟨r.host, r.weigh⟩, ⟨a.first, a.host, fun _ _ _ => trivial⟩, ⟨b.first, b.host, fun _ _ _ => trivial⟩, c, False.elim⟩
theorem algorithms_of : SolversAreAlgorithms := fun G κ => by
  have : Nonempty (Bytes × Sig) := ⟨([], ⟨[], 0, fun _ => false⟩)⟩
  have sm := (KeyOnly.shapes G κ).1
  have k := KeyOnly.kinds_comp (L := oneKey G.caps κ) (L' := (Ideal.keyFreeFor G.caps).comp (Ideal.solverFor G.caps)) KeyOnly.none_kind
    (KeyOnly.kinds_comp KeyOnly.flat_ora KeyOnly.none_kind)
  have k' := KeyOnly.kinds_comp (L := oneKey G.caps κ) (L' := (keyFree G.caps).comp (twinSolver G.caps)) KeyOnly.none_kind
    (KeyOnly.kinds_comp KeyOnly.flat_ora KeyOnly.none_kind)
  refine ⟨((pace_forging G.caps κ).under (leads_simulator G) rfl).growing (fun A => ?_) rfl (own_le _ (by norm_num))
      (KeyOnly.kinds_comp KeyOnly.none_kind k) (Hop.small_of_kinds _ sm.1 sm.2) (Hop.small_const Out)
      (KeyOnly.Forwards.comp (L := simulator G) (KeyOnly.passes_sim κ) (forwards_forging G.caps κ)),
    ((pace_twinning G.caps κ).under (leads_simulator G) rfl).growing (fun A => ?_) rfl (own_le _ (by norm_num))
      (KeyOnly.kinds_comp KeyOnly.none_kind k') (Hop.small_of_kinds _ sm.1 sm.2) (Hop.small_const Out)
      (KeyOnly.Forwards.comp (L := simulator G) (KeyOnly.passes_sim κ) (forwards_twinning G.caps κ)),
    fun h N l => by unfold Ideal.own; omega⟩
  · rw [tools.composes, inner, run_forging]
  · rw [tools.composes, inner, run_twinning]
end MoulinMajority.Strong
