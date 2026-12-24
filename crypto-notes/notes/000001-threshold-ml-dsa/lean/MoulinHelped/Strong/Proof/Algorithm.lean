import MoulinHelped.Strong.Proof.Forms
import MoulinMajority.Strong.Proof.Shapes
/-! # The ending in the stock signer, and the solvers as algorithms -/
open Common Moulin.Proof
noncomputable section
namespace MoulinHelped.Strong
open MoulinMajority.Strong (Many outnumber idealGame oneKey twin keyLoss)
open Finset
open MoulinMajority.Strong (keyFree twinSolver pace_forging pace_twinning own_le forwards_forging forwards_twinning run_forging run_twinning)
open Common.Hop (tools)
open Common.Hop (ShapedAbove)

theorem fromStock_of : UnforgeableFromStock := fun G A n M h L pre S l₁ l₂ => (unforgeable_of G A n M h).trans (add_le_add
  (add_le_add le_rfl (sum_le_sum fun κ _ => keyLoss_mono (add_nonneg (MoulinMajority.Forms.nma_eq _ ▸ MoulinMajority.KeyOnly.nma_nonneg _) (by unfold fixedPoint; positivity))
    (add_le_add (((LowBits.Main.keyOnly .rom true Stock.key L _).trans_le ((LowBits.Main.forStockKeys L l₁ l₂).1 pre S (2 ^ 38) _).1).trans
      (add_le_add le_rfl LowBits.Main.total)) le_rfl))) le_rfl)
theorem leads_simulator (G : Setup) :
    ShapedAbove (simulator G) Move.isOra MoulinMajority.IdealSigner.Call.isOra (fun _ => ()) (fun _ => True) id 1024 32 1 False :=
  ⟨_, _, reads_simulator, (counted G).1, (counted G).2, fun _ _ => trivial, False.elim⟩
theorem small_kinds (G : Setup) : (∀ β ∈ MoulinMajority.KeyOnly.kinds, Finite β) ∧ ∀ x : Move G, x.isOra → x.Reply ∈ MoulinMajority.KeyOnly.kinds := by
  refine ⟨fun β h => ?_, fun x h => ?_⟩
  · simp only [MoulinMajority.KeyOnly.kinds, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> infer_instance
  · rcases x with _ | _ | _ | _ | (z | _ | _ | _ | _ | _ | _) <;> first | exact MoulinMajority.KeyOnly.ans_kind z | cases h
theorem algorithms_of : SolversAreAlgorithms := fun G κ => by
  have : Nonempty (Bytes × Sig) := ⟨([], ⟨[], 0, fun _ => false⟩)⟩
  have sm := small_kinds G
  have k := MoulinMajority.KeyOnly.kinds_comp (L := oneKey G.caps κ) (L' := (MoulinMajority.Strong.Ideal.keyFreeFor G.caps).comp (MoulinMajority.Strong.Ideal.solverFor G.caps)) MoulinMajority.KeyOnly.none_kind
    (MoulinMajority.KeyOnly.kinds_comp MoulinMajority.KeyOnly.flat_ora MoulinMajority.KeyOnly.none_kind)
  have k' := MoulinMajority.KeyOnly.kinds_comp (L := oneKey G.caps κ) (L' := (keyFree G.caps).comp (twinSolver G.caps)) MoulinMajority.KeyOnly.none_kind
    (MoulinMajority.KeyOnly.kinds_comp MoulinMajority.KeyOnly.flat_ora MoulinMajority.KeyOnly.none_kind)
  refine ⟨((pace_forging G.caps κ).under (leads_simulator G) rfl).growing (fun A => ?_) rfl (own_le _ (by norm_num))
      (MoulinMajority.KeyOnly.kinds_comp MoulinMajority.KeyOnly.none_kind k) (Hop.small_of_kinds _ sm.1 sm.2) (Hop.small_const Out)
      (MoulinMajority.KeyOnly.Forwards.comp (L := simulator G) passes_simulator (forwards_forging G.caps κ)),
    ((pace_twinning G.caps κ).under (leads_simulator G) rfl).growing (fun A => ?_) rfl (own_le _ (by norm_num))
      (MoulinMajority.KeyOnly.kinds_comp MoulinMajority.KeyOnly.none_kind k') (Hop.small_of_kinds _ sm.1 sm.2) (Hop.small_const Out)
      (MoulinMajority.KeyOnly.Forwards.comp (L := simulator G) passes_simulator (forwards_twinning G.caps κ)),
    fun h N l => by unfold MoulinMajority.Strong.Ideal.own; omega⟩
  · rw [tools.composes, inner, run_forging]
  · rw [tools.composes, inner, run_twinning]
end MoulinHelped.Strong
