import Refine.GlazeLevers.Statement.Chain
import Refine.GlazeLasting.Proof.Coin.Tape
/-! # The premises on layout and chain can be met -/
noncomputable section
namespace Refine.GlazeLevers.Lay
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_levers

/-- Two blocks of two attempts and one group, on a chain of 13 with the tree, 128 points and the masks 11, 12 and 1 of its three rounds. -/
def small : Layout := ⟨2, 2, 1, 13, 7, true, .A, [11, 12, 1]⟩
theorem small_fits : small.Fits := by
  have p : small.pairs ≤ 12 := by
    have := List.length_filter_le (fun i => @decide (small.Ends i) (Classical.propDecidable _)) (List.range' 1 (small.chain - 1))
    simp only [Layout.pairs, Layout.units, List.length_cons, List.length_map]
    simp only [small, List.length_range'] at this ⊢; omega
  have f : small.fours = 1 := by rw [Layout.fours, show small.coins = 4 from rfl]; omega
  have s : small.samples = 4 := by rw [Layout.samples, f, show small.values = 413 from rfl]; rfl
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, .inr rfl, by rw [s]; decide, by decide⟩

theorem small_real : Coin.asked 13 7 true = [11, 12, 1] := by
  have e (r) : (GlazeLasting.Coin.products 13 7 true 0 r).length = (GlazeLasting.Coin.productCells 13 7 true r).length := by
    rw [← GlazeLasting.Coin.products_cells 13 7 true 0 r, List.length_map]
  simp only [Coin.asked, Coin.rounds, GlazeLasting.Coin.rounds, ← List.map_tail, List.map_map, Function.comp_def, e]
  decide +kernel
/-- The text has a layout that fits, and under the laws the code holds it, with a chain (both kinds are one on two blocks). -/
theorem met [Ext] : Layout.of 2 2 1 13 128 true .A = some small ∧ (Layout.Laws → Chain.Laws →
    ∃ l, layout.Layout.new 2#usize 2#usize 1#usize 13#usize 128#usize true .A = ok (some l) ∧ LayoutIs l small ∧
      ∀ ahead, ∃ x, chain.Chain.new l ahead = ok x ∧ ChainIs x (.start small ahead)) := by
  have e : Layout.of 2 2 1 13 128 true .A = some small := by
    rw [Layout.of, show Nat.log2 128 = 7 by decide, small_real]; exact if_pos ⟨.inl rfl, small_fits⟩
  refine ⟨e, fun K C => ?_⟩
  obtain ⟨r, er, h⟩ := spec_imp_exists (K.new 2#usize 2#usize 1#usize 13#usize 128#usize true .A)
  rw [show Layout.of (2#usize).val (2#usize).val (1#usize).val (13#usize).val (128#usize).val true .A = some small from e] at h
  cases h with | some h => exact ⟨_, er, h, fun ahead => spec_imp_exists (C.new h ahead)⟩
end Refine.GlazeLevers.Lay
