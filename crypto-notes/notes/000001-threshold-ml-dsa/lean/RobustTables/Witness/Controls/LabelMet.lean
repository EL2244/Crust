import RobustTables.Witness.Controls.LabelView
import RobustTables.Witness.Controls.LabelHeight
import RobustTables.Witness.Controls.Met

/-! # Controls: the premises on labels can be met among four holders -/
noncomputable section
namespace RobustTables.Witness.Controls
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
open MoulinCores (Chal bits)
open MoulinTables.Witness (Steady)

/-- **The premises of the controls on labels can be met** among four holders, with a stock key, the honest signers 0 and 1, and party 3 corrupt or not. Under
the fixed oracles the weight and the pad of the Mask are nonzero, and so is the sum on the first body, for each view of a list that holds party 0. -/
theorem labels_met : ∃ (X : Firm four) (G : Fix X) (key : Key) (msg : Bytes) (c : Chal), X.Fine ∅ {3} (bits 256) ∧ X.Fine {3} {3} (bits 256) ∧ Threes X ∧
    key.2 ∈ Stock.key.support ∧ KeyTest key.2 ∧ Steady G.H key msg c ∧ ∀ (d : X.Dispute) (e : Sym2 four.Party),
      (G.late (.inl (.weights d)) : X.Weights).2.2.1 0 ≠ 0 ∧ (G.table (.pads (.step d.view)) e).2.1 0 ≠ 0 ∧ (0 ∈ d.view.list.signers → bodySum G d e ≠ 0) := by
  obtain ⟨R, hR, -⟩ := MoulinTables.Wire.Witness.rings_exist four 8 256 0 (by norm_num) le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num)
  have ok := threes_ok four_ok ⟨rfl, rfl, rfl⟩ hR fun _ => ⟨fun _ => rfl, fun _ => rfl, .inl Subset.rfl⟩
  obtain ⟨H, key, m, -, -, c, a, b, -, -, -, d, -⟩ := MoulinTables.Witness.steady_met
  obtain ⟨G, rfl⟩ := fix_with (threes R) H
  let ω : (threes R).Weights := (0, 0, 1, 0, fun _ l => if l = 0 then 1 else 0)
  refine ⟨threes R, { G with
      table := fun | .pads (.step _) => (1 : Sym2 four.Party → Terms R) | z => G.table z
      late := fun | .inl (.weights _) => ω | z => G.late z }, key, m, c, ⟨ok, empty_subset _, rfl⟩, ⟨ok, Subset.rfl, rfl⟩, threes_threes R, a, b, d,
    fun d e => ⟨one_ne_zero, ?_, fun h => ?_⟩⟩
  · exact (by decide : (1 : Fp) ≠ 0)
  · change ∑ x ∈ d.view.list.signers, (if x = 0 then 1 else 0 : R.K) * 1 ≠ 0
    simp [h]
/-- **Both scripts open an honest pair among four holders.** Under some fixed oracles and a stock key, each run of the script with no view in the label (signers
0, 1 and 3, with 3 corrupt) and each run of the script with no height in the label (signers 0, 1 and 2, with no party corrupt) opens the pair of 0 and 1. -/
theorem pairs_open : ∃ (X : Firm four) (G : Fix X) (key : Key) (msg : Bytes) (c : Chal), X.Fine ∅ {3} (bits 256) ∧ X.Fine {3} {3} (bits 256) ∧
    key.2 ∈ Stock.key.support ∧ ∀ (dl : four.Party → X.Opens) (L : Label four),
      (∀ y ∈ (fixed G.all (runBy { label := noView } {3} {3} 1 key
        (do unlock 0 1 (afterList (oneList {0, 1, 3} msg) dl) (← apartViews 0 1 {0, 1, 3} msg dl) L) ({}, {}, {}))).support, s(0, 1) ∈ y.2.2.1.opened) ∧
      ∀ y ∈ (fixed G.all (runBy { label := noHeight } ∅ {3} 1 key (do
        let x ← apartHeights [0, 1, 2] 0 1 msg dl; pure (x.1, ← unlock 0 1 ⟨x.1, [c], 0, dl⟩ x.2 L)) ({}, {}, {}))).support, s(0, 1) ∈ y.2.2.1.opened := by
  obtain ⟨X, G, key, msg, c, ok, ok', three, stock, hk, hc, h⟩ := labels_met
  refine ⟨X, G, key, msg, c, ok, ok', stock, fun dl L => ⟨fun y hy => ?_, fun y hy => ?_⟩⟩
  · exact ((view_played ok' three hk one_pos hc (by decide) (by decide) (by decide) L).1 (h _ s(0, 1)).1
      (h ⟨maskedView (oneList {0, 1, 3} msg), [], 0, dl⟩ _).2.1 y hy).2
  · have t := (height_played ok three hk one_pos hc (by decide) rfl (by decide) (by decide) L).1 y hy
    exact (t.2 ((h _ _).2.2 (by rw [t.1]; simp [oneList]))).2

end RobustTables.Witness.Controls
