import Seed.Witness.LockBatch
import Seed.Witness.Text
/-! # A batch can be laid out at the sizes of the specification -/
namespace Seed.Witness

/-- At 25 parties with f = 8 and one keyed row there is a layout, and the premises of BatchEndToEnd on the setup hold. -/
theorem laid : ∃ _ : (text (U := Unit) id fun _ => True).Layout (Fin 8224 ⊕ Fin 44),
    (text (U := Unit) id fun _ => True).Ok 25 (1 / 3329 ^ 21) ∧ ∀ v, 205 ≤ (text (U := Unit) id fun _ => True).t v :=
  (Setup.Bt.layout_exists (p := text (U := Unit) id fun _ => True) (fun _ => zero_notMem_pts)
    fun _ => (card_pts le_rfl).symm ▸ (by norm_num : 8 < 25)).elim fun L => ⟨L, text_ok _ _, fun _ => by simp [text]⟩

end Seed.Witness
