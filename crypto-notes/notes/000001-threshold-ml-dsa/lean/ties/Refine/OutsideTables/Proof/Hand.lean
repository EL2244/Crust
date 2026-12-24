import Refine.OutsideTables.Proof.Hand.Send
/-! # A helper's messages -/
namespace Refine.OutsideTables.Proof

theorem hands_holds [outside_tables.Ext] : Hands := fun _ A _ _ hs hl => ⟨fun S _ => Hand.enrol_spec A.words hs hl S,
  fun _ fresh without _ => Hand.send_spec A hs hl fresh without, Hand.verdict_spec A.words⟩

end Refine.OutsideTables.Proof
