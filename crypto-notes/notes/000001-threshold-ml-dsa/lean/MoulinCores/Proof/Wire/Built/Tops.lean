import MoulinCores.Main
import MoulinCores.Proof.Wire.Built.Whole

/-! # The claims on built messages -/
namespace MoulinCores.Wire.BuiltTops

theorem secondKind : Wire.Built.Translates := Wire.Built.translates
theorem secondBounds : Wire.Built.Unforgeable := fun p R C C' N A h h' m ε ok hR s c q hA => by
  obtain ⟨e, k⟩ := secondKind p R C C' N A
  rw [e]
  exact ⟨fun α a b => Main.onMessages p R C C' N _ h h' m ε α ok hR s c q a b (k _ _ _ hA),
    fun a t => Main.numbersOnMessages p R C C' N _ h h' m ε a ok hR s c q t (k _ _ _ hA)⟩
theorem firstKind : First.Built.Translates := First.Built.translates
theorem calls : First.Built.TranslatorCalls := First.Built.translatorCalls
theorem bounds : First.Built.Unforgeable := First.Built.unforgeable Main.unforgeable Main.inNumbers

end MoulinCores.Wire.BuiltTops
