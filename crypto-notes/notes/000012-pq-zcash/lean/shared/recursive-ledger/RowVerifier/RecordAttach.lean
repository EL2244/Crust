import RowVerifier.DerivationRecord
import RowVerifier.DumpDecode
/-! row_end attaches to At. -/
namespace CompiledCircuits.BlakeRowVerifier
open LedgerRules LedgerRules.ChainCircuits LedgerRules.RecursiveRows Leaf CompiledCircuits.FrameRows
theorem at_dec {c : Par} {net chw m b cap q D O l u} (d : Down c net chw m b cap q D) (hand : ∀ y ∈ O, y.1.b = b → Ob.Sat (Hy D) y) (h : At c.G b cap q O l u) :
    ∃ g < c.G, ∃ x, l = decW (dg x 0) ∧ u = decW (dg x 4) ∧ Dec c net chw m D g x := by
  obtain ⟨y, a, rfl, rfl, g, k, z⟩ := h; have s := hand y a rfl
  exact ⟨g, k, _, z.1, z.2, d y.2 s.1 s.2.1 (tableC_holds s.2.2) g k⟩
#print axioms at_dec
end CompiledCircuits.BlakeRowVerifier
