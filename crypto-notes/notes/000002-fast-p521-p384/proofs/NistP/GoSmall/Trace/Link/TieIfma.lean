import NistP.GoSmall.Trace.Link.Tie
import NistP.GoSmall.Words.IfmaMain
import NistP.GoSmall.Asm.DivideOk
/-! # The inversion with IFMA has the relation of the plan (part of the statements) -/
namespace NistP.GoSmall.Trace.Link.Tie
open Isa NistP.GoSmall.Words NistP.GoSmall.Asm NistP.GoSmall.Asm.Divide

/-- STATUS: `divide` and `update` meet their contracts, and with them `inverseByUnits` gives the inverse, for the moduli of the config ifma.  With
`public` = 0, an observer of the units sees addresses only. -/
theorem inverse_ifma {env} (hl : Isa.Core.Loaded env ifma) (c F) : ∃ e e' divide update, ifma.labels.lookup "Lgo_divide" = some e ∧ ifma.labels.lookup "Lgo_update" = some e' ∧
    (∀ N ∈ [22, 29], ∀ shown, Serves env ifma (divideCall ifma.data.length e · N shown) 105 (divide N shown)) ∧
    (∀ l ∈ [0, 2 ^ 47], Serves env ifma (updateCall ifma.data.length e' · l) 105 (update l)) ∧
    Ifma.moduli.map (·.2) = inverted ∧ ∀ v ∈ Ifma.moduli, ∀ f ∈ [("units_", false), ("unitsPublic_", true)], Served Ifma.text (Ifma.calls divide update f.2) (Modulus.unitsCall (f.1 ++ v.1)) (Rel.flat c F (.inverse v.2.1 v.2.2 true f.2)) := by
  obtain ⟨e, he, d⟩ := divide_ok hl
  obtain ⟨e', he', u⟩ := update_ok hl
  choose! divide d d' using d
  choose! update u u' using u
  exact ⟨e, e', divide, update, he, he', d, u, rfl, Ifma.served d' u'⟩

end NistP.GoSmall.Trace.Link.Tie
