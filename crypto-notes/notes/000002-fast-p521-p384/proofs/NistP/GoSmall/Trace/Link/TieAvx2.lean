import NistP.GoSmall.Trace.Link.Tie
import NistP.GoSmall.Words.Avx2Main
import NistP.GoSmall.Asm.Divide30Ok
/-! # The inversion for AVX2 has the relation of the plan (part of the statements) -/
namespace NistP.GoSmall.Trace.Link.Tie
open Isa NistP.GoSmall.Words NistP.GoSmall.Asm NistP.GoSmall.Asm.Divide30
open Divide (Serves)

/-- STATUS: `divide30` and `update30` meet their contracts, and with them `inverseByUnits` gives the inverse, for the moduli of the config avx2.  With
`public` = 0, an observer of the units sees addresses only. -/
theorem inverse_avx2 {env} (hl : Isa.Core.Loaded env avx2) (c F) : ∃ e e' divide update, avx2.labels.lookup "Lgo_divide30" = some e ∧ avx2.labels.lookup "Lgo_update30" = some e' ∧
    (∀ N ∈ [43, 58], ∀ shown, Serves env avx2 (divide30Call avx2.data.length e · N shown) 168 (divide N shown)) ∧
    (∀ l ∈ [0, 2 ^ 29], Serves env avx2 (update30Call avx2.data.length e' · l) 168 (update l)) ∧
    Avx2.moduli.map (·.2) = inverted ∧ ∀ v ∈ Avx2.moduli, ∀ f ∈ [("units_", false), ("unitsPublic_", true)], Served Avx2.text (Avx2.calls divide update f.2) (Modulus.unitsCall (f.1 ++ v.1)) (Rel.flat c F (.inverse v.2.1 v.2.2 true f.2)) := by
  obtain ⟨e, he, d⟩ := divide30_ok hl
  obtain ⟨e', he', u⟩ := update30_ok hl
  choose! divide d d' using d
  choose! update u u' using u
  exact ⟨e, e', divide, update, he, he', d, u, rfl, Avx2.served d' u'⟩

end NistP.GoSmall.Trace.Link.Tie
