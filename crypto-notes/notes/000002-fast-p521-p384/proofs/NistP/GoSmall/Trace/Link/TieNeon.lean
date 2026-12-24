import NistP.GoSmall.Trace.Link.Tie
import NistP.GoSmall.Words.NeonMain
import NistP.GoSmall.Asm.LagOk
/-! # The inversion with NEON has the relation of the plan (part of the statements) -/
namespace NistP.GoSmall.Trace.Link.Tie
open Isa NistP.GoSmall.Words NistP.GoSmall.Asm

/-- STATUS: `divideNEON` meets its contracts, and with it `inverseByUnits` gives the inverse on arm64.  With `public` false, an observer of the unit sees addresses only. -/
theorem inverse_neon {env} (hl : Isa.Core.Loaded env armv8) (c F) : ∃ e divide, armv8.labels.lookup "Lgo_divideneon" = some e ∧
    (∀ N ∈ [31, 41], ∀ shown, Lag.Serves env armv8 e N shown (divide N shown)) ∧
    Neon.moduli.map (·.2) = inverted ∧ ∀ v ∈ Neon.moduli, ∀ f ∈ [("units_", false), ("unitsPublic_", true)], Served Neon.text (Neon.calls divide f.2) (Modulus.unitsCall (f.1 ++ v.1)) (Rel.flat c F (.inverse v.2.1 v.2.2 true f.2)) := by
  obtain ⟨e, he, d⟩ := divideNEON_ok hl
  choose! divide d d' using d
  exact ⟨e, divide, he, d, rfl, Neon.served d'⟩

end NistP.GoSmall.Trace.Link.Tie
