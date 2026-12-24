import NistP.GoSmall.Trace.Link.Planes
import NistP.GoSmall.Trace.Link.Pairs
import NistP.GoSmall.Trace.Link.Trios
import NistP.GoSmall.Asm.SixesMain
/-! # The fields by name; the portable forms have no vector code -/
namespace NistP.GoSmall.Trace.Link

theorem fine_none : Fine {} := ⟨by decide +kernel, fun _ => ⟨rfl, nofun⟩, nofun, by decide, fun _ _ _ => rfl, nofun, nofun, ⟨nofun, nofun⟩, nofun, fun _ _ _ _ => nofun⟩
theorem total_none (p) : Total {} p := ⟨nofun, nofun, nofun, nofun⟩
theorem fine_planes384 : Fine (planes false) := planes_fine _
theorem fine_pairs384 : Fine (pairs false) := pairs_fine _
theorem fine_trios384 : Fine trios384 := trios384_fine
theorem fine_planes521 : Fine (planes true) := planes_fine _
theorem fine_pairs521 : Fine (pairs true) := pairs_fine _
theorem fine_trios521 : Fine trios521 := trios521_fine

end NistP.GoSmall.Trace.Link
