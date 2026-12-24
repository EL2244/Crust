import Refine.LargeEngine.Proof.Power.Laws
import Refine.LargeEngine.Proof.Laws
/-! # The check rings modulo 2^32 and 2^64 -/
namespace Refine.LargeEngine

open Refine.SeedEngine (Words64)
open Power

theorem checkSmall_laws (h : Words64) : CheckLaws checkSmall .Small (readPower .Small .U32) :=
  small_eq ▸ power_laws (kindSmall h (Proof.lawful_holds h).2.1)
theorem checkWide_laws (h : Words64) : CheckLaws checkWide .Wide (readPower .Wide .U64) :=
  wide_eq ▸ power_laws (kindWide h (Proof.lawful_holds h).2.2.1)

end Refine.LargeEngine
