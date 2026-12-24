import NistP.Edge.QuietFind
import NistP.Edge.QuietSound
import NistP.GoSmall.Words.IfmaChecked
import NistP.GoSmall.Words.Avx2Checked
import NistP.GoSmall.Words.NeonChecked
/-! # Constant time of the Go around the units of the inversion, as text -/
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace NistP.GoSmall.Words.Time
open NistP.Edge NistP.Edge.Q

/-- `inverseByUnits(x, false)` for the four moduli with this last letter. -/
def units (s : String) : List (String × List Nat) := ["p384", "n384", "p521", "n521"].map fun v => ("units_" ++ v ++ s, [])
/-- The search follows constant objects that hold a function; so it is shown one behind each. -/
def unitsPlan (P : Program) (far : List String) (s : String) : Plan :=
  (find { P with data := P.data.map fun d => (d.1, d.2 ++ [.val 8 (.fn "")]) } far [] (fun _ _ => none) (units s) []).1
def_value I : Plan := unitsPlan Ifma.lit ["divide", "update"] "i"
def_value W : Plan := unitsPlan Avx2.lit ["divide30", "update30"] "a"
def_value N : Plan := unitsPlan Neon.lit ["divideNEON#4=0"] "m"

/-- STATUS: in `inverseByUnits` for secret numbers, branches, addresses, shift counts, comparisons, divisions and calls with their arguments depend on the pointers only,
if the units write only into the objects that they are given (`Tame`); nothing else is called outside. -/
theorem ifma {X} (hX : Tame X ["divide", "update"] []) : ∀ e ∈ units "i", Quiet Ifma.text X e.1 e.2 ["divide", "update"] := Ifma.text_eq ▸ quiet_all (K := I) hX (by kernel_decide)
/-- STATUS: `inverseByUnits` for secret numbers is quiet with AVX2 as well. -/
theorem avx2 {X} (hX : Tame X ["divide30", "update30"] []) : ∀ e ∈ units "a", Quiet Avx2.text X e.1 e.2 ["divide30", "update30"] := Avx2.text_eq ▸ quiet_all (K := W) hX (by kernel_decide)
/-- STATUS: `inverseByUnits` for secret numbers is quiet with NEON as well, where the name stands for the call without the exit. -/
theorem neon {X} (hX : Tame X ["divideNEON#4=0"] []) : ∀ e ∈ units "m", Quiet Neon.text X e.1 e.2 ["divideNEON#4=0"] := Neon.text_eq ▸ quiet_all (K := N) hX (by kernel_decide)

end NistP.GoSmall.Words.Time
