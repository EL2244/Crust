import NistP.Kernel.Written
/-! A control: a numeral with an instance of its own is not read as the numeral. -/
namespace NistP.Kernel
open Isa.Kernel
open Lean Elab Meta

def odd : Nat := @OfNat.ofNat Nat 5 ⟨6⟩
def five : Nat := 5
run_cmd Command.liftTermElabM do
  if ← M.run (unsafe again ``odd (mkConst ``five)) then throwError "6 is taken for 5"
  unless ← M.run (unsafe again ``five (mkNatLit 5)) do throwError "5 is not 5"

end NistP.Kernel
