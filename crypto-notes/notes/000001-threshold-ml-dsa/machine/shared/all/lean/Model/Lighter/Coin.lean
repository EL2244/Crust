import Model.Lighter.Rows
import Model.Lighter.Sim
import Model.Smooth.Laws
/-! The parameter p0 of the simulator `Row.sim` for each of the rows row65, row65p, row87 and row44. -/
namespace Lighter
open Skel E2E Sm
/-- a / b^e. -/
def mq (a b e : Nat) : Rat := (a : Rat) / ((b ^ e : Nat) : Rat)
/-- The probability of one outcome at the lower end of the window. -/
def p65 : Rat := mq 3466448313991447248447 10 22
def p65p : Rat := mq 3468460653740885566817 10 22
def p87 : Rat := mq 3808730551933253411865 10 22
def p44 : Rat := mq 3844689318772033647323 10 22
end Lighter
