import LedgerRules.SharedCellImage
import LedgerRules.SpreadCheck
/-! cellsQ with the S file of the spread quorum. -/
namespace CompiledCircuits.Cfg
open SharedImage
def cellsX (c : Cfg) (m : ByteArray) (d : AdC) : Bool := c.headQ m && (c.checkS (sec m 17) (sec m 18) d.p' d.L' d.gs d.a' && c.r < 2 ^ 32) && c.checkCWide (sec m 6) (sec m 7) d.p d.L d.g d.a d.μ d.e
end CompiledCircuits.Cfg
