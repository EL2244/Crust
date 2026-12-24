import Control.Proof.Base
open MeasureTheory Measure
namespace Control
/-- A false claim. -/
def Claim : Prop := (count : Measure ℕ) = 0
end Control
