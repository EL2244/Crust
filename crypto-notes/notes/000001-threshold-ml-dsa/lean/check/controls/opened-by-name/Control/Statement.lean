import Control.Proof.Base
open MeasureTheory
open Measure (count)
namespace Control
/-- A false claim. -/
def Claim : Prop := (count : Measure ℕ) = 0
end Control
