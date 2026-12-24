import Control.Proof.Base
namespace Control
/-- A false claim. -/
def Claim : Prop := open MeasureTheory /- a /- nested -/ comment -/
  Measure in (count : Measure ℕ) = 0
end Control
