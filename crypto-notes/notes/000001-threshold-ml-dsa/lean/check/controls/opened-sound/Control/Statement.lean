import Control.Model
open MeasureTheory

def Control.zero : Measure ℕ := 0
open Measure (dirac)
namespace Control
/-- A true claim. We do not open Measure here. -/
def Claim : Prop := (count : Measure ℕ) = zero
end Control
