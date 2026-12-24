import Control.Proof.Base
def Control.one : Nat := 1open MeasureTheory
def Control.letter : Char := 'a'open Measure
namespace Control
/-- A false claim. -/
def Claim : Prop := (count : Measure ℕ) = 0
end Control
