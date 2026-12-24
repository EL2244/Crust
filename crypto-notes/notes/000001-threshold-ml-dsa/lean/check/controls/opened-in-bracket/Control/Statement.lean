import Control.Proof.Base
namespace Control
open MeasureTheory
/-- A false claim. -/ def Claim : Prop := (open Nat
Measure in (count : Measure ℕ) = 0)
end Control
