import Control.Proof.Base
open MeasureTheory Classical
namespace Control
/-- A false claim. -/
noncomputable def Claim : Prop := s!"{if (open Measure in (count : Measure ℕ) = 0) then 1 else 0}" = s!"{1}"
end Control
