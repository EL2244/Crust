import Control.Proof.Base
namespace Control
/-- A false claim. -/
def Claim : Prop := ¬ MeasurableSet ({true} : Set Bool)
end Control
