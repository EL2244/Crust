import Control.Model
namespace Control
/-- A false claim. -/
def Claim : Prop := ∀ n : Nat, n + 1 = n
end Control
