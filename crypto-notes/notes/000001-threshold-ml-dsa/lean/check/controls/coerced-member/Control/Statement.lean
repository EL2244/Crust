import Control.Proof.Help
namespace Control
/-- A false claim. -/
def Claim : Prop := ∀ f : Nat → Nat, Function.Injective f
end Control
