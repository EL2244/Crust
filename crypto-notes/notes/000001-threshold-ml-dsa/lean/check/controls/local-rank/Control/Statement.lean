attribute [local instance high] instSizeOfDefault
namespace Control
/-- A false claim. -/
def Claim : Prop := ∀ n : Nat, sizeOf n = 0
end Control
