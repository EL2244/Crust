set_option autoImplicit true
namespace Control
def qh : Nat := 5
/-- The count is at most qh. -/
structure Small (n : Nat) : Prop where
  le : n ≤ q
def Claim : Prop := ∀ n, Small n → n = 0
end Control
