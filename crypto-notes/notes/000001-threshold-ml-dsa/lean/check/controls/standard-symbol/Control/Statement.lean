namespace Fips197
end Fips197
namespace Control
open Fips197
/-- A true claim. -/
def Claim : Prop := ∀ [SMul Nat Nat] (a : Nat), a • a = a • a
end Control
