import NistP.Small.Init.Heads
/-! # The heads of one field -/
namespace NistP.Small.Init
set_option maxRecDepth 100000

/-- STATUS: two heads of one field differ only in CPU, PACE and MODE, and init writes as many words of each. -/
theorem heads_alike : made.all fun x => made.all fun y => x.1 != y.1 || x.2.2.2.1 == y.2.2.2.1 && [109, 119, 129].foldl (·.set · 0) x.2.2.1 == [109, 119, 129].foldl (·.set · 0) y.2.2.1 := by
  kernel_decide

end NistP.Small.Init
