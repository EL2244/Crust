namespace NistP.Small.Watch

/-- Without the words CPU, PACE and MODE, which the drivers for all values of cpu set -/
def bar (head : List Nat) : List Nat := [109, 119, 129].foldl (·.set · 0) head

end NistP.Small.Watch
