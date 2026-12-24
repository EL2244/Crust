import Block.Joined.Layout.Placing
/-! # The table of squared ciphertexts follows the rule

Step 5 of Layout in section 5.3 of specs/moulin-unaided-engine.md scans the ciphertexts in rising order. One is squared if
it holds a source of a gadget that needs its square, or if it has at least 5,461 empty slots while more are needed.
New ciphertexts cover the rest. -/
noncomputable section
namespace Block.Joined.Layout
open Classical Finset
variable (k : Kind)

/-- The number of values for free slots. -/
def Kind.needs : ℕ := match k with | .keygen => 30984 + 649 | .reshare => 0 | .block => 3613153 + 2 * 670400 + 1929 * 238
/-- The empty slots of ciphertext `j`, once the values with no square and no row have theirs. -/
def Kind.left (j : ℕ) : ℕ := #{c ∈ range 16384 | k.Empty (16384 * j + c) ∧ k.plains ≤ Nat.count k.Empty (16384 * j + c)}
/-- Ciphertext `j` holds the source of a sign or a trit that must be squared. -/
def Kind.Signed (j : ℕ) : Prop := (k = .block ∧ ∃ v, k.address (.sign (.sg v)) / 16384 = j) ∨
  k = .keygen ∧ ∃ i, k.address (.source i) / 16384 = j
/-- The squared ciphertexts below `n`, and their empty slots. -/
def Kind.scan : ℕ → List ℕ × ℕ
  | 0 => ([], 0)
  | n + 1 => let x := scan n
    if k.Signed n ∨ 5461 ≤ k.left n ∧ x.2 < k.needs then (x.1 ++ [n], x.2 + k.left n) else x
/-- **The table is what the scan gives.** -/
def Ruled : Prop := ∀ k : Kind, let x := k.scan k.plainAt; k.squares = (x.1, (k.needs - x.2 + 16383) / 16384)
end Block.Joined.Layout
