import RecursiveGate.VerifierSizes
import WideChildText.WideVerifierText
/-! The list levels, read off the hashed shape words. -/
namespace RecursiveGate
def lqOf (e : Array Nat) : List RecursiveVerifier.NodeText.WideChildren.Lq := (List.range (min e[7]! 13 - 1)).map fun l => ⟨e[8 + 4 * l]!, e[9 + 4 * l]!, e[10 + 4 * l]!, e[11 + 4 * l]!, e[0]! + 8 - ((List.range (l + 1)).map fun j => e[8 + 4 * j]!).sum⟩
end RecursiveGate
