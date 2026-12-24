/-! The thresholds. The list is computed once, in order. -/
namespace Threshold.Target

/-- Weights of the sizes a + j and a - j in fixed point, from the ratios of neighbouring chances, rounded down. -/
def rise (L a Q : Nat) : Nat → Nat
  | 0 => 2 ^ Q
  | j + 1 => rise L a Q j * ((L - (a + j)) * a) / ((a + j + 1) * (L - a))
def fall (L a Q : Nat) : Nat → Nat
  | 0 => 2 ^ Q
  | j + 1 => fall L a Q j * ((a - j) * (L - a)) / ((L - (a - j) + 1) * a)
/-- The weight of the size a - h + i. -/
def share (L a h Q i : Nat) : Nat := if i < h then fall L a Q (h - i) else rise L a Q (i - h)
/-- Threshold i: the first i weights, each scaled so that all 2 h + 1 sum to at most 2^P. -/
def listed (L a h P Q i : Nat) : Nat :=
  let W := ((List.range (2 * h + 1)).map (share L a h Q)).sum
  ((List.range (min i (2 * h + 1))).map fun j => 2 ^ P * share L a h Q j / W).sum
end Threshold.Target
