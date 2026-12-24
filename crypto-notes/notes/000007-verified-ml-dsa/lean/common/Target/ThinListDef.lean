/-! The thresholds. The list is computed once, in order. -/
namespace MlDsa.Target

/-- x, f 0 x, f 1 (f 0 x) and so on, n + 1 values. -/
def orbit (f : Nat → Nat → Nat) (x n : Nat) : Array Nat := (List.range n).foldl (fun l j => l.push (f j (l.getD j 0))) #[x]
/-- The weights of the sizes a + j and a - j in fixed point come from the ratios of neighbouring chances, rounded down. Threshold i is
the sum of the weights of the first i sizes from a - h, each scaled so that all 2 h + 1 sum to at most 2^P. -/
def thresholds (L a h P Q : Nat) : Array Nat :=
  let up := orbit (fun j x => x * ((L - (a + j)) * a) / ((a + j + 1) * (L - a))) (2 ^ Q) h
  let down := orbit (fun j x => x * ((a - j) * (L - a)) / ((L - (a - j) + 1) * a)) (2 ^ Q) h
  let w := fun i => if i < h then down.getD (h - i) 0 else up.getD (i - h) 0
  let W := (List.range (2 * h + 1)).foldl (· + w ·) 0
  orbit (fun j x => x + 2 ^ P * w j / W) 0 (2 * h + 1)
end MlDsa.Target
