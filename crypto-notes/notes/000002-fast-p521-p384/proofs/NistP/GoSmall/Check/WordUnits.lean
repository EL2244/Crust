import NistP.GoSmall.Check.Vectors
/-! # The units of words384, on residues below p in six words (part of the statements) -/
namespace NistP.GoSmall.Trace

def sixAt (i : Nat) : Src := ⟨(List.range 6).map (i + ·), 1⟩
def wordUnits : List String := ["mulWords", "sqrWords", "addWords", "subWords", "doubleWords", "stepsWords"]

/-- For the cells at which the pointers point, and the numbers. -/
def wordTask (unit : String) (ptrs nums : List Nat) : Option Task :=
  let apart (a n b k : Nat) := a + 6 * n ≤ b ∨ b + 6 * k ≤ a
  let each (d n : Nat) (f : Nat → Elem) : Option Task := some { lanes := (List.range n).map fun i => (sixAt (d + 6 * i), f i) }
  let run (a n : Nat) := (List.range n).map fun i => sixAt (a + 6 * i)
  let chained (c : Chain) (ins outs : List Src) := outs.zipIdx.map fun x => (x.1, Elem.chain c ins x.2)
  match ptrs, nums with
  | [d, a, b], [n, period] =>
    if unit = "mulWords" ∧ 1 ≤ n ∧ 1 ≤ period ∧ period ≤ n ∧ (d = a ∨ apart d n a n) ∧ (period = n ∧ d = b ∨ apart d n b period) then
      each d n fun i => .mul (sixAt (a + 6 * i)) (sixAt (b + 6 * (i % period))) else none
  | [d, a], [n] => if unit = "sqrWords" ∧ 1 ≤ n ∧ (d = a ∨ apart d n a n) then each d n fun i => .mul (sixAt (a + 6 * i)) (sixAt (a + 6 * i)) else none
  | [s], [n] => if unit = "doubleWords" ∧ 1 ≤ n ∧ n < 2 ^ 16 then some { lanes := chained (.doubles n) (run (s + 24) 4) (run (s + 24) 4), junk := List.range' s 24 } else none
  | [d, a, b], [n] =>
    if unit = "stepsWords" then      -- on the state at d, with x at a and y at b
      if 1 ≤ n ∧ apart d 13 a n ∧ apart d 13 b n then some { lanes := chained (.plain n) (run d 4 ++ run a n ++ run b n) (run d 4), junk := List.range' (d + 24) 54 } else none
    else if (unit = "addWords" ∨ unit = "subWords") ∧ 1 ≤ n ∧ (d = a ∨ apart d n a n) ∧ (d = b ∨ apart d n b n) then
      each d n fun i => (if unit = "addWords" then Elem.add else .sub) (sixAt (a + 6 * i)) (sixAt (b + 6 * i))
    else none
  | _, _ => none

/-- The lowest cell to which a pointer points, the pointers counted from it, and the numbers. -/
def wordCall (l : List Arg) : Option (Nat × List Nat × List Nat) :=
  let ptrs := (l.takeWhile (· matches .cell _)).map fun | .cell a => a | _ => 0
  let low := ptrs.foldl min (ptrs.headD 0)
  if ptrs = [] then none else (numbers (l.dropWhile (· matches .cell _))).map (low, ptrs.map (· - low), ·)

end NistP.GoSmall.Trace
