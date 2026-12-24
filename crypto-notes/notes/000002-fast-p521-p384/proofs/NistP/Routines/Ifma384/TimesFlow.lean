import NistP.Routines.Ifma384.TimesProg
import NistP.Cores.P384Ifma256.Scaled.Defs
/-! # [k]P as a flow from the digits and the point -/
namespace NistP.Routines.Ifma384
open P384Ifma256

/-- 1 if entry `q = 4 c + j` (column c, part j) is negated, for the signs x: a negative digit, a column that is even or 23, and an even scalar each change the sign. -/
def timesSign (x even q : Nat) : Nat := ((if mulBits x q < 8 then 1 else 0) + (if q / 4 % 2 = 0 ∨ q / 4 = 23 then 1 else 0) + even) % 2

/-- 96 entry numbers, 96 signs, and a flag: 0 if the odd one of k and n − k is `K0` (the last addition is a doubling), else 1.  The code has masks for signs and flag; these are their bit 0. -/
def timesDigits (k : Nat) : List Nat :=
  (List.range 96).map (mulNumber (signs k)) ++ (List.range 96).map (timesSign (signs k) (1 - k % 2)) ++ [if (makeOdd params384.n k).1 = K0 then 0 else 1]

/-- The entry, 290 doublings and the table. -/
def oddChain : Chain := ⟨3, ((Scaled.enter, [.var 0, .var 1, .var 2]) :: (List.range 290).map Scaled.dblApp) ++
  [(odd, Scaled.triples.map fun t => .var (3 + 4 * (96 * t.2.2 + t.1) + t.2.1))], (List.range odd.outs.length).map fun i => .var (1167 + i)⟩

/-- (4 X, 4 N, 2 Z Zc) of the addition for f = 1 and of the doubling for f = 0, from f, (X, N, Z) of each, and the scale Zc of the columns. -/
def lineEnd : Slp :=
  let choose := fun i => Expr.add (.var (4 + i)) (.mul (.var 0) (.sub (.var (1 + i)) (.var (4 + i))))
  ⟨8, [.smul 4 (choose 0), .smul 4 (choose 1), choose 2, .smul 2 (.mul (.var 10) (.var 7))], [8, 9, 11]⟩

/-- The table, three picks for each entry (x, y, ±y), half of the scale, the chain and the end. -/
def timesFlowOf (table line : Chain) : Flow :=
  let T := table.outsAt (193 + ·) 196
  let a := 196 + table.width
  let picks := (List.range 96).flatMap fun q =>
    [Item.pick 0 3 (.var q) ((T.drop (16 * (q % 4))).take 8), .pick 0 3 (.var q) ((T.drop (16 * (q % 4) + 8)).take 8),
      .pick 0 1 (.var (96 + q)) [.var (a + 3 * q + 1), .neg (.var (a + 3 * q + 1))]]
  let half := Item.app ⟨4, [], [0, 1, 2, 3]⟩ (T.drop 64)
  let ρ := fun i => if i < 192 then a + 3 * (i / 2) + 2 * (i % 2) else a + 288 + (i - 192)
  let n := a + 292 + line.width
  let H := fun i => (line.outsAt ρ (a + 292)).getD i (.const 0)
  ⟨196, table.itemsAt (193 + ·) 196 ++ picks ++ [half] ++ line.itemsAt ρ (a + 292) ++
      [.app lineEnd (.var 192 :: (List.range 7).map H)],
    [.var n, .var (n + 1), .var (n + 2)]⟩

/-- The inputs are the digits, then X, Y and Z. -/
def timesFlow : Flow := timesFlowOf oddChain lineChain

end NistP.Routines.Ifma384
