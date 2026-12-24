import Aggregate.Circuit.Statement.Fidelity.Lists

/-!
# The test that a list holds the recording and nothing else

The test `check` asks that each recorded row stands in the list, which is all that soundness takes. A list with a further
row, or a placement that puts two variables at one address, passes it too and may have no witness. This test refuses
both. It imports no library, so that a driver can be compiled.
-/

namespace Aggregate.Iop.Fidelity.Tie
variable {C : Type} [Add C] [Mul C] [DecidableEq C] (val : Limbs → C) (L : Terms) (ly : Lay) (P : Cert) (s : Sh C)

/-- Marks the numbers of a list below `n`, and tells whether each was below `n` and new. -/
def marks (n : Nat) (l : List Nat) : Array Bool × Bool :=
  l.foldl (init := (Array.replicate n false, true)) fun (a, ok) x =>
    let ok := ok && !a.getD x true
    (a.setIfInBounds x true, ok)
/-- The places of the table that the recording fills. -/
def filled : List Nat :=
  s.plain.flatMap (fun r => [0, 1, 2].map (4 * P.row.getD r.1 0 + ·)) ++
    s.grp.flatMap (fun g => (List.range 16).flatMap fun r => [0, 1, 2].map (4 * (r + 16 + 32 * P.group.getD g.1 0) + ·)) ++
    s.lin.map fun r => 4 * P.lin.getD r.1 0 + 3
/-- The variables: free words, the lanes of calls, the three words of each AND slot and the words of the statement. -/
def declared : List Nat :=
  List.range s.words ++ (List.range (64 * s.units)).map (2 ^ 60 + ·) ++
    (List.range s.nand).flatMap (fun n => (List.range 3).map (andCol n)) ++ (List.range (2 ^ ly.sl)).map stmt
/-- Whether a form names such variables alone. -/
def within (l : Lc C) : Bool := l.all fun t =>
  let k := t.1 / 2 ^ 60
  (k ≠ 2 || t.1 % 4 < 3) && t.1 % 2 ^ 60 < if k = 0 then s.words else if k = 1 then 64 * s.units else
    if k = 2 then 4 * s.nand else if k = 3 then 2 ^ ly.sl else 0
/-- The test: rows take distinct places, all other places of table 0 are zero, rows name declared variables alone, and
these have distinct addresses. -/
def exact : Bool :=
  let T := table val L (ly.mi + 5)
  let m := marks T.size (filled P s)
  m.2 && (List.range T.size).all (fun i => m.1.getD i false || same (val (0, 0, 0, 0)) (T.getD i []) []) &&
    s.plain.all (fun r => within ly s r.2.1 && within ly s r.2.2.1 && within ly s r.2.2.2) &&
    s.grp.all (fun g => g.2.1.all (fun r => within ly s r.1 && within ly s r.2) && within ly s g.2.2) &&
    s.lin.all (fun r => within ly s r.2) && (marks (2 ^ ly.mu) ((declared ly s).map (addrOf ly P))).2

end Aggregate.Iop.Fidelity.Tie
