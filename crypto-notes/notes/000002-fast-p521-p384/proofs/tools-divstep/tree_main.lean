import NistP.Inversion.Tree
/-!
Runs the compiled search outside Lean's checker, to choose its settings.  Build (in proofs/, after `lake build NistP.Inversion.Tree`):

    lake env lean -c main.c tools-divstep/tree_main.lean
    leanc -O3 -o tree_main main.c .lake/build/ir/NistP/Inversion/{Divstep,TreeGuess,Tree}.c
    ./tree_main MODE RULE  Y B LO HI D  N Q  E PARTS I  [P BETA K]

for runs of N steps from counter Y with f ≤ 2^B and LO f ≤ D g ≤ HI f that end with |f| ≥ Q and g ≠ 0.
MODE is check (the value of `Tree.check`), tables (normals by counter, every 50 steps), or a number of blocks to follow
after the cut (prints the number of states at the end of each).  RULE is half, one, three, fifty, subtract or mixed (52 half-delta steps, then period three).
After E blocks only part I of PARTS is followed.
-/
open NistP.Inversion NistP.Inversion.Tree

partial def count (R C : Nat) (c : IO.Ref (Array Nat)) (d : Nat) : List Block → Array Item → IO Unit
  | [], _ => pure ()
  | b :: l, a => do
    let o := expandAll R b a
    c.modify (·.modify d (· + o.size))
    let n := o.size / C + 1
    let w := o.size / n + 1
    if !o.isEmpty then for i in [0:n] do count R C c (d + 1) l (o.extract (i * w) ((i + 1) * w))

def main (a : List String) : IO Unit := do
  let bad := IO.userError "see the head of tree_main.lean"
  let mode :: rule :: a := a | throw bad
  let some r := [("half", halfDelta), ("one", oneDelta), ("three", periodThree), ("fifty", periodFifty),
    ("mixed", halfDelta.append 52 periodThree), ("subtract", alwaysSubtract)].lookup rule | throw bad
  let y :: b :: lo :: hi :: d :: a := a.map String.toInt! | throw bad
  let n :: q :: e :: N :: i :: a := a.map Int.toNat | throw bad
  let T : Tune ← match a with | [P, beta, k] => pure {P, beta, k} | [] => pure {} | _ => throw bad
  let S : Start := ⟨y, 2 ^ b.toNat, lo, hi, d.toNat⟩
  let R := S.y.natAbs + n
  if mode == "check" then
    IO.println (check T r S S.misses n q e N i)
  else if mode == "tables" then
    let mut K := Known.first T R S
    for j in [0:n] do
      K := K.next T R (r j)
      if j % 50 == 0 || n < j + 5 then IO.println s!"{j + 1} bits {K.rho.log2} normals {K.slabs.map (·.size / 2)}"
    IO.println s!"boxes {K.box.filter (·.1 != 0)}"
  else
    let (K, l) := build T R r S n
    let bs := blocks T n l
    let top := (bs.take e).foldl (fun a b => expandAll R b a) (ends q K)
    let c ← IO.mkRef (Array.replicate (min mode.toNat! (bs.length - e)) 0)
    count R T.chunk c 0 ((bs.drop e).take mode.toNat!) (top.filter fun s => s.n.g.natAbs % N = i)
    IO.println s!"ends {(ends q K).size}, at the cut {top.size}, then {← c.get}"
