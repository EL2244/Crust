import Proof.Left.Targets
import Gen.Text.avx2
import Gen.Text.neon
/-!
# Wipes that are left out or made 64 bytes shorter

The checker runs on ML-KEM-768 and ML-DSA-44. It accepts a fault only where the bytes hold no secret by then.
-/
namespace PQ.Left.Faults
open NistP.Edge PQ.Top

/-- The code with wipe number `k` changed, and the number of wipes. -/
partial def change (wipe : String) (short : Bool) (k : Nat) (c : Code) : StateM Nat Code := do
  let go := change wipe short k
  match c with
  | .call (.fn f) (.arg p (.arg n .nil)) =>
    if f != wipe then return c
    if (← getModify (· + 1)) != k then return c
    return if short then .call (.fn f) (.arg p (.arg (.bin .sub u64 n (.num 64)) .nil)) else .unset
  | .seq a b => return .seq (← go a) (← go b)
  | .ite x a b => return .ite x (← go a) (← go b)
  | .loop a b => return .loop (← go a) (← go b)
  | .scope x n al b => return .scope x n al (← go b)
  | c => return c

def passes (P : Program) (T : Table) (j : String × List (V × Obj)) : Bool :=
  let keep := (P.funcs.filter (·.1.startsWith "start")).flatMap fun e => (counters e.2.body).tail
  runs P T (P.funcs.map (key ·.1)) (T.names.map key) keep (readers.map key) (P.funcs.map (key ·.1)) [] j.1 j.2

/-- The number of faults, and those that pass: function, number of the wipe, and whether it was shortened. -/
def faults (K : Kem.Build) (D : Dsa.Build) (text : Program) : Nat × List (String × Nat × Bool) := Id.run do
  let P := linked text
  let jobs := (Kem.sets.flatMap fun s => (List.range 8).map fun n =>
      (kemTable K, "fastpq_mlkem" ++ s.1 ++ "_" ++ Kem.called[n]! ++ "_" ++ K.name, kemJob K s.2 n)) ++
    Dsa.offered.map fun i => (dsaTable D, Dsa.nameOf D.name i, dsaJob D i.1.2 i.2)
  let step (l : List String) := (l ++ allFns (P.funcs.filter (l.contains ·.1))).eraseDups
  let jobs := (jobs.filter fun j => (j.2.1.splitOn "768").length == 2 || (j.2.1.splitOn "44").length == 2).map fun j => (Nat.repeat step 12 [j.2.1], j)
  let mut count := 0
  let mut left := []
  for (g, F) in P.funcs do
    let callers := jobs.filter (·.1.contains g)
    for k in List.range (change K.wipe false 0 F.body |>.run 0).2 do
      for short in [false, true] do
        let Q := { P with funcs := P.funcs.map fun e => if e.1 == g then (g, { F with body := (change K.wipe short k F.body |>.run' 0) }) else e }
        unless callers.isEmpty do
          count := count + 1
          if callers.all fun j => passes Q j.2.1 j.2.2 then left := left ++ [(g, k, short)]
  return (count, left)

/-- The faults, and how many pass among the wipes left out and among those shortened. -/
def counted (x : Nat × List (String × Nat × Bool)) : Nat × Nat × Nat := (x.1, x.2.countP (!·.2.2), x.2.countP (·.2.2))

#guard counted (faults Kem.avx2Build Dsa.avx2 Text.avx2) == (98, 7, 16)
#guard counted (faults Kem.neonBuild Dsa.neonB Text.neon) == (104, 7, 20)

end PQ.Left.Faults
