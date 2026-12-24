import Test.Prims
import Faest.Spec.Tables.All
import Potluck.Spec.Protocol
/-! Running the specification: SHAKE for the hash, a given tape for the coins. -/
namespace Test
open Faest

/-- FAEST with the tables of `regenTables_ok`, and a fast AES in the PRG. -/
def ctx (s : ParamSet) : Ctx := { faest s s.regenTables false with E := fastAES _ }

def shakeOf (C : Ctx) : Query → C.Ans := shakeRO C.P.lam C.P.M

/-- Run a program; its `i`-th die shows `tape i`. -/
partial def exec {m : Nat} {α : Type} (H : Query → BitVec m) (tape : Nat → Nat) (p : Prog (RO m) α)
    (i : Nat := 0) : IO α :=
  match p with
  | .pure a => pure a
  | .unif n k => exec H tape (k (Fin.ofNat (n + 1) (tape i))) (i + 1)
  | .query q k => exec H tape (k (H q)) i

def seeded (seed i : Nat) : Nat := natOfBytes (shake 168 (bytesOfNat (seed * 2 ^ 64 + i) 16) 80)

/-- Print the verdict, and stop on a failure. -/
def check (name : String) (ok : Bool) : IO Unit := do
  IO.println s!"{if ok then "ok  " else "FAIL"} {name}"
  (← IO.getStdout).flush
  if !ok then IO.Process.exit 1

end Test
