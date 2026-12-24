import Aggregate.Kernel.Proof.AnyTables
/-! Writes the expressions of the slot circuit as numbers, and the numbers of the three sizes of inner proof, for
tables.py. With the argument ring these are the sizes on the ring digest, with the argument tree the two of them that trees
use, and with the argument any the sizes and the signature circuit for unregistered keys. It is no part of the proof. -/
open Aggregate.Iop Inner Aggregate.Circuit.Rounds.Circ Slot.Each
def encT : Aggregate.Circuit.Rounds.Circ.Term → Nat
  | .rot w m r => 2 * r + 2 ^ 12 * w + 2 ^ 32 * m.toNat
  | .spread w s m => 1 + 2 * s + 2 ^ 12 * w + 2 ^ 32 * m.toNat
def encE (e : WordExpr) : Nat :=
  e.konst.toNat + 2 ^ 64 * e.terms.length + 2 ^ 72 * e.terms.foldr (fun t a => encT t + 2 ^ 96 * a) 0
def main (a : List String) : IO Unit := do
  let c := if a = ["any"] then Aggregate.Circuit.Unregistered.sigCirc else eachCirc
  for T in if a = ["any"] then [Any.Pin.tabs6, Any.Pin.tabs8, Any.Pin.tabs10].map Fidelity.Kernel.plainTabs
      else if a = ["ring"] then [Inner.Tables.tabs8, Inner.Tables.tabs10, Inner.Tables.tabs12]
      else if a = ["tree"] then [Inner.Tables.tabs8, Inner.Tables.tabs10]
      else [Mod.Tables.tabs8, Mod.Tables.tabs10, Mod.Tables.tabs12] do
    let lens := (List.range (2 ^ (T.lmc - 4))).foldr (fun u a =>
      ((List.range 16).map fun i => (T.cells (T.mc + 16 * u + i)).length).foldl max 0 + 64 * a) 0
    let tops := s!"{2 ^ (T.lm + Nat.clog 2 (2 ^ (T.lr - T.lm + 1) + 8))} {2 ^ (3 + T.le + 2 + 1)}"
    IO.println s!"{T.n} {T.mc} {T.lmc} {2 ^ T.lc} {T.lm} {tops} {lens}"
  for R in List.range 8192 do
    IO.println s!"{encE (exprAt c 0 R)}\n{encE (exprAt c 1 R)}"
