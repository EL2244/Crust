import Oracle
import Validator.ValidatorParts.Validator
import Validator.ValidatorParts.Load
/-! column_tests TABLE..: the field products that the validator's two tests of a column make (build with --clmul), at one place and at all places of a proof. -/
open ByteValidator hiding IO
open Native
def count (f : Unit → Bool) : IO Nat := do
  let a ← products; let b ← IO.lazyPure f; let c ← products; return (c - a).toNat + (b && false).toNat
def bits (n : Nat) : String := let x := Float.log2 n.toFloat; let k := (x * 10).ceil.toUInt64.toNat; s!"2^{k / 10}.{k % 10}"
def main (a : List String) : IO Unit := do
  let r := coins [1]; let rnd := fun n o => (List.range ((n + 15) / 16)).flatMap (fun i => (r (Fin.ofNat _ (o + i))).bytes) |>.take n
  let mut worst := (0, 0, 0)
  for E in xents do
    if E.ins.isEmpty then
      let L := E.top; let ctx := (List.range (4 * L.np + 2 * 2 ^ L.lm + L.w + L.k)).map fun i => r (Fin.ofNat _ i)
      let n ← count fun _ => SealLevels.pass ⟨[], L.N, L.w, L.lm, L.H, E.g, ctx⟩ (L.N - 1) (rnd (16 * L.w) 9999)
      if worst.1 * worst.2.1 < n * L.N then worst := (n, L.N, E.J)
  IO.println s!"pass, worst shape of one level ({worst.2.2} sites): {worst.1} products a column, {worst.2.1} columns, {bits (worst.1 * worst.2.1)} a block proof"
  for p in a do
    let T := CodeLoaders.tables (← IO.FS.readBinFile p)
    let n ← count fun _ => T.keep (rnd T.n6 0) (rnd 10272 5000) (rnd 14048 6000) 12345 (rnd (32 + 2 * T.ns) 7000)
    IO.println s!"keep, K = {T.K}: {n} products a column, {bits (n * 65536)} a wallet proof"
