import Channels.Statement.Scalar
/-! # Runs the map to scalars of Channels.Statement.Scalar on fixed draws

It prints the test vectors in commonware/handshake/vectors/scalar.txt: the ends of the range, both sides of n − 1, draws that
leave n − 1 or a run of ones at one of eleven bytes, and draws with no pattern.

    lake build +Channels.Statement.Scalar && lake env lean --run run/Scalar.lean -/
open Standards Channels.Curve

def hex (x : List Byte) : String := String.join (x.map BitVec.toHex)

def main : IO Unit := do
  IO.println "# Made by lean/run/Scalar.lean from the definition of the theorems: a draw and its scalar."
  let m := n - 1
  let ends := [0, 1, m - 2, m - 1, m, m + 1, m + 2, 2 ^ 521 - 1, 2 ^ 521, 2 ^ 521 + m - 1, 2 ^ 527 + m, 2 ^ 528 - 1]
  let places := [1, 2, 9, 17, 31, 32, 33, 34, 49, 64, 65].flatMap fun k =>
    let b := 256 ^ k
    [m / b * b - 1, (m / b + 1) * b, m + b - 1, b - 1]
  let mixed := (List.range 12).map fun k => 3 ^ (400 + k) % 2 ^ 528
  for (u, k) in (ends ++ places ++ mixed).eraseDups.zipIdx do
    let draw : Vector Byte 98 := bytesBE (.ofNat _ (u * 2 ^ 256 + 5 ^ (200 + k) % 2 ^ 256))
    IO.println s!"{hex draw.toList} = {hex (scalar draw).toList}"
