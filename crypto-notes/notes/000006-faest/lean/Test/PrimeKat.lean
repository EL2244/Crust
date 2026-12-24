import Test.Potluck.Common
/-! `sign'` and `verify'` on the FAEST′ lines of the Rust crate's vectors. usage: primekat FILE SET -/
open Faest Test

def unhex (s : String) : ByteArray :=
  let s := (if s == "-" then "" else s).toUTF8
  let v (c : UInt8) : UInt8 := if c < 58 then c - 48 else c - 87
  ⟨(Array.range (s.size / 2)).map fun i => (v s[2 * i]! <<< (4 : UInt8)) ||| v s[2 * i + 1]!⟩

def main (args : List String) : IO Unit := do
  let [file, set] := args | throw (.userError "usage")
  let some s := [("128s", ParamSet.f128s), ("128f", .f128f), ("EM-128s", .em128s), ("EM-128f", .em128f)].lookup set
    | throw (.userError set)
  let C := ctx s
  for line in ← IO.FS.lines file do
    let ["prime", name, k, x, y, rho, digest, msg] := line.splitOn " " | continue
    if name ≠ set then continue
    let bv {n} (t : String) : BitVec n := .ofNat n (natOfBytes (unhex t))
    let run {α} (p : Prog C.O α) := exec (shakeOf C) id p
    let (pk, m) : PK C.P × Bits := (⟨bv x, bv y⟩, unpackBits (unhex msg))
    let some σ ← run (C.sign' (bv k) pk m (bv rho)) | check set false
    check s!"FAEST′-{set}: the signature has the stored digest, and verify' accepts"
      ((shake 168 (packBits σ.toBits) 32).data == (unhex digest).data && (← run (C.verifyBits' pk m σ.toBits)))
