import NistP.Protocol.ApiExec
import NistP.Protocol.Sha2
/-! vectors FILE..: runs files in the form of ../code/small/testdata and ../vectors on the specification (NistP/Protocol/ApiExec.lean).
Fails if an answer differs, a line cannot be read, or a file has no case. -/
open NistP NistP.Api NistP.Hash

def toHex (b : Bytes) : String :=
  String.join (b.map fun x => String.ofList [Nat.digitChar (x.toNat / 16), Nat.digitChar (x.toNat % 16)])

def shown : Status × Bytes → String
  | (.ok, b) => toHex b
  | (.infinity, b) => if b.all (· == 0) then "inf" else "?"
  | (.invalid, b) => if b.all (· == 0) then "reject" else "?"

def verdict : Status → String
  | .ok => "ok"
  | .invalid => "reject"
  | .infinity => "?"

/-- A SEC 1 string as `x || y`: the first octet dropped, or decompressed; the zeros of a refusal are no point. -/
def plain (c : Params) : Bytes → Bytes
  | 4 :: xy => xy
  | s => (decompress c s).2

def answer (f : List String) : Option String := do
  let c ← match f[1]? with
    | some "p384" => some params384
    | some "p521" => some params521
    | _ => none
  let h (s : String) : Bytes := if s = "-" then [] else hex s
  match f.head?, f.drop 2 with
  | some "base", [k] => shown (mulBase c (h k))
  | some "mul", [k, P] => shown (mul c (h k) (h P))
  | some "muladd", [a, b, P] => shown (mul2 c (h a) (h b) (h P))
  | some "add", [P, Q] => shown (add c (h P) (h Q))
  | some "ecdh", [k, S] => shown (ecdh c (h k) (plain c (h S)))
  | some "check", [P] => verdict (pointCheck c (h P))
  | some "decompress", [S] => shown (decompress c (h S))
  | some "sign", [d, k, H] => shown (ecdsaSign c (h d) (h k) (digestToE c (h H)))
  | some "verify", [Q, H, rs] => verdict (ecdsaVerify c (h rs) (h Q) (digestToE c (h H)))
  | some "sc", ["add", a, b] => toHex (scalarAdd c (h a) (h b))
  | some "sc", ["mul", a, b] => toHex (scalarMul c (h a) (h b))
  | some "sc", ["inv", a] => toHex (scalarInv c (h a))
  | some "sc", ["wide", a] => toHex (scalarReduceWide c (h a))
  | _, _ => none

def main (files : List String) : IO UInt32 := do
  let mut bad := files.isEmpty
  for name in files do
    let lines := (← IO.FS.lines name).toList.filter fun l => l ≠ "" ∧ l.front ≠ '#'
    let wrong := (lines.map fun l => Task.spawn fun _ =>
      let f := l.splitOn " "
      if answer f.dropLast = f.getLast? then none else some l).filterMap (·.get)
    IO.println s!"{name}: {lines.length} cases, {wrong.length} wrong"
    for l in wrong.take 3 do IO.println (l.take 100)
    bad := bad || lines.isEmpty || !wrong.isEmpty
  pure (if bad then 1 else 0)
