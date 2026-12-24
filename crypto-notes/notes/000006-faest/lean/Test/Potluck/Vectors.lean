import Test.Potluck.Common
import Lean.Data.Json.Parser
/-! Compares `Potluck/Spec` with other implementations. usage: vectors (sign|tables) FILE [SET …] -/
open Faest Test
open Lean (Json)

def sets : List (String × ParamSet) :=
  [("128s", .f128s), ("128f", .f128f), ("192s", .f192s), ("192f", .f192f), ("256s", .f256s), ("256f", .f256f),
   ("EM-128s", .em128s), ("EM-128f", .em128f), ("EM-192s", .em192s), ("EM-192f", .em192f),
   ("EM-256s", .em256s), ("EM-256f", .em256f)]

def str (j : Json) (k : String) : String := (j.getObjValD k).getStr?.toOption.get!
def bytes (j : Json) (k : String) : ByteArray :=
  let s := (str j k).toUTF8
  let v (c : UInt8) : UInt8 := if c < 58 then c - 48 else c - 87
  ⟨(Array.range (s.size / 2)).map fun i => (v s[2 * i]! <<< (4 : UInt8)) ||| v s[2 * i + 1]!⟩
def bv {n : Nat} (j : Json) (k : String) : BitVec n := .ofNat n (natOfBytes (bytes j k))
def same (j : Json) (k : String) (b : Bits) : Bool := (packBits b).data == (bytes j k).data

def testSign (C : Ctx) (name : String) (v : Json) : IO Unit := do
  let run {α} (p : Prog C.O α) := exec (shakeOf C) id p
  let pk : PK C.P := ⟨bv v "x", bv v "y"⟩
  let (msg, sig) := (unpackBits (bytes v "msg"), unpackBits (bytes v "sig"))
  let some σ ← run (C.sign' (bv v "k") pk msg (bv v "rho")) | check name false
  check s!"{name}: key valid, sign' gives the same {sig.length / 8} bytes, verify' accepts"
    (C.validKey pk (bv v "k") && σ.toBits == sig && (← run (C.verifyBits' pk msg sig)))
  if C.P.lam == 128 && C.P.k ≤ 8 then
    let other := msg ++ List.replicate 8 false
    let moved := { σ with a := C.addMu (← run (C.digest pk other)) (C.addMu (← run (C.digest pk msg)) σ.a) }
    let flip {n m} (v : Vector (BitVec n) m) := v.setIfInBounds 0 (v.getD 0 0 ^^^ 1)
    let changed : List (Signature C.P) := [{ σ with c := flip σ.c }, { σ with cmult := flip σ.cmult },
      { σ with ut := σ.ut.set 0 (σ.ut[0] + 1) }, { σ with d := σ.d ^^^ 1 }, { σ with a := σ.a.set 0 (σ.a[0] + 1) },
      { σ with coms := flip σ.coms }, { σ with nodes := flip σ.nodes }, { σ with ch3 := σ.ch3 ^^^ 1 },
      { σ with ivpre := σ.ivpre ^^^ 1 }, { σ with ctr := σ.ctr ^^^ 1 }]
    let cases := changed.map (fun s => (msg, s.toBits)) ++ [(other, sig), (other, moved.toBits), (msg, sig ++ [false])]
    check s!"{name}: verify' rejects {cases.length} altered inputs, and v3's verifier rejects the signature"
      (!(← cases.anyM fun (m, s) => run (C.verifyBits' pk m s)) && !(← run (C.verifyBits pk msg sig)))

/-- Lean's tables in the order of the Rust constants: the `W` matrices by columns, `F` and `G` by rows. -/
def testTables (C : Ctx) (name : String) (v : Json) : IO Unit :=
  check s!"{name}: the Rust code's CRT tables are regenTables, word for word" <| same v "file" <|
    bitsL ((List.range C.P.tau).map fun i => BitVec.ofNat 16 (C.T.Mi i))
    ++ bitsL (C.T.Wcrt.toList ++ (List.range C.P.w).map (fun i => .ofNat _ (C.T.Mtree <<< i))
      ++ C.T.Wtree.toList ++ C.T.Wgate.toList ++ C.T.F.toList ++ C.T.G.toList.map (·.setWidth _))

def main : List String → IO Unit
  | kind :: file :: only => do
    check "the fast AES is the specification's on 60 inputs" <| [128, 192, 256].all fun l => (List.range 20).all fun i =>
      aes l (.ofNat _ (seeded l i)) (.ofNat _ (seeded 0 i)) == fastAES l (.ofNat _ (seeded l i)) (.ofNat _ (seeded 0 i))
    for v in ← IO.ofExcept (Json.parse (← IO.FS.readFile file) >>= Json.getArr?) do
      let name := str v "set"
      let some s := sets.lookup name | throw (.userError name)
      if only.isEmpty || only.contains name then
        (if kind == "sign" then testSign else testTables) (ctx s) name v
  | _ => throw (.userError "usage")
