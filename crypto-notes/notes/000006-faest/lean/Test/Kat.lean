import Test.Prims
import Faest.Spec.Tables.All
import Faest.Spec.Wire
import Lean.Data.Json
open Faest Test Lean

def hexVal (c : Char) : Nat := if c.isDigit then c.toNat - 48 else c.toLower.toNat - 87
def hexNat (s : String) : Nat := (s.toList.drop 2).foldl (fun a c => 16*a + hexVal c) 0
def hexBytes (s : String) : ByteArray :=
  let rec go : List Char → ByteArray → ByteArray
    | a :: b :: r, acc => go r (acc.push (16 * hexVal a + hexVal b).toUInt8)
    | _, acc => acc
  go s.toList .empty
def toHex (b : ByteArray) : String :=
  String.join (b.toList.map fun x => String.ofList [Nat.digitChar (x.toNat/16), Nat.digitChar (x.toNat%16)])

def setOf : String → Option ParamSet
  | "128s" => some .f128s | "128f" => some .f128f | "192s" => some .f192s | "192f" => some .f192f
  | "256s" => some .f256s | "256f" => some .f256f
  | "EM-128s" => some .em128s | "EM-128f" => some .em128f | "EM-192s" => some .em192s
  | "EM-192f" => some .em192f | "EM-256s" => some .em256s | "EM-256f" => some .em256f
  | _ => none

def loadTables (P : Params) : IO (Tables P) := do
  let s ← IO.FS.readFile s!"tables/t_{P.lam}_{P.tau}_{P.w}.json"
  let j ← IO.ofExcept (Json.parse s)
  let arr (k : String) : IO (Array Nat) := do
    let a ← IO.ofExcept (j.getObjValAs? (Array String) k); pure (a.map hexNat)
  let M ← arr "M"; let Wc ← arr "Wc"; let Wt ← arr "Wt"; let Wg ← arr "Wg"; let F ← arr "F"; let G ← arr "G"
  let Mt := hexNat (← IO.ofExcept (j.getObjValAs? String "Mt"))
  let col (rows : Array Nat) (c : Nat) : BitVec P.lam := bvOfFn _ fun r => (rows[r]!).testBit c
  pure { Mi := fun i => M.getD i 0, Mtree := Mt
         Wcrt := Vector.ofFn fun i => BitVec.ofNat _ Wc[i.val]!
         Wtree := Vector.ofFn fun i => col Wt i
         Wgate := Vector.ofFn fun i => col Wg i
         F := Vector.ofFn fun i => BitVec.ofNat _ F[i.val]!
         G := Vector.ofFn fun i => BitVec.ofNat _ G[i.val]! }

def sigLen (P : Params) : Nat :=
  (P.ell * (P.tau - 1) + 10 * P.nmult + 4 * P.lam + P.ell + 6 * P.lam + P.ncom * P.tau + P.lam * P.Topen
    + P.lam + 128 + 32) / 8

def parseSig (P : Params) (b : ByteArray) : Option (Signature P) :=
  if b.size ≠ sigLen P then none else
  let g (o n : Nat) : BitVec n := BitVec.ofNat n (natOfBytes (b.extract (o/8) ((o+n)/8)))
  let o1 := P.ell * (P.tau - 1); let o2 := o1 + 10 * P.nmult; let o3 := o2 + 4 * P.lam
  let o4 := o3 + P.ell; let o5 := o4 + 6 * P.lam; let o6 := o5 + P.ncom * P.tau
  let o7 := o6 + P.lam * P.Topen
  some { c := Vector.ofFn fun i => g (P.ell * i) _
         cmult := Vector.ofFn fun i => g (o1 + P.nmult * i) _
         ut := Vector.ofFn fun i => ⟨g (o2 + P.lam * i) _⟩
         d := g o3 _
         a := Vector.ofFn fun i => ⟨g (o4 + P.lam * i) _⟩
         coms := Vector.ofFn fun i => g (o5 + P.ncom * i) _
         nodes := Vector.ofFn fun i => g (o6 + P.lam * i) _
         ch3 := g o7 _, ivpre := g (o7 + P.lam) _, ctr := g (o7 + P.lam + 128) _ }

def aesCheck : IO Bool := do
  let mut ok := true
  let pt := BitVec.ofNat 128 (natOfBytes (hexBytes "00112233445566778899aabbccddeeff"))
  for (lam, ct) in [(128, "69c4e0d86a7b0430d8cdb78070b4c55a"), (192, "dda97ca4864cdfe06eaf70a0ec0d7191"),
      (256, "8ea2b7ca516745bfeafc49904b496089")] do
    let k := BitVec.ofNat lam (natOfBytes ⟨(List.range (lam/8)).toArray.map (·.toUInt8)⟩)
    ok := ok && toHex (bytesOfNat (aes lam k pt).toNat 16) == ct
    for i in [0:20] do
      let r := shake 168 (bytesOfNat (1000*lam+i) 4) 64
      let k := BitVec.ofNat lam (natOfBytes (r.extract 0 32)); let x := BitVec.ofNat 128 (natOfBytes (r.extract 32 48))
      ok := ok && aes lam k x == fastAES lam k x
  ok := ok && toHex (shake 168 .empty 8) == "7f9c2ba4e88f827d" && toHex (shake 136 .empty 8) == "46b9dd2b0ba88d13"
  pure ok

/-- usage: kat <kats.json> <skWithX 0/1> [set …]. KAT_SPEC_AES keeps the AES of `Spec` in the PRG, KAT_JSON_TABLES reads
`tables/`, and KAT_FEW skips the altered signatures. -/
def main (args : List String) : IO UInt32 := do
  IO.println s!"aes/shake self-check: {← aesCheck}"
  let file := args[0]!; let withX := args[1]! == "1"; let only := args.drop 2
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
  let arr ← IO.ofExcept j.getArr?
  let mut bad := 0
  for v in arr do
    let f (k : String) : IO String := IO.ofExcept (v.getObjValAs? String k)
    let name ← f "set"
    if !only.isEmpty && !only.contains name then continue
    let some s := setOf name | throw (IO.userError name)
    let T ← if (← IO.getEnv "KAT_JSON_TABLES").isSome then loadTables s.params else pure s.regenTables
    let C0 := faest s T withX
    let C : Ctx := if (← IO.getEnv "KAT_SPEC_AES").isSome then C0 else { C0 with E := fastAES _ }
    let bv (n : Nat) (k : String) : IO (BitVec n) := do pure (BitVec.ofNat n (natOfBytes (hexBytes (← f k))))
    let k ← bv C.P.lam "k"; let x ← bv C.P.nx "x"; let y ← bv C.P.ny "y"; let rho ← bv C.P.lam "rho"
    let msg := unpackBits (hexBytes (← f "msg")); let sig := hexBytes (← f "sig")
    let H := shakeRO C.P.lam C.P.M
    let pk : PK C.P := ⟨x, y⟩
    let t0 ← IO.monoMsNow
    let okKey := C.owf x k == y && C.validKey pk k
    let mine := match runProg H (C.sign k pk msg rho) with
      | some σ => packBits σ.toBits
      | none => .empty
    let okSign := toHex mine == toHex sig
    IO.println s!"{name}: key {okKey} sign {okSign} len {mine.size}"
    let t1 ← IO.monoMsNow
    let ver (m : Bits) (b : ByteArray) : Bool := runProg H (C.verifyBits pk m (unpackBits b))
    let okVer := ver msg sig
    IO.println s!"  verify {okVer}"
    let t2 ← IO.monoMsNow
    -- tamper: one byte in several fields, and the message
    let n := sig.size
    let few := (← IO.getEnv "KAT_FEW").isSome
    let spots := (if few then List.take 0 else id) [0, C.P.ell*(C.P.tau-1)/8 + 1, n/2, n - 21 - C.P.lam/8, n - 30 - C.P.lam/4, n - 10, n - 4]
    let rej := spots.map fun i => !ver msg (sig.set! i (sig[i]! ^^^ 1))
    let rejM := !ver (msg ++ List.replicate 8 false) sig && !ver msg (sig.push 0)
      && ((Signature.parse C.P (unpackBits sig)).map (·.toBits)) == ((parseSig C.P sig).map (·.toBits))
    IO.println s!"  tampered rejected {rej} msg {rejM}  (sign {t1-t0} ms, verify {t2-t1} ms)"
    (← IO.getStdout).flush
    if !(okKey && okSign && okVer && rej.all id && rejM) then bad := bad + 1
  IO.println s!"failures: {bad}"
  pure bad.toUInt32
