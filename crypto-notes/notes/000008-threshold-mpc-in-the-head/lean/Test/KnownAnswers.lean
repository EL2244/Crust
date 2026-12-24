import Standards.Fips197.Fast
import Standards.Fips202.Fast
import Standards.Sp80090a
import Test.Prims
/-! What the tests on known answers share. AES, SHAKE and the generator are those of note 000014. -/
open Faest (Sig Prog)
open Test Standards Sp80090a
variable {α : Type}

def bytes {n : Nat} (x : BitVec n) : ByteArray := bytesOfNat x.toNat (n / 8)
def bitsAt (n : Nat) (b : ByteArray) (start : Nat := 0) : BitVec n :=
  .ofNat n (natOfBytes (b.extract start (start + (n + 7) / 8)))

/-- Run a program with the given functions; die number `t` shows `coin t`. -/
def exec {S : Sig} (F : (q : S.Q) → S.R q) (coin : Nat → Nat) : Prog S α → (t : Nat := 0) → α
  | .pure a, _ => a
  | .unif n k, t => exec F coin (k (Fin.ofNat (n + 1) (coin t))) (t + 1)
  | .query q k, t => exec F coin (k (F q)) t

def standardBytes (b : ByteArray) : Standards.Bytes := b.data.toList.map (·.toBitVec)
def byteArray {n : Nat} (v : Vector Standards.Byte n) : ByteArray := ⟨v.toArray.map .ofBitVec⟩

/-- The first `n` bytes of SHAKE128 and SHAKE256. -/
def shake128 (m : ByteArray) (n : Nat) : ByteArray :=
  byteArray (bytesOfBitsLsb (Fips202.SHAKE128 (bitsOfBytesLsb (standardBytes m)) (8 * n)))

def shake256 (m : ByteArray) (n : Nat) : ByteArray :=
  byteArray (bytesOfBitsLsb (Fips202.SHAKE256 (bitsOfBytesLsb (standardBytes m)) (8 * n)))

def aes128 (k x : BitVec 128) : BitVec 128 := bitsAt 128 (byteArray (Fips197.AES_128 (bytesLE (n := 16) x) (bytesLE k)))

/-- The generator of the known-answer files: CTR_DRBG with AES-256 and no derivation function. -/
abbrev Drbg := CTR_DRBG.State AES_256

def Drbg.new (seed : ByteArray) : Drbg :=
  CTR_DRBG_Instantiate_algorithm AES_256 ⟨128, by decide⟩ (.ofFn fun i => (bitsOfBytesMsb (standardBytes seed)).getD i false) []

def Drbg.draw (d : Drbg) (n : Nat) : ByteArray × Drbg :=
  match CTR_DRBG_Generate_algorithm AES_256 ⟨128, by decide⟩ (2 ^ 48) d (8 * n) [] with
  | some (out, d) => (byteArray (bytesOfBitsMsb out), d)
  | none => (.empty, d)

def hexBytes (s : String) : ByteArray :=
  let digit (c : Char) : Nat := if c.isDigit then c.toNat - 48 else c.toLower.toNat - 87
  let rec go : List Char → ByteArray → ByteArray
    | a :: b :: r, acc => go r (acc.push (16 * digit a + digit b).toUInt8)
    | _, acc => acc
  go s.toList .empty

def require (what : String) (ok : Bool) : IO Unit := do
  IO.println s!"  {if ok then "ok" else "FAILED"}: {what}"
  (← IO.getStdout).flush
  unless ok do throw (.userError what)

/-- The entries `(seed, msg, pk, sk, sm)` of a known-answer file, or the first `ENTRIES` of them. -/
def entries (file : String) : IO (List (ByteArray × ByteArray × ByteArray × ByteArray × ByteArray)) := do
  let lines := (← IO.FS.lines file).toList
  let values (key : String) := (lines.filter (·.startsWith s!"{key} = ")).map fun l =>
    hexBytes (l.drop (key.length + 3)).toString
  let all := (values "seed").zip ((values "msg").zip ((values "pk").zip ((values "sk").zip (values "sm"))))
  pure (all.take (((← IO.getEnv "ENTRIES").bind String.toNat?).getD all.length))
