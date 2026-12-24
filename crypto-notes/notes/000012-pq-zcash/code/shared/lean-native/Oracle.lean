import Validator.ValidatorParts.Sig
import Validator.ValidatorParts.Const
/-! What the drivers share: G as one-block BLAKE2b-512, the validator's coins, bytes and files. -/
namespace Native
open ByteValidator hiding IO
@[extern "note_blake2b"] opaque blake2b (s0 s1 : UInt64) (m : @& ByteArray) : ByteArray
@[extern "note_products"] opaque products : BaseIO UInt64
def pack (s : Str) : ByteArray := s.foldl (fun a b => a.push (UInt8.ofFin b)) (.emptyWithCapacity 128)
def unpackGo (b : ByteArray) (lo : Nat) : Nat → Str → Str
  | 0, s => s
  | n + 1, s => unpackGo b lo n ((b.get! (lo + n)).toFin :: s)
/-- n bytes from lo on, or fewer at the end. -/
def slice (b : ByteArray) (lo n : Nat) : Str := unpackGo b lo (min n (b.size - lo)) []
def unpack (b : ByteArray) : Str := slice b 0 b.size
def wd64 (s : Str) : Wd 64 := if h : s.length = 64 then ⟨s, h⟩ else ⟨List.replicate 64 0, by simp⟩
/-- The oracle under a salt (0, 0: plain BLAKE2b), on points of 128 bytes. Block 0 is computed once, the others when they are read. -/
def oracle (salt : UInt64 × UInt64) : Log := fun p => if p.length ≠ 128 then none else let h := fun j => wd64 (unpack (blake2b salt.1 salt.2 (pack (call p j))))
  let a := h 0; some fun j => if j.1 = 0 then a else h j.1
def u64At (b : ByteArray) (o : Nat) : UInt64 := (List.range 8).foldr (fun i x => x <<< 8 ||| (b.get! (o + i)).toUInt64) 0
def natAt (b : ByteArray) (o n : Nat) : Nat := val (slice b o n)
/-- The validator's coins from a seed: coin i is the first two words of BLAKE2b on the seed and i. -/
def coins (seed : Str) : Coin := fun i => let y := blake2b 0 0 (pack (seed ++ le 8 i.1)); ⟨u64At y 0, u64At y 8⟩
def freshSeed : IO Str := return unpack (← IO.getRandomBytes 32)
def hexVal (c : Char) : Nat := if c.isDigit then c.toNat - 48 else c.toLower.toNat - 87
def unhexL : List Char → Str
  | a :: b :: l => Fin.ofNat 256 (16 * hexVal a + hexVal b) :: unhexL l
  | _ => []
def unhex (s : String) : Str := unhexL s.toList
def hex (s : Str) : String := String.ofList (s.flatMap fun b => [Nat.digitChar (b.1 / 16), Nat.digitChar (b.1 % 16)])
/-- The salt named by the variable GSALT (32 hex digits), if any. -/
def getOracle : IO Log := do
  let s := unhex ((← IO.getEnv "GSALT").getD ""); return oracle (lane s 0, lane s 1)
def timed {α : Type} (f : Unit → α) : IO (α × Nat) := do
  let t ← IO.monoMsNow; let a ← IO.lazyPure f; return (a, (← IO.monoMsNow) - t)
def say (name : String) (f : Unit → Bool) : IO Bool := do
  let (b, t) ← timed f; IO.println s!"{name} {if b then "pass" else "FAIL"} {t} ms"; (← IO.getStdout).flush; return b
def putF (o : ByteArray) (x : F) : ByteArray := (List.range 8).foldl (fun o i => o.push (x.hi >>> (8 * i).toUInt64).toUInt8)
  ((List.range 8).foldl (fun o i => o.push (x.lo >>> (8 * i).toUInt64).toUInt8) o)
def packF (v : Array F) : ByteArray := v.foldl putF .empty
def unpackF (b : ByteArray) (o n : Nat) : Array F := Array.ofFn (n := n) fun i => ⟨u64At b (o + 16 * i), u64At b (o + 16 * i + 8)⟩
/-- States of 200 bytes. -/
def unpackSt (b : ByteArray) : Array St := Array.ofFn (n := b.size / 200) fun i => .ofFn fun l => u64At b (200 * i + 8 * l)
end Native
