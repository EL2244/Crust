import ByteInstance.TransportCodec
import LedgerRules.ByteHash
import LedgerRules.LaneInstance
/-! 32-byte words, BLAKE3, coins. -/
namespace WalletNet
def hexD (n : UInt8) : Char := if n < 10 then Char.ofNat (48 + n.toNat) else Char.ofNat (87 + n.toNat)
def hex (b : ByteArray) : String := b.foldl (fun s x => (s.push (hexD (x >>> 4))).push (hexD (x &&& 15))) ""
def unhex (s : String) : ByteArray := Id.run do
  let u := s.toUTF8; let d (c : UInt8) : UInt8 := if c ≥ 97 then c - 87 else c - 48
  let mut o := ByteArray.empty
  for i in [0:u.size / 2] do o := o.push (d (at8 u (2*i)) <<< 4 ||| d (at8 u (2*i+1)))
  o
abbrev W := LedgerRules.ChainCircuits.W4
@[noinline] def putW (w : W) (b : ByteArray) : ByteArray := put64 w.d (put64 w.c (put64 w.b (put64 w.a b)))
@[noinline] def getW : Rd W := fun b i => if i + 32 ≤ b.size then some (⟨at64 b i, at64 b (i+8), at64 b (i+16), at64 b (i+24)⟩, i + 32) else none
instance : Cod W := ⟨putW, getW⟩
/-- The primitives of the program, as parameters: BLAKE3 on bytes and on words, the two KEMs by operation, the lane's branch number by height,
    and the host's tables of sections and of seats by plan key. -/
class Prims where
  b3 : ByteArray → W
  b3w : List W → W
  kems : UInt8 → ByteArray → ByteArray → ByteArray
  dk : UInt8 → ByteArray → ByteArray → ByteArray
  br : Nat → Nat
  getRaw : W → Option (LedgerRules.ChainCircuits.TransparentLane.Sec (List UInt8) × ByteArray)
  sprOf : W → Option (List Nat)
variable [Prims]
def b3 (b : ByteArray) : W := Prims.b3 b
def b3w (l : List W) : W := Prims.b3w l
def _root_.LedgerRules.ChainCircuits.W4.xor (x y : W) : W := ⟨x.a ^^^ y.a, x.b ^^^ y.b, x.c ^^^ y.c, x.d ^^^ y.d⟩
def hx (w : W) : String := hex (enc w)
def unhx (s : String) : W := (dec (unhex s)).getD default
/-- host hashes, apart from every tag of the core -/
def hh (s : String) (xs : List W) : W := b3w (b3 ("host " ++ s).toUTF8 :: xs)
def prg (k : W) (i : Nat) : W := b3w [k, .ofNat i, .ofNat 0x707267]
def toWords (b : ByteArray) : List W :=
  let p := b ++ ⟨Array.replicate 32 0⟩
  (List.range ((b.size + 31) / 32)).map fun i => ⟨at64 p (32*i), at64 p (32*i+8), at64 p (32*i+16), at64 p (32*i+24)⟩
def ofWords (l : List W) : ByteArray := l.foldl (fun b w => put w b) .empty
end WalletNet
