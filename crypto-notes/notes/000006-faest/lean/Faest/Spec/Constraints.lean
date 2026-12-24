import Faest.Spec.AES
import Faest.Spec.Alg
/-!
# The one-way functions and their constraints (spec Table 3.3, §7, App. A)

Bit arrays of the specification are grouped into bytes: index `8i + j` is bit `j` of byte `i`.
Indices in Figs. 7.14–7.18 are written here in bytes, except the single bits `w[0]`, `w[1]`, `in[0]`.
-/
namespace Faest

/-- Table 3.3. -/
structure OWF where
  lam : Nat
  em : Bool

namespace OWF
variable (p : OWF)
def Nk : Nat := p.lam / 32
def Nst : Nat := if p.em then p.lam / 32 else 4
/-- `N_st-bits` -/
def nx : Nat := 32 * p.Nst
def beta : Nat := (p.lam + p.nx - 1) / p.nx
def ny : Nat := p.beta * p.nx
def R : Nat := max p.Nk p.Nst + 6
def Ske : Nat := if p.em then 0 else 56 + 28 * (p.lam / 256) - p.lam / 8
def lke : Nat := p.lam + 8 * p.Ske
def lenc : Nat := (p.R / 2 - 1) * p.nx
def ell : Nat := p.lke + p.beta * p.lenc
/-- distance, in words, between key words that depend on `SubWord` -/
def step : Nat := if p.lam = 192 then 6 else 4

def expand (key : List B8) : List B8 := keyExpansion p.Nk p.Nst p.R key

/-- The block cipher: AES for 128-bit blocks, and otherwise Rijndael. -/
def cipher (key inp : List B8) : List B8 :=
  if p.Nst = 4 then bytesOf (aes p.lam (ofBytes _ key) (ofBytes _ inp)) else encrypt p.Nst p.R (p.expand key) inp

/-- `in_b`: flip bit 0 for the second block. -/
def block (x : List B8) (b : Nat) : List B8 := if b = 1 then x.modify 0 (· + 1) else x

/-- `E_k(x)` (§3.1.1) on bytes. -/
def eval (x k : List B8) : List B8 :=
  if p.em then addBytes (p.cipher x k) k
  else (tab p.beta fun b => p.cipher k (block x b)).flatten

/-- The states after `ShiftRows` in rounds `2, 4, …, R − 2`. -/
def trace (kbar inp : List B8) : List B8 :=
  (tab (p.R / 2 - 1) fun r => subShift p.Nst (roundState p.Nst kbar inp (2 * r + 1))).flatten

/-- `ExtendWitness` (Fig. 7.13) on bytes. -/
def extend (x k : List B8) : List B8 :=
  if p.em then k ++ p.trace (p.expand x) k
  else
    let kbar := p.expand k
    kbar.take (4 * p.Nk) ++ (tab (p.Ske / 4) fun j => word kbar (p.Nk + p.step * j)).flatten ++
      (tab p.beta fun b => p.trace kbar (block x b)).flatten
end OWF

/-- The generators `α₈` of App. A.1. -/
def alpha8 (n : Nat) : GF n :=
  ⟨BitVec.ofNat n <| match n with
    | 128 => 0x053d8555a9979a1ca13fe8ac5560ce0d
    | 192 => 0x310bc8140e6b3662e665d76c966ebdeaccc8a3d56f389763
    | 256 => 0x04c9a8cf20c95833df229845f8f1e16abed68d38a0474e67969788420bdefee7
    | _ => 0⟩

/-- Eight committed bits (or eight constants), least significant first. -/
structure Byte (Z : Type) where
  (b0 b1 b2 b3 b4 b5 b6 b7 : Z)

namespace Byte
variable {Z W : Type}
def ofFn (f : Nat → Z) : Byte Z := ⟨f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7⟩
def zipWith {V : Type} (f : Z → W → V) (x : Byte Z) (y : Byte W) : Byte V :=
  ⟨f x.b0 y.b0, f x.b1 y.b1, f x.b2 y.b2, f x.b3 y.b3, f x.b4 y.b4, f x.b5 y.b5, f x.b6 y.b6, f x.b7 y.b7⟩
end Byte

/-- The operations of one party together with the powers `α₈⁰ … α₈⁷`. -/
structure ZK (n : Nat) (Z : Type) where
  A : Alg (GF n) Z
  pw : Byte (GF n)

namespace ZK
variable {n : Nat} {Z : Type} (z : ZK n Z)

/-- `ByteCombine` of a public byte (Fig. 3.4). -/
def lift8 (c : B8) : GF n :=
  let t (i : Nat) (a : GF n) : GF n := if c.val.getLsbD i then a else 0
  t 0 z.pw.b0 + t 1 z.pw.b1 + t 2 z.pw.b2 + t 3 z.pw.b3 + t 4 z.pw.b4 + t 5 z.pw.b5 + t 6 z.pw.b6 +
    t 7 z.pw.b7

/-- `ConstantToVOLE` of a bit, and of the bits of a byte. -/
def cbit (b : Bool) : Z := z.A.const (.ofBool b)
def cbyte (c : B8) : Byte Z := .ofFn fun i => z.cbit (c.val.getLsbD i)
/-- Fillers for out-of-range reads, which do not occur. -/
def z1 : Z := z.cbit false
def z8 : Byte Z := z.cbyte 0

local infixl:65 " +ᶻ " => z.A.add
local infixl:70 " *ᶻ " => z.A.mul

def addByte (x y : Byte Z) : Byte Z := Byte.zipWith z.A.add x y

/-- `AddRoundKey` (Fig. 7.12), also the bitwise sum of words. -/
def addBits (s k : List (Byte Z)) : List (Byte Z) := List.zipWith z.addByte s k

/-- Fig. 7.4 -/
def byteCombine (x : Byte Z) : Z :=
  let s := z.A.smul
  s z.pw.b0 x.b0 +ᶻ s z.pw.b1 x.b1 +ᶻ s z.pw.b2 x.b2 +ᶻ s z.pw.b3 x.b3 +ᶻ s z.pw.b4 x.b4 +ᶻ
    s z.pw.b5 x.b5 +ᶻ s z.pw.b6 x.b6 +ᶻ s z.pw.b7 x.b7

/-- Fig. 7.5 -/
def squareBits (x : Byte Z) : Byte Z where
  b0 := x.b0 +ᶻ x.b4 +ᶻ x.b6
  b1 := x.b4 +ᶻ x.b6 +ᶻ x.b7
  b2 := x.b1 +ᶻ x.b5
  b3 := x.b4 +ᶻ x.b5 +ᶻ x.b6 +ᶻ x.b7
  b4 := x.b2 +ᶻ x.b4 +ᶻ x.b7
  b5 := x.b5 +ᶻ x.b6
  b6 := x.b3 +ᶻ x.b5
  b7 := x.b6 +ᶻ x.b7

def squareAndCombine (x : Byte Z) : Z := z.byteCombine (z.squareBits x)

/-- The conjugates `x^(2^j)`, `j < 8`, of one byte (Fig. 7.5). -/
def conjugates (x0 : Byte Z) : Byte Z :=
  let x1 := z.squareBits x0; let x2 := z.squareBits x1; let x3 := z.squareBits x2
  let x4 := z.squareBits x3; let x5 := z.squareBits x4; let x6 := z.squareBits x5
  let x7 := z.squareBits x6
  let c := z.byteCombine
  ⟨c x0, c x1, c x2, c x3, c x4, c x5, c x6, c x7⟩

/-- Fig. 7.6, for one byte. -/
def inverseAffine (x : Byte Z) : Byte Z where
  b0 := x.b7 +ᶻ x.b5 +ᶻ x.b2 +ᶻ z.cbit true
  b1 := x.b0 +ᶻ x.b6 +ᶻ x.b3 +ᶻ z.cbit false
  b2 := x.b1 +ᶻ x.b7 +ᶻ x.b4 +ᶻ z.cbit true
  b3 := x.b2 +ᶻ x.b0 +ᶻ x.b5 +ᶻ z.cbit false
  b4 := x.b3 +ᶻ x.b1 +ᶻ x.b6 +ᶻ z.cbit false
  b5 := x.b4 +ᶻ x.b2 +ᶻ x.b7 +ᶻ z.cbit false
  b6 := x.b5 +ᶻ x.b3 +ᶻ x.b0 +ᶻ z.cbit false
  b7 := x.b6 +ᶻ x.b4 +ᶻ x.b1 +ᶻ z.cbit false

/-- Fig. 7.7, for one byte. -/
def inverseSBoxEval (x : Byte Z) : Z :=
  let c := z.conjugates (z.inverseAffine x)
  c.b1 *ᶻ c.b2 *ᶻ c.b3 *ᶻ c.b4 *ᶻ c.b5 *ᶻ c.b6 *ᶻ c.b7

/-- Fig. 7.7, for one byte. -/
def sBoxEval (x : Byte Z) : Z :=
  let c := z.conjugates x
  let ζ (χ : Nat) := z.A.smul (z.lift8 (byte χ))
  let p10 := c.b0 *ᶻ c.b1; let f10 := ζ 0x05 c.b1 +ᶻ ζ 0x09 c.b0
  let p11 := c.b2 *ᶻ c.b3; let f11 := ζ 0xf9 c.b3 +ᶻ ζ 0x25 c.b2
  let p12 := c.b4 *ᶻ c.b5; let f12 := ζ 0xf4 c.b5 +ᶻ ζ 0x01 c.b4
  let p13 := c.b6 *ᶻ c.b7; let f13 := ζ 0xb5 c.b7 +ᶻ ζ 0x8f c.b6
  let p20 := p10 *ᶻ p11; let f20 := f10 *ᶻ p11 +ᶻ f11 *ᶻ p10
  let p21 := p12 *ᶻ p13; let f21 := f12 *ᶻ p13 +ᶻ f13 *ᶻ p12
  z.A.addc (f20 *ᶻ p21 +ᶻ f21 *ᶻ p20) (z.lift8 (byte 0x63))

/-- Fig. 7.8 -/
def mixColumnsBytes (Nst : Nat) (s : List Z) : List Z :=
  let ν (c : Nat) := z.A.smul (z.lift8 (byte c))
  (tab Nst fun c =>
    let x (r : Nat) := s.getD (4 * c + r) z.z1
    [ν 2 (x 0) +ᶻ ν 3 (x 1) +ᶻ ν 1 (x 2) +ᶻ ν 1 (x 3),
     ν 1 (x 0) +ᶻ ν 2 (x 1) +ᶻ ν 3 (x 2) +ᶻ ν 1 (x 3),
     ν 1 (x 0) +ᶻ ν 1 (x 1) +ᶻ ν 2 (x 2) +ᶻ ν 3 (x 3),
     ν 3 (x 0) +ᶻ ν 1 (x 1) +ᶻ ν 1 (x 2) +ᶻ ν 2 (x 3)]).flatten

/-- Multiplication by `α` on bits (Fig. 7.9, line 5). -/
def xtimeBits (a : Byte Z) : Byte Z :=
  ⟨a.b7, a.b0 +ᶻ a.b7, a.b1, a.b2 +ᶻ a.b7, a.b3 +ᶻ a.b7, a.b4, a.b5, a.b6⟩

/-- Fig. 7.9 -/
def bitwiseMixColumns (Nst : Nat) (s : List (Byte Z)) : List (Byte Z) :=
  let sum5 (a b c d e : Byte Z) := z.addByte (z.addByte (z.addByte (z.addByte a b) c) d) e
  (tab Nst fun c =>
    let a (r : Nat) := s.getD (4 * c + r) z.z8
    let b (r : Nat) := z.xtimeBits (a r)
    [sum5 (b 0) (a 3) (a 2) (b 1) (a 1), sum5 (b 1) (a 0) (a 3) (b 2) (a 2),
     sum5 (b 2) (a 1) (a 0) (b 3) (a 3), sum5 (b 3) (a 2) (a 1) (b 0) (a 0)]).flatten

/-- Fig. 7.11 -/
def inverseShiftRows (Nst : Nat) (s : List (Byte Z)) : List (Byte Z) :=
  tab (4 * Nst) fun i => s.getD (4 * ((i / 4 + Nst - rowShift Nst (i % 4)) % Nst) + i % 4) z.z8

/-- Fig. 7.12 -/
def addRoundKeyBytes (s : List Z) (k : List (Byte Z)) : List Z :=
  List.zipWith (fun si ki => si +ᶻ z.byteCombine ki) s k

variable (p : OWF)

/-- Fig. 7.14. The second component of the state is `i_wd`, in words. -/
def keyExpFwd (w : List (Byte Z)) : List (Byte Z) :=
  ((List.range' p.Nk (4 * (p.R + 1) - p.Nk)).foldl (init := (w.take (4 * p.Nk), p.Nk)) fun (y, iwd) j =>
    if j % p.Nk = 0 ∨ (p.Nk > 6 ∧ j % p.Nk = 4) then (y ++ word w iwd, iwd + 1)
    else (y ++ z.addBits (word y (j - p.Nk)) (word y (j - 1)), iwd)).1

/-- Fig. 7.15; at S-box `j`, `i_wd` is `step · ⌊j/4⌋` words. -/
def keyExpBkwd (x xkey : List (Byte Z)) : List (Byte Z) :=
  let rconEvry := 4 * (p.lam / 128)
  tab p.Ske fun j =>
    let t := z.addByte (x.getD j z.z8) (xkey.getD (4 * (p.step * (j / 4)) + j % 4) z.z8)
    let t := if j % rconEvry = 0 then
        Byte.zipWith z.A.addc t (.ofFn fun i => .ofBool ((rcon (j / rconEvry)).val.getLsbD i))
      else t
    z.inverseAffine t

/-- Fig. 7.16; in iteration `j`, `i_wd` is `N_k − 1 + step · j` words, and `doRotWord` is false
exactly when `λ = 256` and `j` is odd. Returns the constraints and the round keys. -/
def keyExpCstrnts (w : List (Byte Z)) : List Z × List (Byte Z) :=
  let k := z.keyExpFwd p w
  let wbar := z.keyExpBkwd p (w.drop (p.lam / 8)) k
  ((tab (p.Ske / 4) fun j =>
    let kw := word k (p.Nk - 1 + p.step * j)
    let kw := if p.lam = 256 ∧ j % 2 = 1 then kw else rotWord kw
    (tab 4 fun r =>
      let kb := kw.getD r z.z8
      let wb := wbar.getD (4 * j + r) z.z8
      [z.squareAndCombine kb *ᶻ z.byteCombine wb +ᶻ z.byteCombine kb,
       z.byteCombine kb *ᶻ z.squareAndCombine wb +ᶻ z.byteCombine wb]).flatten).flatten, k)

/-- `s̃` in iteration `r` of Fig. 7.17 (lines 10–14). -/
def encMid (out w k : List (Byte Z)) (r : Nat) : List (Byte Z) :=
  if r = p.R / 2 - 1 then z.addBits out (roundKey p.Nst k p.R) else roundKey p.Nst w r

/-- `state-bits` at the start of iteration `r` of Fig. 7.17 (lines 1, 22, 23). -/
def encState (inp out w k : List (Byte Z)) : Nat → List (Byte Z)
  | 0 => z.addBits inp (roundKey p.Nst k 0)
  | r + 1 => z.addBits (z.bitwiseMixColumns p.Nst (z.encMid p out w k r)) (roundKey p.Nst k (2 * r + 2))

/-- Fig. 7.17 -/
def encCstrnts (inp out w k : List (Byte Z)) : List Z :=
  (tab (p.R / 2) fun r =>
    let st := (z.encState p inp out w k r).map z.sBoxEval
    let st := shiftRows z.z1 p.Nst st
    let st := z.mixColumnsBytes p.Nst st
    let st := z.addRoundKeyBytes st (roundKey p.Nst k (2 * r + 1))
    let b := (z.inverseShiftRows p.Nst (z.encMid p out w k r)).map z.inverseSBoxEval
    List.zipWith z.A.add b st).flatten

/-- Fig. 7.18, on the witness grouped into bytes. -/
def owfConstraints (w : List (Byte Z)) (x y : List B8) : List Z :=
  let z0 := z.A.lift ((w.getD 0 z.z8).b0 *ᶻ (w.getD 0 z.z8).b1) 5
  let wt (b : Nat) := (w.drop ((p.lke + b * p.lenc) / 8)).take (p.lenc / 8)
  if p.em then
    let k := (p.expand x).map z.cbyte
    let inp := w.take (p.lam / 8)
    z0 :: z.encCstrnts p inp (z.addBits inp (y.map z.cbyte)) (wt 0) k
  else
    let zk := z.keyExpCstrnts p (w.take (p.lke / 8))
    let inp := x.map z.cbyte
    z0 :: zk.1.map (z.A.lift · 5) ++ (tab p.beta fun b =>
      let inb := if b = 1 then inp.modify 0 fun t => { t with b0 := t.b0 +ᶻ z.cbit true } else inp
      z.encCstrnts p inb (roundKey 4 (y.map z.cbyte) b) (wt b) zk.2).flatten

/-- Group a bit vector of commitments into bytes. -/
def groupBytes {m : Nat} (w : Vector Z m) : List (Byte Z) :=
  tab (m / 8) fun i => .ofFn fun j => w.getD (8 * i + j) z.z1

/-- Fig. 7.19, lines 9 and 11. -/
def allConstraints {m : Nat} (w : Vector Z m) (x y : List B8) : List Z :=
  w.toList.map (fun wi => z.A.lift (wi *ᶻ (z.cbit true +ᶻ wi)) 5) ++
    z.owfConstraints p (z.groupBytes w) x y

end ZK

/-- The environment for a party: its operations and the powers of `α₈`. -/
def mkZK {n : Nat} {Z : Type} (A : Alg (GF n) Z) : ZK n Z := ⟨A, .ofFn fun i => alpha8 n ^ i⟩

end Faest
