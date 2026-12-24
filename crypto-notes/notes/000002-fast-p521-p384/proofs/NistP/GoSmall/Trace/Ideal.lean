import NistP.GoSmall.Trace.Meaning
import NistP.GoSmall.Math.Ecdsa
import NistP.GoSmall.Math.Nonce
import NistP.GoSmall.Words.Spec
import NistP.Protocol.Der
/-!
# What the functions on data give (part of the statements)

A number is described by itself, bytes by 2, their count and their values, a table by 0 (public) or 1 (secret), its length in words and the
coordinates x, 2y of its entries, a hash state by 3, 3 and the bytes that it has been given, byte j of a saved state by 4, j and these bytes, but for the bytes of its chaining value; the empty list says nothing.  `R` is the number by which `modulus.mul` divides, `Q` the public key.
-/
namespace NistP.GoSmall.Trace
open Classical

def bytes (b : Bytes) : List ℕ := 2 :: b.length :: b.map (·.toNat)
def unbytes (d : List ℕ) : Bytes := (d.drop 2).map .ofNat
def tableOf {p : ℕ} (secret len : ℕ) (t : List (ZMod p × ZMod p)) : List ℕ := secret :: len :: t.flatMap fun q => [q.1.val, q.2.val]

variable (C : Curve) (R : C.S) (Q : C.Point)

/-- The verdict on a digest and a signature of the right length. -/
def Valid (digest sig : Bytes) : Prop :=
  beNat (sig.take C.bytes) < C.n ∧ beNat (sig.drop C.bytes) < C.n ∧
    C.EcdsaValid Q (Exec.bits2int C.toParams digest : ℕ) (beNat (sig.take C.bytes) : ℕ) (beNat (sig.drop C.bytes) : ℕ)

def hashSize : ℕ := if C.bits = 384 then 48 else 64

/-- Byte j of the state saved after the bytes m: 4 to 67 are the chaining value after the whole blocks of m. -/
def savedByte (m : List ℕ) (j : ℕ) : List ℕ :=
  open Hash Hash.Sha512 in
  if 4 ≤ j ∧ j < 68 then [(((pieces 128 (m.length / 128) (m.map .ofNat)).foldl compress (if C.bits = 384 then iv384 else iv512)).bytes.getD (j - 4) 0).toNat] else 4 :: j :: m

def single (l : List (List ℕ)) : Bytes := l.map fun b => .ofNat (b.headD 0)
/-- n bytes, of which y are the first and the others zero, and the length of y. -/
def filled (n : ℕ) (y : Bytes) : List (List ℕ) := (y ++ zeros (n - y.length)).map ([·.toNat]) ++ [[y.length]]

noncomputable def gives : String → List (List ℕ) → List (List ℕ)
  | "set", [a] => [a]
  | "table", l => [l.flatten]
  | "len", [b] => [[(unbytes b).length]]
  | "byte", [b, [i]] => [[b.getD (2 + i) 0]]
  | "cut", [b, [i], [j]] => [bytes (((unbytes b).take j).drop i)]
  | "bytes", _ :: l => [bytes (single l)]
  | "readDER", l => filled (2 * C.bytes) (Der.raw C.bytes (unbytes (l.getLastD [])))
  | "writeDER", l => let x := single (l.drop (2 * C.bytes + 11)); filled (2 * C.bytes + 9) (Der.signature (beNat (x.take C.bytes)) (beNat (x.drop C.bytes)))
  | "==", [[a], [b]] => [[if a = b then 1 else 0]]
  | "!=", [[a], [b]] => [[if a = b then 0 else 1]]
  | "&", [[a], [b]] => [[a &&& b]]
  | "|", [[a], [b]] => [[a ||| b]]
  | "words.setBytes", [b] => [[beNat (unbytes b)]]
  | "words.setBytes", _ :: a :: l => [[beNat ((a :: l).map fun b => .ofNat (b.headD 0))]]
  | "words.fillBytes", [[v], [k]] => (beBytes k v).map ([·.toNat])
  | "words.add", [[a], [b]] => [[(a + b) % 2 ^ 576]]
  | "words.sub", [[a], [b]] => [[(a + 2 ^ 576 - b) % 2 ^ 576], [if a < b then 1 else 0]]
  | "words.halve", [[a], [m]] => [[(a + if a % 2 = 1 then m else 0) % 2 ^ 576 / 2]]
  | "limbs.setWords", [[a]] => [[Words.veiled a]]
  | "words.setLimbs", [[l]] => [[Function.invFunOn Words.veiled (Set.Iio (2 ^ 540)) l]]
  | "word", [[a], [i]] => [[a / 2 ^ (64 * i) % 2 ^ 64]]
  | "words.isZero", [[a]] => [[if a = 0 then 1 else 0]]
  | "modulus.inRange", [[m], [a]] => [[if 0 < a ∧ a < m then 1 else 0]]
  | "modulus.reduce", [[m], [a]] => [[a % m]]
  | "modulus.mul", [_, [a], [b]] => [[((a : C.S) * b / R).val]]
  | "modulus.inverse", [[m], [a], _] => [[if m = C.n then (R / 2 / (a : C.S)).val else ((a : C.F)⁻¹).val]]
  | "curve.leftmost", [b] => [[Exec.bits2int C.toParams (unbytes b)]]
  | "curve.leftmost", _ :: a :: l => [[Exec.bits2int C.toParams ((a :: l).map fun b => .ofNat (b.headD 0))]]
  | "^", [[a], [b]] => [[a ^^^ b]]
  | "hashReset", _ => [[3, 3]]
  | "hashWrite", z :: _ :: l => [z ++ l.map (·.headD 0)]
  | "hashSave", [_, z] => (List.range 204).map (savedByte C (z.drop 2))
  | "hashLoad", _ :: a :: _ => [3 :: 3 :: a.drop 2]
  | "shape.digits", [[c], [t], [k], [len], [u], [m], [z]] => (List.range len).map fun j => [SmallBase.Shape.mark ⟨c, t, k, 0, 0⟩ u m j + 2 ^ 15 * z]
  | "pick.x", [t, [d]] => [[t.getD (2 + 2 * (d / 2)) 0]]
  | "pick.n", [t, [d]] => [[((if d % 2 = 1 then -1 else 1) * (t.getD (3 + 2 * (d / 2)) 0 : C.F)).val]]
  | "scan.n", [t, [d]] => [[((if d % 2 = 1 then -1 else 1) * (t.getD (3 + 2 * (d % 2 ^ 15 / 2)) 0 : C.F)).val]]
  | "three.x", [t, [d]] | "scan.x", [t, [d]] => [[t.getD (2 + 2 * (d % 2 ^ 15 / 2)) 0]]
  | "three.y", [t, [d]] => [[t.getD (3 + 2 * (d % 2 ^ 15 / 2)) 0]]
  | "at.x", [t, [i]] => [[t.getD (2 + 2 * i) 0]]
  | "at.y", [t, [i]] => [[t.getD (3 + 2 * i) 0]]
  | "sign", [[mask]] => [[if mask = 0 then 1 else C.p - 1]]
  | ">>", [[a], [b]] => [[a >>> b]]
  | "<<", [[a], [b]] => [[a <<< b % 2 ^ 64]]
  | "uint64", [a] => [a]
  | "uint8", [[a]] => [[a % 256]]
  | "-uint64", [[a]] => [[(2 ^ 64 - a) % 2 ^ 64]]
  | "PublicKey.standardVerify", [_, a, b] => [[if Valid C Q (unbytes a) (unbytes b) then 1 else 0]]
  | _, _ => []

def asks (s : Sums) : String → List (List ℕ) → Prop
  | "set", [[a]] => a < C.p
  | "length", [t, [n]] => t[1]? = some n
  | "len", [b] => b.head? = some 2
  | "byte", [b, [i]] => b.head? = some 2 ∧ i < (unbytes b).length
  | "cut", [b, [i], [j]] => b.head? = some 2 ∧ i ≤ j ∧ j ≤ (unbytes b).length
  | "bytes", k :: l => k = [l.length] ∧ ∀ b ∈ l, ∃ n < 256, b = [n]
  | "readDER", l => (l.getLastD []).head? = some 2
  | "writeDER", l => ∀ b ∈ l.drop (2 * C.bytes + 11), ∃ n < 256, b = [n]
  | "words.setBytes", [b] => b.head? = some 2 ∧ (unbytes b).length = C.bytes
  | "words.setBytes", k :: a :: l => k = [(a :: l).length] ∧ (a :: l).length ∈ [33, C.bytes] ∧ ∀ b ∈ a :: l, ∃ n < 256, b = [n]
  | "words.fillBytes", [[v], [k]] => v < 256 ^ k
  | "words.setLimbs", [[l]] => ∃ a < 2 ^ 540, l = Words.veiled a
  | "word", [[_], [i]] => i < 9
  | "modulus.reduce", [[m], [a]] => a < 2 * m
  | "modulus.mul", [[m], [a], [b]] => m = C.n ∧ a < m ∧ b < m
  | "modulus.inverse", [[m], [a], _] => (m = C.n ∨ m = C.p) ∧ a < m
  | "pick.x", [t, [d]] | "pick.n", [t, [d]] => t.head? = some 0 ∧ 3 + 2 * (d / 2) < t.length
  | "scan.x", [t, [d]] | "scan.n", [t, [d]] | "three.x", [t, [d]] | "three.y", [t, [d]] => t.head? = some 1 ∧ 3 + 2 * (d % 2 ^ 15 / 2) < t.length
  | "at.x", [t, [i]] | "at.y", [t, [i]] => t.head? = some 1 ∧ 3 + 2 * i < t.length
  | "sign", [[mask]] => mask = 0 ∨ mask = 2 ^ 64 - 1
  | "curve.leftmost", [b] => b.head? = some 2 ∧ 1 ≤ (unbytes b).length ∧ (unbytes b).length ≤ 128
  | "curve.leftmost", k :: a :: l => k = [C.bytes] ∧ (a :: l).length = C.bytes ∧ ∀ b ∈ a :: l, ∃ n < 256, b = [n]
  | "^", [[a], [b]] => a < 256 ∧ b < 256
  | "hashWrite", z :: k :: l => z.take 2 = [3, 3] ∧ k = [l.length] ∧ ∀ b ∈ l, ∃ n < 256, b = [n]
  | "hashSave", [k, z] => z.take 2 = [3, 3] ∧ k = [204]
  | "hashLoad", k :: l => k = [204] ∧ ∃ m, l = (List.range 204).map (savedByte C m)
  | "touch", t :: _ :: r => t.head? = some 0 ∧ ∃ e, r.getLast? = some [e] ∧ 0 < e ∧ ∀ d ∈ r.dropLast, ∃ n, d = [n] ∧ e * (n / 2 + 1) ≤ t.getD 1 0
  -- the fallback is called only if the private key is one of a few numbers that follow from digest and signature
  | "PublicKey.standardVerify", [q, a, b] => q = bytes (C.encodeU Q) ∧ a.head? = some 2 ∧ b.head? = some 2 ∧ unbytes a ≠ [] ∧ (unbytes b).length = 2 * C.bytes ∧ (beNat ((unbytes b).drop C.bytes) : C.S) ≠ 0 ∧ ∃ k₁ k₂ : ℕ,
      2 * k₁ * (beNat ((unbytes b).drop C.bytes) : C.S) = (Exec.bits2int C.toParams (unbytes a) : ℕ) ∧
      2 * k₂ * (beNat ((unbytes b).drop C.bytes) : C.S) = (beNat ((unbytes b).take C.bytes) : ℕ) ∧
      k₁ < C.n ∧ k₂ < C.n ∧ ∃ x ∈ suspects C s k₁ k₂, Q = x • C.G
  | f, _ => f ∈ ["==", "!=", "&", "|", "+", "words.add", "words.sub", "words.isZero", "modulus.inRange", ">>", "<<", "uint64", "-uint64", "uint8", "shape.digits", "hashReset", "words.halve", "limbs.setWords"]

noncomputable def ideal (s : Sums) : Ideal := ⟨gives C R Q, asks C Q s⟩

end NistP.GoSmall.Trace
