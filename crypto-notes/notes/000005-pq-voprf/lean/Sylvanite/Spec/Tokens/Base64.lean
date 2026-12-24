import Meta.Num
import Sylvanite.Spec.Tokens.Wire
/-! Padded base64url (RFC 4648 section 5), decimal and hexadecimal text, and the MAC of the token layer. -/
namespace Sylvanite.Tok

/-- The character for `x` modulo 64. -/
def b64Digit (x : ℕ) : Byte :=
  (ascii "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_")[x % 64]!

/-- The four characters for three bytes. -/
def b64Group (a b c : Byte) : Bytes :=
  let x := a.toNat * 2 ^ 16 + b.toNat * 2 ^ 8 + c.toNat
  [b64Digit (x / 2 ^ 18), b64Digit (x / 2 ^ 12), b64Digit (x / 2 ^ 6), b64Digit x]

/-- 61 is the character `=`. -/
def b64 : Bytes → Bytes
  | a :: b :: c :: r => b64Group a b c ++ b64 r
  | [a, b] => (b64Group a b 0).take 3 ++ [61]
  | [a] => (b64Group a 0 0).take 2 ++ [61, 61]
  | [] => []

/-- Decimal digits without leading zeros. -/
def decimal (x : ℕ) : Bytes :=
  if x = 0 then [48] else (Nat.digits 10 x).reverse.map fun d => BitVec.ofNat 8 (48 + d)

/-- The value of a non-empty string of decimal digits, if it is below `2 ^ 64`. -/
def parseDecimal (s : Bytes) : Option ℕ :=
  let x := s.foldl (fun x c => 10 * x + (c.toNat - 48)) 0
  if s ≠ [] ∧ (∀ c ∈ s, 48 ≤ c.toNat ∧ c.toNat ≤ 57) ∧ x < 2 ^ 64 then some x else none

/-- Lower-case hexadecimal digits. -/
def hex (b : Bytes) : Bytes :=
  b.flatMap fun x => [(ascii "0123456789abcdef")[x.toNat / 16]!, (ascii "0123456789abcdef")[x.toNat % 16]!]

/-- ASCII letters in lower case. -/
def lower (s : Bytes) : Bytes := s.map fun c => if 65 ≤ c.toNat ∧ c.toNat ≤ 90 then c + 32 else c

/-- The first digest of SHAKE256 of eight zero bytes, the key and the message. -/
def mac (key m : Bytes) : Bytes := Fips202.shake256 (List.replicate 8 0 ++ key ++ m) num(digestBytes)

/-- The same over any function `O` from strings to blocks. -/
def macWith (O : Bytes → Block) (key m : Bytes) : Bytes :=
  (Hash.bytes (List.ofFn (O (List.replicate 8 0 ++ key ++ m)))).take num(digestBytes)

end Sylvanite.Tok
