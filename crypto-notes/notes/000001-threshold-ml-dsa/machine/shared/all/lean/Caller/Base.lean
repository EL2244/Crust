import Caller.Sizes
import Fips.Keccak
import Standards.Rfc2104
import Lang.Trace
/-! The tests of the calling program: strings, hashes, files, keys and clocks, and what it means that an entry answers. -/
namespace Threshold.Caller
open Lang

/-- n bytes from place o on; a number in n bytes, low byte first, and back. -/
def cut (b : Bytes) (o n : Nat) : Bytes := (b.drop o).take n
def le (n x : Nat) : Bytes := (List.range n).map (x / 256 ^ · % 256)
def num (b : Bytes) : Nat := b.foldr (fun x r => x + 256 * r) 0
/-- Text, decimal numbers, lower-case hexadecimal, and parts joined by a separator. -/
def str (s : String) : Bytes := s.toList.map Char.toNat
def dec (x : Nat) : Bytes := (Nat.toDigits 10 x).map Char.toNat
def hex (b : Bytes) : Bytes := b.flatMap fun x => [x / 16, x % 16].map fun d => if d < 10 then 48 + d else 87 + d
def join (sep : String) (l : List Bytes) : Bytes := (str sep).intercalate l

section
open Standards OnLists _root_.Keccak
/-- SHA3-512, 64 bytes of SHAKE256 and HMAC-SHA3-512, from note 000014. -/
@[irreducible] def sha3 (M : List Nat) : List Nat := nats (bytesOfBitsLsb (n := 64) (Fips202.SHA3_512 (bits M))).toList
@[irreducible] def digest (M : List Nat) : List Nat := nats (bytesOfBitsLsb (n := 64) (Fips202.SHAKE256 (bits M) 512)).toList
@[irreducible] def hmac (K M : List Nat) : List Nat :=
  nats (Rfc2104.HMAC (Fips202.SHA3_512.bytes (137 + K.length + M.length) (by simp only [Fips202.SHA3_512.B]; omega)) (bytes K) (bytes M)
    (by simp only [Fips202.SHA3_512.B, bytes, List.length_map]; omega)).toList
end

/-- A hash that covers the mark. A file ends with SHA3-512 of all bytes before; with a mark this is hashed again. -/
def marked (mark h : Bytes) : Bytes := sha3 (mark ++ h)
def closing (mark : Option Bytes) (b : Bytes) : Bytes := mark.elim id marked (sha3 b)
/-- The n bytes of a whole file. -/
def opened (mark : Option Bytes) (n : Nat) (file : Bytes) : Option Bytes :=
  if file.length = n + 64 ∧ file.drop n = closing mark (file.take n) then some (file.take n) else none
/-- What turns public of a secret file: whether it is whole, and then the listed parts. -/
def shows (mark : Option Bytes) (n : Nat) (file : Bytes) (parts : List (Nat × Nat)) : List Bytes :=
  if file.length ≠ n + 64 then [] else match opened mark n file with
  | some b => [1] :: parts.map fun p => cut b p.1 p.2
  | none => [[0]]
/-- A file on the sheet: 8 bytes, which are 0 if it is missing and else its length plus 1, and room for max bytes. -/
def file (pub : Bytes) (o max : Nat) : Option Bytes :=
  let n := num (cut pub o 8)
  if n = 0 then none else some (if n - 1 ≤ max then cut pub (o + 8) (n - 1) else [])

/-- Coefficient j of an encapsulation key. A key passes the modulus check of FIPS 203 (section 7.2), and no block of 32 coefficients is zero. -/
def coeff (ek : Bytes) (j : Nat) : Nat := num (cut ek (3 * (j / 2)) 3) / 4096 ^ (j % 2) % 4096
def KeyOk (ek : Bytes) : Prop :=
  ek.length = EK ∧ ∀ b < (EK - 32) / 48, (∀ j < 32, coeff ek (32 * b + j) < 3329) ∧ ∃ j < 32, coeff ek (32 * b + j) ≠ 0
def keys (b : Bytes) (n : Nat) : List Bytes := (List.range n).map fun i => cut b (EK * i) EK
/-- The hash of naming and description. -/
def word (t r : Bytes) : Bytes := sha3 (sha3 t ++ sha3 r)

/-- The secret file holds the encapsulation key, the rest of the secret, the index, the hash of the naming and the mark. -/
structure Secret where
  (ek sk : Bytes) (index : Nat) (text : Bytes)
def secret (mark f : Bytes) : Option Secret := do
  let b ← opened none (EK + SK + 65 + ML) f
  guard (b.drop (EK + SK + 65) = mark)
  pure ⟨b.take EK, cut b EK SK, b.getD (EK + SK) 0, cut b (EK + SK + 1) 64⟩
def showsSecret (f : Bytes) : List Bytes := shows none (EK + SK + 65 + ML) f [(0, EK), (EK + SK, 65 + ML)]
/-- A period is above the last one, if there is one; a number is bound to one hash. -/
def Later (last : Option Bytes) (now : Nat) : Prop := ∀ f ∈ last, ∃ b ∈ opened none 8 f, num b < now
def Bound (f : Option Bytes) (h : Bytes) : Prop := f.bind (opened none 64) = some h
/-- A process lives: born at the second b of the boot clock and at w ns of the clock of the period, which now show u and t. -/
def Young (t u life b w : Nat) : Prop :=
  life ≤ 2 ^ 30 ∧ b ≤ u ∧ u - b < life ∧ w ≤ t ∧ t - w < life * 10 ^ 9 ∧ (t - w) / 10 ^ 9 ≤ u - b + 1 + (u - b) / 1024
/-- The line on which a key run is approved: entry, both numbers, the name at the start of the task, three hashes and the mark. -/
def approval (e d other : Nat) (task own their key mark : Bytes) : Bytes :=
  join " " [str (if e = 1 then "keygen" else if e = 3 then "leave" else "join"), dec d, dec other, if e = 1 then str "-" else hex (task.take 64),
    hex own, hex their, hex key, mark] ++ [10]
/-- The line on which a sharing is tested, and its start. -/
def testLine (d : Nat) (name text : Bytes) : Bytes := join " " [str "test of sharing", dec d, hex name, hex text] ++ [10]
def IsTest (M : Bytes) : Prop := str "test of sharing" <+: M
def indices (l : List Nat) : Bytes := join "," (l.map dec)

/-- The strings of a call. pub is the sheet, which the calling program fills and the entries only read. -/
structure Args where
  (pub inp msg priv coins : Bytes)
def Args.Ok (x : Args) : Prop := ∀ b ∈ [x.pub, x.inp, x.msg, x.priv, x.coins], b.length < 2 ^ 32 ∧ ∀ v ∈ b, v < 256
/-- On all strings, p reveals a first part of the list may x, leaves the sheet as it is and replies once: with the two parts that f names,
or, if f names none, with one byte of 16 or more, which selects a line for the log. It does not fault. -/
def Answers (p : Proc) (may : Args → List Bytes) (f : Args → Option (Bytes × Bytes)) : Prop :=
  ∀ O x, x.Ok → ∃ shown out sec, shown <+: may x ∧
    marks O p [x.pub, [], x.inp, x.msg, x.priv, x.coins] = shown.map .reveal ++ [.commit (x.pub, []), .reply out sec] ∧
    match f x with
    | some r => (out, sec) = r
    | none => sec = [] ∧ ∃ c ≥ 16, out = [c]

/-! The entries that all programs share. The mark is at the start of the sheet. -/
open Classical
def mark (x : Args) : Bytes := x.pub.take ML
/-- SHA3-512 of public and of secret strings. -/
def hashes (x : Args) : Option (Bytes × Bytes) := some (sha3 (x.inp ++ x.msg), sha3 (x.priv ++ x.coins))
/-- The closing hash of priv, with the mark if inp is 1, and whether coins holds it. -/
def ending (x : Args) : Option (Bytes × Bytes) := do
  guard (ML ≤ x.pub.length ∧ x.inp ∈ [[0], [1]])
  let h := closing (if x.inp = [1] then some (mark x) else none) x.priv
  pure ([bit (x.coins = h)], h)
def endingShows (x : Args) : List Bytes := (ending x).elim [] fun r => [r.1]
/-- The public parts of a whole secret with this mark. -/
def place (x : Args) : Option (Bytes × Bytes) := do
  guard (ML ≤ x.pub.length)
  let s ← secret (mark x) x.priv
  pure (1 :: s.ek ++ s.index :: s.text, [])
/-- msg is a list of at most 128 valid keys. -/
noncomputable def valid (x : Args) : Option (Bytes × Bytes) := do
  guard (∃ n ≤ 128, x.msg.length = EK * n ∧ ∀ k ∈ keys x.msg n, KeyOk k)
  pure ([1], [])
/-- inp holds the five numbers of Young. -/
noncomputable def young (x : Args) : Option (Bytes × Bytes) := do
  let n (i : Nat) := num (cut x.inp (8 * i) 8)
  guard (x.inp.length = 40 ∧ Young (n 0) (n 1) (n 2) (n 3) (n 4))
  pure ([1], [])

end Threshold.Caller
