import NistP.Protocol.EncodingExec
import NistP.Protocol.Keccak

/-!
# A Schnorr signature in the manner of EdDSA, executable

A deterministic Schnorr signature with key prefixing, on a curve of prime order, with compressed
points, after EdDSA (Bernstein, Duif, Lange, Schwabe, Yang, ePrint 2011/368; Bernstein, Josefsson,
Lange, Schwabe, Yang, ePrint 2015/677). It is no standard; it serves as an example of a scheme whose
verification knows the whole point `R`, so that half-size scalars and batches apply. `L` is the
length of a number in bytes, `M` the message and `m` the number of signatures of a batch.

    H(role, ctx, data, len) = XOF(|label| || label || role || |ctx| || ctx || data), len bytes
    scalar(h) = int(h) mod n for L + 32 bytes h;   nz(x) = 1 if x = 0, else x
    key:     e = H(0, "", seed, 2L + 32), a = nz(scalar(e[0 .. L + 32])), prefix = the rest,
             pk = enc(a G)
    sign:    r = nz(scalar(H(1, ctx, prefix || pk || M))), R = enc(r G),
             c = scalar(H(2, ctx, R || pk || M)), s = r + c a mod n, sig = R || s
    verify:  s < n, pk decodes to A, and enc(s G - c A) = R
    batch:   t = H(3, "", rnd || be8(m) || pk_0 || sig_0 || c_0 || ..., 16 m),
             w_i = (int(t[16 i .. 16 i + 16]) | 1) 2^(130 (i mod 4)),
             (sum w_i s_i) G = sum w_i R_i + sum (w_i c_i) A_i

The scheme fixes lengths that are free here: the seed has `L` bytes, `rnd` has 32 and `ctx` at most
255. For a longer `ctx` the functions below are defined, with a length byte that wraps around, but
the scheme is not, and the separation of contexts is lost. In the definitions `m` names a message.

This file needs no library beyond Lean's core; `NistP.Protocol.Schnorr` has the theorems.
-/
namespace NistP.Exec.Schnorr

/-- The hash function with outputs of any length, the label that separates this use of it, and, for
batches, the power of two by which the weight of signature `i` is multiplied. -/
structure Suite where
  label : Bytes
  xof : Bytes → Nat → Bytes
  shift : Nat → Nat

variable (c : Params) (S : Suite)

/-- The string that is hashed; `ctx` has at most 255 bytes. -/
def hashInput (role : UInt8) (ctx data : Bytes) : Bytes :=
  UInt8.ofNat S.label.length :: (S.label ++ role :: UInt8.ofNat ctx.length :: (ctx ++ data))

def hash (role : UInt8) (ctx data : Bytes) (len : Nat) : Bytes := S.xof (hashInput S role ctx data) len

/-- The length of a hash value that is reduced to a scalar. -/
def wide : Nat := c.bytes + 32

def scalar (h : Bytes) : Nat := beNat h % c.n

/-- Zero is taken as one. -/
def nz (x : Nat) : Nat := if x = 0 then 1 else x

def expand (seed : Bytes) : Bytes := hash S 0 [] seed (wide c + c.bytes)

def secretScalar (seed : Bytes) : Nat := nz (scalar c ((expand c S seed).take (wide c)))

def noncePrefix (seed : Bytes) : Bytes := (expand c S seed).drop (wide c)

def publicKey (seed : Bytes) : Bytes := encodeC c (c.mul (secretScalar c S seed) c.g)

def nonce (seed pk ctx m : Bytes) : Nat :=
  nz (scalar c (hash S 1 ctx (noncePrefix c S seed ++ pk ++ m) (wide c)))

def challenge (R pk ctx m : Bytes) : Nat := scalar c (hash S 2 ctx (R ++ pk ++ m) (wide c))

/-- The signature; `pk` must be the public key of the seed. -/
def sign (seed pk ctx m : Bytes) : Bytes :=
  let r := nonce c S seed pk ctx m
  let R := encodeC c (c.mul r c.g)
  R ++ beBytes c.bytes ((r + challenge c S R pk ctx m * secretScalar c S seed) % c.n)

/-- Verification that does not decode `R`: it encodes `s G - c A` and compares bytes. -/
def verify (pk ctx m sig : Bytes) : Bool :=
  let R := sig.take (c.bytes + 1)
  let s := beNat (sig.drop (c.bytes + 1))
  sig.length == 2 * c.bytes + 1 && s < c.n &&
    match decodeC c pk with
    | none => false
    | some A =>
      match c.add (c.mul s c.g) (c.neg (c.mul (challenge c S R pk ctx m) (some A))) with
      | none => false
      | some Q => encodeC c (some Q) == R

/-- What a verification equation `s G = R + c A` is made of. -/
structure Statement where
  s : Nat
  c : Nat
  A : Nat × Nat
  R : Nat × Nat

/-- The statement of a key, a message and a signature; `none` if a length or `s` is out of range or
a point does not decode. -/
def parse (pk ctx m sig : Bytes) : Option Statement :=
  let R := sig.take (c.bytes + 1)
  let s := beNat (sig.drop (c.bytes + 1))
  if sig.length = 2 * c.bytes + 1 ∧ s < c.n then
    match decodeC c pk, decodeC c R with
    | some A, some R' => some ⟨s, challenge c S R pk ctx m, A, R'⟩
    | _, _ => none
  else none

/-- Verification that decodes `R` and compares points. -/
def verifyDecoded (pk ctx m sig : Bytes) : Bool :=
  match parse c S pk ctx m sig with
  | none => false
  | some t => c.mul t.s c.g == c.add (some t.R) (c.mul t.c (some t.A))

/-! ## Batches -/

/-- A key, a message and a signature. -/
structure Item where
  pk : Bytes
  m : Bytes
  sig : Bytes

def parseAll (ctx : Bytes) : List Item → Option (List Statement)
  | [] => some []
  | i :: is =>
    match parse c S i.pk ctx i.m i.sig, parseAll ctx is with
    | some t, some ts => some (t :: ts)
    | _, _ => none

/-- The batch equation `(sum z s) G = sum (z R + (z c) A)` for given weights `z`. -/
def batchEquation (zs : List Nat) (ts : List Statement) : Bool :=
  let l := zs.zip ts
  c.mul ((l.map fun x => x.1 * x.2.s).sum % c.n) c.g ==
    l.foldr (fun x acc =>
      c.add (c.add (c.mul x.1 (some x.2.R)) (c.mul (x.1 * x.2.c % c.n) (some x.2.A))) acc) none

/-- The weight of signature `i` from the 128-bit number `z`: made odd, and shifted so that the weights
of neighbouring signatures take different parts of the scalar's length. -/
def weight (i z : Nat) : Nat := (z ||| 1) * 2 ^ S.shift i

/-- The weights, from fresh random bytes `rnd` and all that is verified. -/
def weights (rnd : Bytes) (items : List Item) (ts : List Statement) : List Nat :=
  let data := (items.zip ts).flatMap fun x => x.1.pk ++ x.1.sig ++ beBytes c.bytes x.2.c
  let u := hash S 3 [] (rnd ++ beBytes 8 items.length ++ data) (16 * items.length)
  (Hash.pieces 16 items.length u).mapIdx fun i w => weight S i (beNat w)

def verifyBatch (rnd ctx : Bytes) (items : List Item) : Bool :=
  match parseAll c S ctx items with
  | none => false
  | some ts => batchEquation c (weights c S rnd items ts) ts

/-! ## Instance -/

def suite521 : Suite :=
  ⟨Hash.ascii "FASTP-SCHNORR-P521-SHAKE256", Hash.shake256, fun i => 130 * (i % 4)⟩

end NistP.Exec.Schnorr
