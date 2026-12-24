import Aggregate.Statement.Faithful
import Aggregate.Statement.Inner
import Aggregate.Statement.Module
import Aggregate.Statement.Tabled
import Refine.Digest.Proof.Bytes

/-!
# The bounds on aggregates, with the crate's calls in the reductions

The bounds on aggregates hold for any digest scheme that binds and hides (Aggregate.Statement). Here the scheme is made
of the crate's calls. The forger against ML-DSA-65 and the challenger of the inner game draw, plant, sum and decode with
the code. They set the mark by the model's shift, which Marks equates with the code's mark. The game itself and the
reductions to Module-LWE call no trapdoor or decoder. They call the code only for addresses and for the verifier's tests in codeShown.

The table holds the bytes of each address's stream, drawn uniformly. This takes SHA-512 as a random oracle, which
matrix.stream calls on distinct inputs (Streams, Frames). The Module-LWE instance is that of Digest.Hiding: rank 16 over
ℤ_P[X]/(X^256 + 1) with P near 2^46, secrets from CBD_1, errors from CBD_6, and two samples for each address under one
secret, so 2^65 samples for addresses of 8 bytes. The forger draws the whole table of 2^64 streams. Statement.OnDemand has
the bounds with streams and samples on demand.
-/

noncomputable section
namespace Refine.Digest

open Aeneas Aeneas.Std aggregate_digest _root_.Digest Common Classical
open Aggregate (DigestScheme Form ProofSystem Closed Shown Signed moduleDigest mldsa65 mlwe)
open Aggregate.Form (Hashes advantage tester forger inner player)

/-- The value that a call returns, or d if the call panics, overflows or does not end. -/
def okOr {α : Type} (r : Result α) (d : α) : α := by
  classical exact if h : ∃ x, r = .ok x then h.choose else d
/-- A list as a slice. It fails unless the length fits. -/
def slice {α : Type} (l : List α) : Result (Slice α) :=
  if h : l.length ≤ Usize.max then .ok (.from l h) else .fail .panic

abbrev StreamBytes := Fin 57936 → Fin 256
/-- The bytes of a stream, read as its draws, and back. -/
def streamDraws : StreamBytes ≃ Stream where
  toFun b := draws (bytesOf b)
  invFun x i := .ofNat _ ((x (.ofNat _ (i / 6))).val / 256 ^ (i.val % 6))
  left_inv := bytes_of_draws
  right_inv := draws_of_bytes

variable {Addr : Type}

/-- A table of bytes, read as a table of draws. -/
def tableOf (T : Addr → StreamBytes) : Addr → Stream := fun α => streamDraws (T α)

/-- The matrices that matrix_of reads at the addresses in s. It fails if an address has none. -/
def matricesAt (T : Addr → StreamBytes) (s : Finset Addr) : Result (Slice matrix.KeyMatrix) := do
  let ms ← s.toList.mapM fun α => do
    let m ← matrix.matrix_of (bytesOf (T α))
    match m with
    | some m => .ok m
    | none => .fail .panic
  slice ms

/-- The trapdoor that from_coins draws. -/
def keyOf (c : Fin 2048 → Fin 256) : trapdoor.Trapdoor :=
  okOr (trapdoor.Trapdoor.from_coins (bytesOf c)) ⟨.repeat _ (.repeat _ 0#u64)⟩
/-- The coins for one address: a stream and the coins of encrypt. -/
abbrev AddressCoins := StreamBytes × (Fin 1536 → Fin 256)
/-- The stream that a security proof programs at one address: matrix_of reads the matrix, encrypt replaces its lower
block, and plant writes it back. A stream with no matrix stays. -/
def programmed (k : trapdoor.Trapdoor) (marked : Bool) (z : AddressCoins) : StreamBytes :=
  let y := okOr (do
    let m ← matrix.matrix_of (bytesOf z.1)
    match m with
    | some m => do
      let m' ← trapdoor.Trapdoor.encrypt k m (bytesOf z.2) marked
      matrix.plant (bytesOf z.1) m'
    | none => .ok (bytesOf z.1)) (.repeat _ 0#u8)
  fun i => Rust.byte y.val[i.val]!

/-- The digest scheme made of the crate's calls. The decoder tries extract at each index, which costs up to 2^24 calls of
fits at 4,096 addresses, and gives digits out of range if none passes. -/
def codeDigest (Addr : Type) [Fintype Addr] : DigestScheme Addr where
  Entry := StreamBytes
  Value := digest.Digest
  Digits := RustDigits
  Trapdoor := trapdoor.Trapdoor
  limit := 4096
  Opens T s d X := (do
    let ms ← matricesAt T s
    let xs ← slice (s.toList.map X)
    digest.is_opening ms xs d) = .ok true
  world := do
    let c ← unif (Fin 2048 → Fin 256)
    let z ← unif (Addr → AddressCoins)
    pure (keyOf c, fun α => programmed (keyOf c) false (z α))
  shift α := (Equiv.piCongrRight fun _ => streamDraws).symm.permCongr ((moduleDigest Addr).shift α)
  decode k T s d := ((List.range s.card).findSome? fun j => okOr (do
    let ms ← matricesAt T s
    trapdoor.Trapdoor.extract k ms ⟨.ofNat _ j⟩ d) none).getD (.repeat _ (.repeat _ 65535#u16))
/-- The advantages of the model's two reductions to Module-LWE, for a test on tables of bytes. -/
def mlweOnBytes [Fintype Addr] (test : (Addr → StreamBytes) → Closed Prop) : ℝ :=
  mlwe fun T => test fun α => streamDraws.symm (T α)

/-- The signature that the code's unpack gives, or the empty string. -/
def unpacked (pk M : Bytes) (x : RustDigits) : Bytes :=
  ((okOr (do let pk ← slice (Rust.unbytes pk); let M ← slice (Rust.unbytes M); digits.unpack pk M x) none).map fun s => Rust.bytes s.val).getD []
/-- The address that the code gives a key. -/
def addressOf (pk : Bytes) : Fin 8 → Fin 256 :=
  Rust.fixed 8 (okOr (do let pk ← slice (Rust.unbytes pk); matrix.address pk) (.repeat _ 0#u8)).val
/-- One proof that shows the digest, as shownForm in the model, on the crate's values. The verifier refuses more than
4,096 pairs, two keys with one address, an address with no matrix and a key that mldsa does not expand. These tests are
the caller's duty, and no function of the crate makes them. -/
def codeShown (b : Fips204.Bound) (S : ProofSystem Shown) : Form (mldsa65 Fips204.real b) (codeDigest (Fin 8 → Fin 256)) :=
  let pairs (l : List (Slice U8 × Slice U8)) := l.map fun e => (Rust.bytes e.1.val, Rust.bytes e.2.val)
  { Stmt := Shown
    Sub := List (Slice U8 × Slice U8) × digest.Digest
    List' := Empty
    Salt := Unit
    proof := S
    hashed _ := False
    admitted T _ o := o.1.length ≤ 4096 ∧ ((pairs o.1).map fun e => addressOf e.1).Nodup ∧ ∀ e ∈ o.1,
      (∃ m, matrix.matrix_of (bytesOf (T (addressOf (Rust.bytes e.1.val)))) = .ok (some m)) ∧
      ∃ key, mldsa.verify.PublicKey.expand .MlDsa65 e.1 = .ok (some key)
    stmt T _ o := ((pairs o.1).map fun e => (e.1, e.2, Aggregate.matrices (tableOf T) (addressOf e.1)), ofWords (words o.2))
    asserts o := pairs o.1
    place _ e := addressOf e.1
    cover o _ := ((pairs o.1).map fun e => addressOf e.1).toFinset
    digest o _ _ := o.2
    unpack := unpacked }

/-- Distinct pairs of an address and a block number give distinct inputs to SHA-512. A stream has 906 blocks. -/
def Frames : Prop := ∀ (a a' : Bytes) j j', a.length = 8 → a'.length = 8 → j < 906 → j' < 906 →
  frame a j = frame a' j' → a = a' ∧ j = j'

variable (Addr) [Fintype Addr]

/-- Over at most 4,096 addresses, matrix_of and is_opening accept exactly the model's openings. -/
def Tests : Prop := ∀ T s d X, s.card ≤ 4096 → ((codeDigest Addr).Opens T s d X ↔
  (moduleDigest Addr).Opens (tableOf T) s (ofWords (words d)) fun α => digits (X α))
/-- Shifting the world's table at α gives the table that the code makes with the key at α marked. -/
def Marks : Prop := ∀ c (z : Addr → AddressCoins) α,
  (codeDigest Addr).shift α (fun β => programmed (keyOf c) false (z β)) = fun β => programmed (keyOf c) (β = α) (z β)
/-- On a table of the world marked at α, take an opening over at most 4,096 addresses, α among them. The code's decoder
returns its digits at α. -/
def Binds : Prop := (codeDigest Addr).Binds ⊤
/-- A test that tells the code's planted table from a uniform one breaks Module-LWE. -/
def Hides : Prop := ∀ test, (codeDigest Addr).gap test ≤ mlweOnBytes test

variable (X : Fips204.Xof) (b : Fips204.Bound) (U n : ℕ) (ε : ℕ → ℝ)

/-- **One proof that shows the digest.** If the relation gives digits that open the digest to valid signatures, then
the proof's error, Module-LWE and EUF-CMA bound a forger. The error is that of soundness, or of extraction at each table.
Forger and tester do not read the extracted witness (`Aggregate.Unread`), so an extractor that searches does no harm.
`OnDemand` has the form that pays the error once. -/
def FlatDigestBound : Prop := ∀ S (A : (codeShown b S).Adversary U),
  (∀ x w, S.rel x w → ∃ digits, Signed Fips204.real b x digits) →
  S.Sound ε ∨ (∀ T s, ((codeShown b S).at T s).Extracts ε) → Hashes A n →
  let aim (u : Fin U) (pk : Fin U → Bytes) := addressOf (pk u)
  advantage A.machine ≤ U * ε n + ∑ u, (mlweOnBytes (tester A.machine (aim u) (· = u) ⊤) +
    (mldsa65 Fips204.real b).euf .closed (forger A.machine (aim u) (· = u) u))
/-- **Two layers.** Extraction from the outer proof, Module-LWE, EUF-CMA and the inner game bound a forger. This bound
and the next hold for any decoder, since a wrong one only helps the player of the inner game. InnerBound rests on the
code's decoder. In all three the form is free, and the terms have content only where its fields are efficient, as with
unpacked and addressOf. -/
def TwoLayerBound : Prop :=
  ∀ (addr : Bytes → Addr) (F : Form (mldsa65 X b) (codeDigest Addr)) (A : F.Adversary U),
  (∀ o e, F.place o e = addr e.1) → F.proof.Extracts ε → Hashes A n →
  let aim (u : Fin U) (pk : Fin U → Bytes) := addr (pk u)
  advantage A.machine ≤ ε n + ∑ u, (mlweOnBytes (tester A.machine (aim u) (· = u) F.proof.rel) +
    (mldsa65 X b).euf .closed (forger A.machine (aim u) (· = u) u) + inner (player A.machine (aim u) (· = u)))
/-- **Two layers, keys not registered.** Here Addr is the set of positions in an inner proof. -/
def ByPositionBound : Prop :=
  ∀ (F : Form (mldsa65 X b) (codeDigest Addr)) (A : F.Adversary U), F.proof.Extracts ε → Hashes A n →
  advantage A.machine ≤ ε n + ∑ α, (mlweOnBytes (tester A.machine (fun _ => α) ⊤ F.proof.rel) +
    ∑ u, (mldsa65 X b).euf .closed (forger A.machine (fun _ => α) ⊤ u) + inner (player A.machine (fun _ => α) ⊤))
/-- **The inner game.** No player wins it for a faithful form. For a faithful pair of layers, a winner breaks the
soundness of the inner proofs, finds a collision of the inner hash or breaks the fold. -/
def InnerBound : Prop := ∀ F : Form (mldsa65 X b) (codeDigest Addr),
  (F.Faithful → ∀ Z : F.Player (Option F.Candidate), inner Z = 0) ∧
  ∀ (L : F.Layers) Z, L.Faithful → inner Z ≤ L.unsound (Z.map fun _ _ => L.below) +
    (Z.wins (fun h y => y.Passes h ∧ L.Collides (L.clash h.public y)) +
      Z.wins fun h y => y.Passes h ∧ L.Misfolds (L.fold h.public y))

/-- All claims of this file. -/
def Games : Prop := Frames ∧ (∀ b U n ε, FlatDigestBound b U n ε) ∧ ∀ (Addr : Type) [Fintype Addr],
  Tests Addr ∧ Marks Addr ∧ Binds Addr ∧ Hides Addr ∧ ∀ X b, InnerBound Addr X b ∧
    ∀ U n ε, TwoLayerBound Addr X b U n ε ∧ ByPositionBound Addr X b U n ε

end Refine.Digest
