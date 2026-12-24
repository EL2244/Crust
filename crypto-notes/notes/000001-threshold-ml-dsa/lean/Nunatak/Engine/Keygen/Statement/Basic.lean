import Nunatak.Statement.Protocol
import Nunatak.Engine.Statement.Check
/-! # Key generation with no trusted party: values, oracles and messages

This file fixes the data of key generation among the three parties (specs/nunatak.md, section 7): the field of its proofs,
the values that a pair key gives, the oracles, the key encapsulation, the relations that the three proofs check and the
messages. `Statement.Party` holds what an honest party does with them, and `Statement.Game` the real and the ideal games
and the claims.

**The idea.** A coefficient uniform on `[-4, 4]` is `3x + x' - 4` for two digits `x, x'` uniform in `ℤ/3`, and each digit
is a sum of three parts modulo 3, one from each pair key. The dealer `D` knows the parts `x_A` and `x_B`, and deals the two
bits `[a = 1]` and `[a = 2]` of `a = x_A + x_B` as sums `o⁽¹⁾ + o⁽²⁾` over `ℤ/q`: `o⁽¹⁾` comes from the pair key that it
shares with `E₁`, and `o⁽²⁾` goes to `E₂`. The digit is then `(a + x_C) mod 3 = k₀ + k₁ [a = 1] + k₂ [a = 2]`, for
constants `k` that read the part `x_C` of the two signers. So each signer `E_ε` sends the other a value `d_ε`, its share of
the coefficient masked by a piece that it shares with `D`, and both signers form the third piece from `d₁` and `d₂`. Each of
`o⁽²⁾`, `d₁` and `d₂` satisfies relations of degree two between the two parties that did not send it, and a distributed
proof (`Check`) over a field that contains `ℤ/q` tests them. Last, the parties open `ρ` and `t` piece by piece.

**Pair keys and values.** Pieces and pair keys are listed by the party that lacks them: the pair key `K_p` and the piece
`p` belong to the two parties other than `p`. Under roles `(D, E₁, E₂)`, piece `A` is the one that `E₂` lacks, `B` the
one that `E₁` lacks, and `C` the one that `D` lacks. Each pair first shares a secret by ML-KEM, and its pair key is the
record of `F` under that secret at the run's name; then the pair key and the run's name give all values of the pair. Here
`F` gives one record for each key and name, and a name is of one of two families (`Name`): the name of a batch, whose
record is of any type (the values of the batches, `Statement.Basic`), and the name of a run of key generation, whose record
holds one field for each label of key generation (`KRec`). A field that a pair does not use is drawn and never read.

**Oracles.** SHA3-512 (the name `sid` of a run), `Digest`, the MAC of the keyed hashes and `Chain` are random oracles
(`Call`), which the game answers as it is asked. An answer of `Chain` holds the weights of a proof, the first 32 bytes of
its stream and a point, with the law that `Draw` and `Coin` give on a uniform stream: uniform weights, and a uniform point
among the elements that are no node.

**Modelling choices, each the model's and not the specification's.** Values travel as values of finite groups and not as
bytes, so encodings, lengths and malformed strings are left out. A record of `F` holds all values of one name, where the
design reads one stream for each label. The inputs of one oracle for different purposes are kept apart by their kind, where
the design keeps them apart by labels and lengths. The first 32 bytes of a digest, which form the salt of a signer's proof,
are one answer of 32 bytes; the first 32 bytes of the stream of the weights are drawn apart from the weights. A keyed hash of
a piece of `ρ` has the type of `ρ`. ML-KEM is taken in its form with explicit coins (`Kem`). -/
noncomputable section
namespace Nunatak.Engine.Keygen
open Classical Finset Function Common Nunatak.Protocol

/-- Strings of 32 bytes, as bits under XOR: shared secrets, pair keys, fresh strings, salts, keys of one use and keyed
hashes. -/
abbrev Str32 := Fin 256 → ZMod 2
/-- Strings of 64 bytes, as bits under XOR: the names of runs, and digests. -/
abbrev Str64 := Fin 512 → ZMod 2

/-! ## The field of the proofs -/

/-- A field for the proofs of key generation: a finite field with a map from `ℤ/q` and `2^16` distinct *nodes*. The design
takes `ℤ_q[x]/(x^11 - 2)`, whose nodes are the constants `0` to `2^16 - 1`. -/
structure FieldQ where
  (E : Type) [field : Field E] [fin : Fintype E] [dec : DecidableEq E]
  (φ : Fq →+* E) (nd : Fin (2 ^ 16) → E) (nd_inj : Injective nd)
attribute [instance] FieldQ.field FieldQ.fin FieldQ.dec

variable (G : FieldQ)
/-- The nodes as a sequence: `nd k` for `k < 2^16`, and zero after. -/
def FieldQ.nodes : ℕ → G.E := fun k => if h : k < 2 ^ 16 then G.nd ⟨k, h⟩ else 0
/-- The draws of a stream of a proof, in order. A proof of key generation reads 66 at most. -/
abbrev Tape := Fin 128 → G.E
/-- The values of one level of a proof: at most 128, and zeros after the count of the level. -/
abbrev Vals := Fin 128 → G.E
/-- The five levels of a proof, `M₁` to `M₅`. -/
abbrev Levels := Fin 5 → Vals G
/-- A verifier's *final*: its pair of Algorithm C6, and its last point. -/
abbrev Final := (G.E × G.E) × G.E
/-- The weights of a proof, one for each relation of a lane: 704 in the dealer's proof and 176 in a signer's. -/
abbrev Weights := Fin 704 → G.E
variable {G}
/-- A list of 128 values as a sequence, with zeros after. -/
def seq (v : Fin 128 → G.E) : ℕ → G.E := fun p => if h : p < 128 then v ⟨p, h⟩ else 0
/-- A sequence cut to its first 128 values. -/
def cut (f : ℕ → G.E) : Fin 128 → G.E := fun p => f p
/-- The weights as a sequence, with zeros after. -/
def weightSeq (w : Weights G) : ℕ → G.E := fun j => if h : j < 704 then w ⟨j, h⟩ else 0

/-! ## The values of a key -/

/-- The 5,632 digits of a key, two for each of its 2,816 values: `x` at `2c` and `x'` at `2c + 1`. -/
abbrev Digits := Fin 5632 → ZMod 3
/-- The 11,264 dealt values: the part of `[a = v]` for digit `e` and `v ∈ {1, 2}`, at place `2e + v - 1`. -/
abbrev Dealt := Fin 11264 → Fq
/-- Digit `e`, and zero after the last. -/
def digitAt (x : Digits) (e : ℕ) : ZMod 3 := if h : e < 5632 then x ⟨e, h⟩ else 0
/-- Dealt value `p`, and zero after the last. -/
def dealtAt (o : Dealt) (p : ℕ) : Fq := if h : p < 11264 then o ⟨p, h⟩ else 0
/-- Value `c` of a piece: the 1,280 values of `s₁`, then the 1,536 of `s₂`, and zero after. -/
def coeff (s : ModPair) (c : ℕ) : Fq :=
  if h : c < 5 * 256 then s.1 ⟨c, h⟩ else if h' : c - 5 * 256 < 6 * 256 then s.2 ⟨c - 5 * 256, h'⟩ else 0
/-- The piece whose values are `f 0, …, f 2815`. -/
def ofCoeffs (f : ℕ → Fq) : ModPair := (fun i => f i, fun i => f (5 * 256 + i))
/-- The constants `(k₀, k₁, k₂)` of a digit `x_C`: `(a + x_C) mod 3 = k₀ + k₁ [a = 1] + k₂ [a = 2]` for each `a`. -/
def kOf (x : ZMod 3) : Fq × Fq × Fq := if x = 0 then (0, 1, 2) else if x = 1 then (1, 1, -1) else (2, -2, -1)
/-- The dealer's values for `E₂`: `o⁽²⁾[2e + v - 1] = [x_A[e] + x_B[e] = v] - o⁽¹⁾[2e + v - 1]`. -/
def dealtTwo (xA xB : Digits) (o₁ : Dealt) : Dealt := fun p =>
  (if digitAt xA (p / 2) + digitAt xB (p / 2) = ((p % 2 + 1 : ℕ) : ZMod 3) then 1 else 0) - o₁ p
/-- `u⁽ε⁾[4c + t]` of a signer with dealt values `o`: three times the dealt value for `t < 2`, and the dealt value after. -/
def uOf (o : Dealt) (p : ℕ) : Fq := (if p % 4 < 2 then 3 else 1) * dealtAt o p
/-- `v[4c + t]`: `k₁, k₂` of `x_C[2c]` for `t = 0, 1`, then `k₁, k₂` of `x_C[2c + 1]`, and zero after the last. -/
def vOf (xC : Digits) (p : ℕ) : Fq :=
  if p < 11264 then (let k := kOf (digitAt xC (2 * (p / 4) + p % 4 / 2)); if p % 2 = 0 then k.2.1 else k.2.2) else 0
/-- A signer's value `d_ε[c] = ∑_t u⁽ε⁾[4c + t] v[4c + t] - s[c]`, from its dealt values `o`, the digits `x_C` and the piece
`s` of its pair key with the dealer. -/
def dOf (o : Dealt) (xC : Digits) (s : ModPair) : ModPair :=
  ofCoeffs fun c => ∑ t ∈ range 4, uOf o (4 * c + t) * vOf xC (4 * c + t) - coeff s c
/-- The third piece `s_C[c] = d₁[c] + d₂[c] + 3 x_C[2c] + x_C[2c + 1] - 4`. -/
def pieceC (d₁ d₂ : ModPair) (xC : Digits) : ModPair :=
  ofCoeffs fun c => coeff d₁ c + coeff d₂ c + 3 * ((digitAt xC (2 * c)).val : Fq) + ((digitAt xC (2 * c + 1)).val : Fq) - 4
/-- A piece's part of `t`: `A s₁ + s₂`. -/
def tOf (A : Mat) (s : ModPair) : Vec 6 Fq := A.app s.1 + s.2
/-- The XOR of two byte strings of `ρ`. -/
def xor (x y : Rho) : Rho := fun i => x i ^^^ y i

/-! ## The relations of the three proofs

Proof `0` is the dealer's, on `o⁽²⁾`; proof `1` is `E₁`'s, on `d₁`; proof `2` is `E₂`'s, on `d₂`. In each, the first verifier
knows the factors `u` and the constants `l₁`, and the second the factors `v` and the constants `l₂`. The relations fill the
16 lanes in their natural order, so that relation `r` is at place `r` of the constants and its products at the places that
follow those of relation `r - 1` (`Check.Holds`). -/

/-- The products of each relation of a lane: 704 relations of three products in the dealer's proof, and 176 of four in a
signer's proof. -/
def shape : Fin 3 → List ℕ
  | 0 => List.replicate 704 3
  | _ => List.replicate 176 4
/-- The first verifier's factors in the dealer's proof: `[x_A[e] = t]` at place `3(2e + v - 1) + t`. -/
def u₀ (xA : Digits) (p : ℕ) : Fq :=
  if p < 3 * 11264 then (if digitAt xA (p / 3 / 2) = ((p % 3 : ℕ) : ZMod 3) then 1 else 0) else 0
/-- The second verifier's factors in the dealer's proof: `[x_B[e] = v - t]` at place `3(2e + v - 1) + t`. -/
def v₀ (xB : Digits) (p : ℕ) : Fq :=
  if p < 3 * 11264 then
    (if digitAt xB (p / 3 / 2) = ((p / 3 % 2 + 1 : ℕ) : ZMod 3) - ((p % 3 : ℕ) : ZMod 3) then 1 else 0)
  else 0
/-- Dealt values as constants, negated. -/
def negDealt (o : Dealt) (p : ℕ) : Fq := -dealtAt o p
/-- A piece as constants, negated. -/
def negPiece (s : ModPair) (p : ℕ) : Fq := -coeff s p

/-! ## Key encapsulation -/

/-- A key encapsulation mechanism in the form of FIPS 203's internal functions: key generation and encapsulation from explicit
coins, and decapsulation. The shared secret has 32 bytes, and the pair key is read under it. -/
structure Kem where
  (EK DK CT Coins : Type) [fin : Fintype Coins] [ne : Nonempty Coins]
  (keygen : Coins → EK × DK) (encaps : EK → Coins → CT × Str32) (decaps : DK → CT → Str32)
attribute [instance] Kem.fin Kem.ne
/-- The same mechanism with its coins drawn, as `Common.Kem`, for the IND-CCA game `Kem.cca`. -/
def Kem.drawn (κ : Kem) : Common.Kem Empty (fun _ => Unit) Str32 :=
  ⟨κ.EK, κ.DK, κ.CT, κ.keygen <$> sample (unif _), fun ek => κ.encaps ek <$> sample (unif _),
    fun dk ct => pure (κ.decaps dk ct)⟩
/-- The chance that decapsulation gives another key than encapsulation, over uniform coins of both. -/
def Kem.fails (κ : Kem) : ℝ := (mean (unif (κ.Coins × κ.Coins)) fun c =>
  ind (κ.decaps (κ.keygen c.1).2 (κ.encaps (κ.keygen c.1).1 c.2).1 ≠ (κ.encaps (κ.keygen c.1).1 c.2).2)).toReal

/-! ## Messages -/

/-- A party's broadcast of round 0: its fresh string, and an encapsulation key for each party of a higher number, in order. -/
abbrev Hello (κ : Kem) := Str32 × List κ.EK
/-- A party's broadcast of round 1: a ciphertext for each party of a lower number, in order. -/
abbrev Cts (κ : Kem) := List κ.CT

/-- The body of a message from round 2 on. -/
inductive Body (G : FieldQ)
  /-- Round 2, `D` to `E₂`: `o⁽²⁾` and the levels of the dealer's proof. -/
  | dealt (o : Dealt) (lv : Levels G)
  /-- Round 2, `D` to `E₁` and `E₁` to `D`: the six digests of a proof. -/
  | digests (g : Fin 6 → Str64)
  /-- Round 2, `E₁` to `E₂`: its digest of the dealing `δ₁`, `d₁` and the levels of its proof. -/
  | signer (δ : Str64) (d : ModPair) (lv : Levels G)
  /-- Rounds 3 and 4: a final. -/
  | final (f : Final G)
  /-- Round 3, `E₂` to `D`: the digests of its proof and its final of `E₁`'s proof. -/
  | digestsFinal (g : Fin 6 → Str64) (f : Final G)
  /-- Round 3, `E₂` to `E₁`: `δ₂`, `d₂`, the levels of its proof and its final of the dealer's proof. -/
  | signerFinal (δ : Str64) (d : ModPair) (lv : Levels G) (f : Final G)
  /-- Round 5: an opening of a piece of `ρ`, the value or its keyed hash. -/
  | rho (x : Rho)
  /-- Round 6, `D` to a signer: the openings of a piece of `ρ` and of `t`. -/
  | rhoT (x : Rho) (y : Vec 6 Fq ⊕ Str32)
  /-- Round 7: an opening of a piece of `t`, the value (`inl`) or its keyed hash (`inr`). -/
  | t (y : Vec 6 Fq ⊕ Str32)
  /-- Round 8: an echo and a piece hash. -/
  | echo (e : Str64) (s : Str64)

/-- The kind of a body, which its length shows: its constructor, and for an opening of `t` whether it is the value. -/
inductive Kind | dealt | digests | signer | final | digestsFinal | signerFinal | rho | rhoT (value : Bool) | t (value : Bool)
  | echo
/-- The kind of a body. -/
def Body.kind : Body G → Kind
  | .dealt .. => .dealt | .digests _ => .digests | .signer .. => .signer | .final _ => .final
  | .digestsFinal .. => .digestsFinal | .signerFinal .. => .signerFinal | .rho _ => .rho
  | .rhoT _ y => .rhoT y.isLeft | .t y => .t y.isLeft | .echo .. => .echo

/-- The heads of a message from round 2 on, which its tag reads in the design: the sender's digest of the dealing if it is a
signer, and the six digests of a proof if the message carries a final of that proof. -/
abbrev Heads := Option Str64 × Option (Fin 6 → Str64)
/-- A message as it travels: a broadcast of round 0 or 1, or a body with its heads. -/
inductive Msg (G : FieldQ) (κ : Kem)
  | hello (h : Hello κ)
  | cts (c : Cts κ)
  | body (hd : Heads) (b : Body G)

/-! ## Values of a pair key -/

/-- The values of key generation that a key gives under the name of a run, one field for each label. -/
structure KRec (G : FieldQ) where
  /-- The pair key, read under the pair's shared secret (`nunatak/keygen-pair`). -/
  pair : Str32
  /-- The pair's part of each digit (`nunatak/keygen-digit`). -/
  digit : Digits
  /-- `o⁽¹⁾`, read from the pair key of `D` and `E₁` (`nunatak/keygen-dealt`). -/
  dealt : Dealt
  /-- The pair's piece of the key, read from the pair keys that `D` holds (`nunatak/keygen-piece`). -/
  piece : ModPair
  /-- The pair's piece of `ρ` (`nunatak/keygen-rho`). -/
  rho : Rho
  /-- The stream of each proof that the pair shares (`nunatak/keygen-proof`). -/
  proof : Fin 3 → Tape G
  /-- The key of the salt of each proof (`nunatak/keygen-salt`). -/
  salt : Fin 3 → Str32
  /-- The key of a signer's digest of the dealing (`nunatak/keygen-held`). -/
  held : Str32
  /-- The keys of the keyed hashes of openings: `2j` for `ρ` and `2j + 1` for `t` (`nunatak/keygen-open`). -/
  opening : Fin 6 → Str32
  /-- The key of the echo of each sender (`nunatak/keygen-echo`). -/
  echo : Fin 3 → Str32
  /-- The salt of the pair's piece hash (`nunatak/keygen-seal`). -/
  hashSalt : Str32
/-- A record of key generation as a product. -/
def KRec.equiv : KRec G ≃ Str32 × Digits × Dealt × ModPair × Rho × (Fin 3 → Tape G) × (Fin 3 → Str32) × Str32 ×
    (Fin 6 → Str32) × (Fin 3 → Str32) × Str32 where
  toFun r := (r.pair, r.digit, r.dealt, r.piece, r.rho, r.proof, r.salt, r.held, r.opening, r.echo, r.hashSalt)
  invFun x := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.1,
    x.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
instance : Fintype (KRec G) := Fintype.ofEquiv _ KRec.equiv.symm
instance : Nonempty (KRec G) := ⟨KRec.equiv.symm 0⟩

/-- The two families of names under which a key gives values: the name of a batch (`inl`), and the name `sid` of a run of
key generation (`inr`). -/
abbrev Name := Str64 ⊕ Str64

/-! ## Oracles -/

/-- What a digest reads. -/
inductive HashIn (G : FieldQ)
  /-- The run's name, the number of a proof, and its statement: `o⁽²⁾` (`inl`), or `d₁` or `d₂` (`inr`); the place 0. -/
  | statement (s : Str64) (p : Fin 3) (st : Dealt ⊕ ModPair)
  /-- The run's name, the number of a proof, the place `i` from 1 to 5, and level `i`; the place keeps each level's digest
  apart from the others', so that a call tests one level of one proof of one run. -/
  | level (s : Str64) (p : Fin 3) (i : Fin 6) (v : Vals G)
  /-- A signer's dealt values, for its digest of the dealing. -/
  | held (o : Dealt)
  /-- The run's name, `ρ`, `t` and the piece that sender and receiver hold, for an echo. -/
  | echo (s : Str64) (ρ : Rho) (t : Vec 6 Fq) (piece : ModPair)
  /-- A piece, for its piece hash. -/
  | pieceHash (piece : ModPair)
/-- An item of the chain of a proof: a digest, the first 32 bytes of the stream of the weights, or a point. -/
inductive ChainItem (G : FieldQ)
  | dg (g : Str64)
  | pre (w : Str32)
  | pt (x : G.E)
/-- The oracles of key generation. -/
inductive Call (G : FieldQ) (κ : Kem)
  /-- SHA3-512 of the roles and the six broadcasts: the run's name `sid`. -/
  | sha (rb : Roles) (b₀ : Party → Hello κ) (b₁ : Party → Cts κ)
  /-- `Digest` under a key. -/
  | digest (k : Str32) (x : HashIn G)
  /-- The first 32 bytes of `Digest` of a signer's digest of the dealing: the salt of its proof. -/
  | salt (k : Str32) (δ : Str64)
  /-- The keyed hash of an opened piece of `ρ`. -/
  | macRho (k : Str32) (x : Rho)
  /-- The keyed hash of an opened piece of `t`. -/
  | macT (k : Str32) (x : Vec 6 Fq)
  /-- `Chain` on a run's name and a chain: the weights, the first 32 bytes of the stream, and a point. -/
  | chain (s : Str64) (h : List (ChainItem G))
/-- The answers of the oracles. -/
abbrev Call.Reply {κ} : Call G κ → Type
  | .sha .. => Str64 | .digest .. => Str64 | .salt .. => Str32 | .macRho .. => Rho | .macT .. => Str32
  | .chain .. => Weights G × Str32 × G.E
/-- The law of each answer: uniform, and for `Chain` uniform weights and first bytes, and a point drawn by `Coin`. -/
def Call.law {κ} : (x : Call G κ) → PMF x.Reply
  | .sha .. => unif _ | .digest .. => unif _ | .salt .. => unif _ | .macRho .. => unif _ | .macT .. => unif _
  | .chain .. => do pure (← unif (Weights G), ← unif Str32, ← Check.coin G.nodes)

end Nunatak.Engine.Keygen
