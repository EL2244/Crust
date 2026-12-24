import Nunatak.Statement.Protocol
import Nunatak.Statement.Adder
/-! # The preprocessing of Nunatak: names, seeds, requests and oracles

This file fixes the data of one batch of preprocessing (specs/nunatak.md, sections 2 to 4). The parties, roles, pieces and tags
are those of `Statement.Protocol`: the *dealer* `D` and the signers `E₁`, `E₂`; piece `A` held by `D` and `E₁`, piece `B` by
`D` and `E₂`, piece `C` by `E₁` and `E₂`. Each pair of parties holds a lasting *pair key*, listed by the party that lacks it.

**Requests and names.** A batch starts from a *plan*: its roles, a count of fresh nonces, a list of *old* nonces of earlier
batches under the same roles, and a list of attempts, each naming its nonce by its place among the fresh nonces and then the
old ones. Each signer adds 32 fresh bytes, and the *request* is the plan with both. Its hash is the batch's name `sid`.

**Seeds.** A pair key and a name give a *seed*: all values that the pair draws for that batch, in the design from the PRF
`F(K; sid, label, n)` with one label for each purpose. Here `F` gives one record of values for each key and name (`Seed`),
with a field for each label, but for two streams that the design reads in two ways: `halves` and `halvesB` are seed `A`'s and
seed `B`'s readings of the adder's streams, and `padOne` and each `padTwo` of the dealer's stream. These fields are independent
here, so the design's `F` is not uniform as one record; `Statement.Sim` names what this costs. A field that a pair does not use
is drawn and never read.

**Oracles.** The hashes of the design other than FIPS 204's (`sid`, `H'`, `Weights`, `Digest` and the MAC, all from
SHA3-512, cSHAKE256 and KMAC) are random oracles here (`Statement.Batch`'s `Call`), which the game answers as it is asked. `F` is a PRF,
an assumption of its own.

**Modelling choices, each the model's and not the design's.** The field of the checks has an element that is no node
(`Field₂.spare`), so that points exist. Values travel as values of finite groups and not as bytes, so
lengths and malformed strings are left out; a pad is a uniform element of the message's group, added. Where the code XORs
the bytes of a value, the group's sum is that XOR: bits, strings of bytes, and the field's elements in characteristic two; a
tag modulo `q` travels as its coefficients' 24 bits and is decoded after its pad, and a coefficient not below `q` is refused. A seed is one record for each key and name, where the design reads labelled streams. -/
noncomputable section
namespace Nunatak.Engine
open Classical Finset Function Common Nunatak.Protocol

/-- Strings of 32 bytes, as bits: pair keys, the signers' fresh bytes, salts, MAC keys and tags. Their sum is the XOR. -/
abbrev B32 := Fin 256 → ZMod 2
/-- Strings of 64 bytes, as bits: names of batches and digests. -/
abbrev B64 := Fin 512 → ZMod 2
/-- A coefficient of a tag modulo `q` on the wire: 24 bits, as the code writes it in three bytes. -/
abbrev Word := Fin 24 → ZMod 2
/-- A value modulo `q` as its 24 bits. -/
def encodeQ (x : Fq) : Word := fun i => ((x.val / 2 ^ i.val) % 2 : ℕ)
/-- 24 bits as a value modulo `q`, if their number is below `q`. -/
def decodeQ (w : Word) : Option Fq :=
  let v := ∑ i, (w i).val * 2 ^ i.val
  if v < q then some (v : Fq) else none
/-- A tag on the wire: its nine coefficients as words. -/
abbrev TagWords := Fin 9 → Word
/-- A tag's words. -/
def encodeTag (t : Tag) : TagWords := fun j => encodeQ (t j)
/-- A tag from its words, if each coefficient is below `q`. -/
def decodeTag (w : TagWords) : Option Tag := if h : ∀ j, (decodeQ (w j)).isSome then some fun j => (decodeQ (w j)).get (h j) else none
/-- The tags of an attempt on the wire: the two vector tags as words, the tag on `η` as it is. -/
abbrev AttemptWords (M : EtaMac) := TagWords × TagWords × M.F
/-- The tags of an attempt on the wire. -/
def encodeAttempt {M : EtaMac} (t : AttemptTags M) : AttemptWords M := (encodeTag t.1, encodeTag t.2.1, t.2.2)
/-- The tags of an attempt from the wire. -/
def decodeAttempt {M : EtaMac} (w : AttemptWords M) : Option (AttemptTags M) :=
  (decodeTag w.1).bind fun a => (decodeTag w.2.1).map fun b => (a, b, w.2.2)
/-- The name of a batch. -/
abbrev Sid := B64
/-- The largest count of fresh nonces, of old nonces and of attempts in one plan. -/
abbrev cap : ℕ := 64

/-- A plan: roles, the count of fresh nonces, the old nonces by the name of their batch and their place in it, and for each
attempt the place of its nonce in the list of fresh nonces followed by old ones. -/
structure Plan where
  (roles : Roles) (fresh : ℕ) (old : List (Sid × Fin cap)) (attempts : List ℕ)
/-- The count of nonces that the plan names. -/
def Plan.nonces (p : Plan) : ℕ := p.fresh + p.old.length
/-- A plan that a party takes: at most `cap` fresh nonces, old nonces and attempts, at least one attempt, each place in range,
and each nonce named by some attempt. The design also refuses a plan that names one old nonce at two places, which the model takes. -/
def Plan.Ok (p : Plan) : Prop :=
  p.fresh ≤ cap ∧ p.old.length ≤ cap ∧ p.attempts.length ≤ cap ∧ p.attempts ≠ [] ∧
  (∀ a ∈ p.attempts, a < p.nonces) ∧ ∀ j < p.nonces, j ∈ p.attempts
/-- A request: the plan and the fresh bytes of `E₁` and `E₂`. The design also holds the hash of the public key, and the game
has one key. -/
structure Request where (plan : Plan) (n₁ n₂ : B32)

/-! ## The fields of the check

The engine takes a finite field `E` of characteristic two for its checks (`GF(2^256)` in the design), with `2^16` distinct
*nodes*, and the field `M.F` of the tag on `η` (`EtaMac`, the same field in the design). -/
/-- A field for the checks: a finite field of characteristic two with its nodes. -/
structure Field₂ where
  (E : Type) [field : Field E] [fin : Fintype E] [dec : DecidableEq E] [char : CharP E 2]
  (nd : Fin (2 ^ 16) → E) (nd_inj : Injective nd) (spare : ∃ x, ∀ i, x ≠ nd i)
attribute [instance] Field₂.field Field₂.fin Field₂.dec Field₂.char
/-- An element that is no node, as each point of a proof is. -/
def Field₂.Point (F : Field₂) := {x : F.E // ∀ i, x ≠ F.nd i}
instance (F : Field₂) : Fintype F.Point := by unfold Field₂.Point; infer_instance
instance (F : Field₂) : Nonempty F.Point := ⟨⟨_, F.spare.choose_spec⟩⟩
/-- The draws of a stream of a proof, in order. A proof reads at most 512. -/
abbrev Stream (F : Field₂) := Fin 512 → F.E
/-- The values of one level of a proof: at most 128, and zeros after the count of the level. -/
abbrev LevelVals (F : Field₂) := Fin 128 → F.E
/-- A pair `(û, ĝ)` or `(v̂, ĝ)` of a verifier at the end of a proof. -/
abbrev FinalPair (F : Field₂) := F.E × F.E

/-! ## The sides of the adder

A *side* runs the adder of `Statement.Adder` on every coordinate of its items: the nonce side on each fresh nonce (1280
coordinates, 19 places, precision 16) and the commitment side on each attempt (1536 coordinates, 18 places, precision 14). -/
/-- The two sides. -/
inductive Side | nonce | commit deriving DecidableEq
instance : Fintype Side := ⟨{.nonce, .commit}, fun x => by cases x <;> simp⟩
/-- The count of places of a side. -/
abbrev Side.n : Side → ℕ | .nonce => 19 | .commit => 18
/-- The precision of a side. -/
abbrev Side.b : Side → ℕ | .nonce => 16 | .commit => 14
/-- The count of coordinates of one item of a side. -/
abbrev Side.coords : Side → ℕ | .nonce => 1280 | .commit => 1536
/-- The shape of the adder of a side: first digit of three places. -/
def Side.shape (s : Side) : Adder.Shape := ⟨s.n, s.b, 3⟩
/-- A bit for each slot of each coordinate of each item of a side: a seed's halves, or the dealer's halves for `E₂`. -/
abbrev Halves (s : Side) := Fin cap → Fin s.coords → Adder.Seed s.n
/-- One opening: a bit for each coordinate of each item of a side. -/
abbrev Opening (s : Side) := Fin cap → Fin s.coords → Adder.Bit

/-! ## Seeds -/
variable (F : Field₂) (M : EtaMac)
/-- The proofs of a batch: the dealer's and each signer's. -/
inductive Prover | dealer | signer (i : Signer) deriving DecidableEq
/-- The coins of a signer's proof: the seed of its weights (read as an element) and its five points. -/
abbrev Coins := F.E × (Fin 5 → F.Point)
/-- The keys of the tags on a signer's coins: `Δ` and `β₀, …, β₄`; the tag on coin `x_k` is `Δ x_k + β_k`. -/
abbrev CoinKeys := F.E × (Fin 5 → F.E)
/-- The part of the dealer's one message for `E₁`: the digests `g₀, …, g₅` of its own proof, `D`'s final pair of `E₂`'s
proof, its tags on the five coins of `E₂`'s proof that `E₁` will show `E₂`, and `E₁`'s tags for signing (key tags and
the tags of each attempt). -/
abbrev PartOne := (Fin 6 → B64) × FinalPair F × (Fin 5 → F.E) × (Fin 256 → TagWords) × (Fin cap → AttemptWords M)
/-- The part for `E₂`: the dealt halves of both sides, the values of the five levels of the dealer's proof, `D`'s final pair
of `E₁`'s proof, its tags on `E₁`'s proof's coins, and `E₂`'s tags for signing. -/
abbrev PartTwo := (Halves .nonce × Halves .commit) × (Fin 5 → LevelVals F) × FinalPair F × (Fin 5 → F.E) ×
  (Fin 256 → TagWords) × (Fin cap → AttemptWords M)
/-- What one pair key gives one batch, one field for each label of the design. Seed `J` is that of the pair that holds piece
`J`. The dealer's proof shares `proofDealer` of seed `A` with `E₁` and that of seed `B` with `E₂`. Signer `i`'s proof
takes its coins from the seed of the dealer and the other signer, shares `proof i` of the seed of the dealer and `i` with
the dealer (its first stream) and that of seed `C` with the other signer (its second stream), and the keys of the tags on
its coins from the seed of the dealer and `i`. Signer `i`'s tags for signing are under the keys `batchKey` and
`attemptKey` of the seed of the dealer and the other signer, as in `Statement.Protocol`. -/
structure Seed where
  /-- The piece of each fresh nonce (`nunatak/nonce`). -/
  nonce : Fin cap → NoncePiece
  /-- The piece of each attempt (`nunatak/attempt`). -/
  attempt : Fin cap → AttemptPiece
  /-- The value `η` of each attempt (`nunatak/eta`; pieces `A` and `B`). -/
  eta : Fin cap → Eta
  /-- The halves of the adder of each side (`nunatak/adder-nonce`, `nunatak/adder-commit`), as seed `A` reads them: carry,
  product, mask and masked planes. -/
  halves : (s : Side) → Halves s
  /-- The halves of the masks of each side as seed `B` reads the same streams, from their start; only the mask slots are
  read. -/
  halvesB : (s : Side) → Halves s
  /-- The salt of the digests of the dealer's proof (`nunatak/salt`, seed `B`). -/
  salt : B32
  /-- The stream of the dealer's proof with one signer (`nunatak/proof-dealer`). -/
  proofDealer : Stream F
  /-- The coins of each signer's proof (`nunatak/coins-first`, `-second`). -/
  coins : Signer → Coins F
  /-- The streams of each signer's proof (`nunatak/proof-first`, `-second`). -/
  proof : Signer → Stream F
  /-- The keys of the tags on each signer's coins (`nunatak/coin-keys-first`, `-second`). -/
  coinKeys : Signer → CoinKeys F
  /-- The pad of the dealer's part for `E₁` (seed `A`) and for `E₂` (seed `B`) (`nunatak/dealer`); the latter by the plan's
  counts of fresh nonces and attempts, since the places of its stream depend on them. -/
  padOne : PartOne F M
  padTwo : Fin 65 → Fin 65 → PartTwo F M
  /-- The key of the MAC on the dealer's part (`nunatak/link-mac`). -/
  linkMac : B32
  /-- The tag of each signer on a request, which the dealer tests (`nunatak/request-first` read from seed `A`, `-second` from
  seed `B`). -/
  requestTag : Signer → B32
  /-- The MAC key of the signers' ends (`nunatak/exchange-mac`, seed `C`). The pads of the signers' bodies and the MAC on each
  body are not here: the games take the link between two honest signers as private and authenticated (`Statement.Real`). -/
  exchangeMac : B32
  /-- The MAC key of the messages of signing (seed `C`). The games take the link of signing between two honest signers as
  ideal, as `Statement.Protocol` does, so no party reads it; the ask `onlineKey` of `Statement.Real` shows it to the adversary. -/
  onlineMac : B32
  /-- The key of the tags for signing of a batch, and the one-time keys of each attempt. -/
  batchKey : BatchKey
  attemptKey : Fin cap → AttemptKey M

section Instances
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
instance : Fintype (PartOne F M) := inferInstance
instance : Fintype (PartTwo F M) := inferInstance
/-- The fields of a seed as a product, for counting. -/
abbrev SeedTuple := (Fin cap → NoncePiece) × (Fin cap → AttemptPiece) × (Fin cap → Eta) × ((s : Side) → Halves s) ×
  ((s : Side) → Halves s) ×
  B32 × Stream F × (Signer → Coins F) × (Signer → Stream F) × (Signer → CoinKeys F) × PartOne F M × (Fin 65 → Fin 65 → PartTwo F M) ×
  B32 × (Signer → B32) × B32 × B32 ×
  BatchKey × (Fin cap → AttemptKey M)
/-- A seed is the tuple of its fields. -/
def Seed.equiv : SeedTuple F M ≃ Seed F M where
  toFun x := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.1,
    x.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.1,
    x.2.2.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  invFun s := (s.nonce, s.attempt, s.eta, s.halves, s.halvesB, s.salt, s.proofDealer, s.coins, s.proof, s.coinKeys, s.padOne, s.padTwo,
    s.linkMac, s.requestTag, s.exchangeMac, s.onlineMac, s.batchKey, s.attemptKey)
  left_inv _ := rfl
  right_inv _ := rfl
instance : Fintype (SeedTuple F M) := inferInstance
instance : Fintype (Seed F M) := Fintype.ofEquiv _ (Seed.equiv F M)
instance : Nonempty (Seed F M) := ⟨Seed.equiv F M (Classical.arbitrary _)⟩
end Instances
end Nunatak.Engine
