import Nunatak.Engine.Statement.Wire
import Fips204.Statement.Keccak
/-! # The seeds of the design, read from labelled streams of KMAC

The claims of `Statement.Sim` pay one term for the PRF: `prfMany` of a function `Fpr` that gives one record of values, a
*seed*, for each pair key and batch name. The design has no such function. It has KMACXOF256, which gives one *stream* of bytes
for each key, name, *label* and item number (specs/nunatak.md, section 2), and the parties read their values off these streams.
This file writes that reading out (`seedOf`, `design`) and takes the PRF term for the records down to a PRF term for KMAC.

**Why this is a step.** The design's record is not uniform, so one call tells it from a uniform record. Two readings share the
stream of the adder: seed `A` reads the first signer's halves from it and seed `B` the second signer's masks. The pad of the
dealer's part for `E₁` and the pads of its part for `E₂`, one for each pair of counts, share the dealer's stream. Slots and
places that the parties never read are zero. And the nonces, the masks, the keys of the vector tags and the points come by
rejection sampling.

**The idea.** A name has one request unless a slip comes, and a request fixes the role of each key and the counts. So until a
slip the game reads one reading of each stream at each key and name, and that reading is uniform. A run with a slip counts as
won with either kind of record, so such runs cost nothing here; the claims of `Statement.Sim` pay for them already. A
rejection sampler has no bound on the bytes that it reads. The solver reads a fixed start of each stream, and it answers
that it met KMAC if a sampler runs past that start, which happens on uniform bytes with chance below `260/2^320` for a
record, so below `2^-304` for the 195 records that one ask reads.

**The solver.** `toStreams` runs the program of the PRF term once. At each call for a seed it asks for `Label.len` bytes of each
of the 464 streams of that key and name, 5,123,456 bytes in all, and answers the record that these bytes give; an ask that
reads 195 seeds costs it about `2^29.9` bytes of KMAC.

**Modelling choices, the model's and not the design's.** KMACXOF256 is taken as a function from a key, an input and a place to
the byte at that place of the output, and the PRF term is for that function. The fields are any field of the checks and any
field of the tag on `η` with a bijection from strings of 32 bytes. The design takes `GF(2^256)` with the bits as
coefficients, for which the sum of the field is the XOR of bytes; the claims do not need this. On a stream with no
further candidate to keep, where the code would not return, a value is read off the next candidate, or is a fixed point. The record
holds 64 items of each kind, 512 draws of each stream of a proof and the tags of 64 attempts in each pad, of which a batch reads a start.

**The byte game.** `Statement.Wire` pays its own PRF term, for records that hold the pads of the signers' bodies beside the seed.
`WireLabelled` takes the same step for it (`wireDesign`).

**What is not covered.** The streams that the design draws under the same pair keys with other labels: the hedge of the fresh
bytes and key generation, and in `Labelled` the pads of the signers' bodies. The labels of the signers' tags on a request are
those of the specification and the code. Calls are classical, and running time is not counted. -/
noncomputable section
namespace Nunatak.Engine.Labels
open Classical Finset Function Common Nunatak.Protocol
open Nunatak.Adder (Bit bit)
open Fips204.Keccak (kmacXof256 leftEncode)

/-! ## Labels and streams -/
/-- An unending string of bytes: a stream of KMACXOF256. -/
abbrev Flow := ℕ → Fin 256
/-- The purposes for which a batch reads a stream of a pair key. -/
inductive Label
  | nonce | attempt | eta | adder (s : Side) | salt | proofDealer | coins (i : Signer) | proof (i : Signer)
  | coinKeys (i : Signer) | dealer | linkMac | request (i : Signer) | exchangeMac | onlineMac | chi | keyMasks | etaKey | tagMasks
  | pad (i : Signer)
  deriving DecidableEq, Fintype
/-- The end of the label of a purpose for one signer. -/
def suffix (i : Signer) : String := if i = 0 then "-first" else "-second"
/-- The text of a label. -/
def Label.text : Label → String
  | .nonce => "nunatak/nonce" | .attempt => "nunatak/attempt" | .eta => "nunatak/eta"
  | .adder .nonce => "nunatak/adder-nonce" | .adder .commit => "nunatak/adder-commit" | .salt => "nunatak/salt"
  | .proofDealer => "nunatak/proof-dealer" | .coins i => "nunatak/coins" ++ suffix i | .proof i => "nunatak/proof" ++ suffix i
  | .coinKeys i => "nunatak/coin-keys" ++ suffix i | .dealer => "nunatak/dealer" | .linkMac => "nunatak/link-mac"
  | .request i => "nunatak/request" ++ suffix i | .exchangeMac => "nunatak/exchange-mac" | .onlineMac => "nunatak/online-mac"
  | .chi => "nunatak/chi" | .keyMasks => "nunatak/key-masks" | .etaKey => "nunatak/eta-key" | .tagMasks => "nunatak/tag-masks"
  | .pad i => "nunatak/pad" ++ suffix i
/-- A text as bytes. -/
def ascii (s : String) : Bytes := s.toList.map fun c => .ofNat 256 c.toNat
/-- A string of bits as bytes, bit `8 j + b` in bit `b` of byte `j`. -/
def bytesOf {n : ℕ} (x : Fin (8 * n) → Bit) : Bytes :=
  List.ofFn fun j : Fin n => .ofNat 256 (∑ b : Fin 8, (x ⟨8 * j.val + b.val, by omega⟩).val * 2 ^ b.val)
/-- The input of KMAC for a name, a label and an item number: the name, the label after its length, and the number in four
bytes, least first. -/
def input (s : Sid) (l : Label) (n : ℕ) : Bytes :=
  bytesOf (n := 64) s ++ leftEncode (ascii l.text).length ++ ascii l.text ++ (List.range 4).map fun i => .ofNat 256 (n / 256 ^ i)
/-- **The design's PRF**: the byte at a place of KMACXOF256 under the pair key on an input, with customization `nunatak/prf`. -/
def kmac (k : PairKey) (x : Bytes × ℕ) : Fin 256 := kmacXof256 (bytesOf (n := 32) k) x.1 (ascii "nunatak/prf") x.2
/-- The streams of one key at one name, by label and item number. -/
abbrev Streams := Label → ℕ → Flow

/-! ## The samplers -/
/-- A rejection sampler: candidates of `width` bytes, and whether the candidate at a place is kept. -/
structure Rule where (width : ℕ) (keeps : Flow → ℕ → Prop)
namespace Rule
variable (R : Rule) (f : Flow) (i : ℕ)
/-- Some candidate from place `i` on is kept. -/
def Finds : Prop := ∃ t, R.keeps f (i + R.width * t)
/-- The count of candidates refused from place `i` on before the first that is kept. -/
def refused : ℕ := if h : R.Finds f i then Nat.find h else 0
/-- The place after `n` kept candidates, from place `i` on. -/
def place (n : ℕ) : ℕ := (fun j => j + R.width * (R.refused f j + 1))^[n] i
/-- The place of kept candidate number `n`, counted from 0. -/
def spot (n : ℕ) : ℕ := R.place f i n + R.width * R.refused f (R.place f i n)
end Rule
/-- The low 23 bits of three bytes, least byte first. -/
def low23 (f : Flow) (i : ℕ) : ℕ := f i + 256 * f (i + 1) + 65536 * (f (i + 2) % 128 : ℕ)
/-- The bits of two bytes under a mask, least byte first. -/
def masked (mask : ℕ) (f : Flow) (i : ℕ) : ℕ := (f i + 256 * f (i + 1)) &&& mask
/-- *BelowQ*: three bytes, kept if their low 23 bits are below `q`. -/
def belowQ : Rule := ⟨3, fun f i => low23 f i < q⟩
/-- *Below*: two bytes, kept if their bits under the mask are below the bound. -/
def below (bound mask : ℕ) : Rule := ⟨2, fun f i => masked mask f i < bound⟩
/-- Value number `n` that BelowQ gives from the start of a stream. -/
def residue (f : Flow) (n : ℕ) : Fq := low23 f (belowQ.spot f 0 n)
/-- The `n` bits from byte `i` on, low bit of the first byte first. -/
def bitsAt (f : Flow) (i n : ℕ) : Fin n → Bit := fun j => bit (f (i + j.val / 8)).val (j.val % 8)
/-- A vector tag as it travels, from byte `i` on: nine words of three bytes. -/
def wordsAt (f : Flow) (i : ℕ) : TagWords := fun r => bitsAt f (i + 3 * r.val) 24

/-! ## The readings -/
/-- A piece of a nonce (Algorithm 1): 1280 values below `q`, then a byte for each dither. -/
def nonceOf (f : Flow) : NoncePiece := fun j =>
  ((8 * low23 f (belowQ.spot f 0 j) + (f (belowQ.place f 0 1280 + j)).val % 8 : ℕ) : ZMod (8 * q))
/-- A piece of an attempt (Algorithm 2): the masks `m` and `m'` before their shifts, then a byte for each dither. -/
def attemptOf (f : Flow) : AttemptPiece :=
  let i := (below 342 511).place f 0 1280
  (fun j => .ofNat _ (masked 511 f ((below 342 511).spot f 0 j)), fun k => .ofNat _ (masked 31 f ((below 18 31).spot f i k)),
    fun k => .ofNat _ (f ((below 18 31).place f i 1536 + k)))
/-- The bytes of one plane of one item of a side: a bit for each coordinate. -/
def Side.bytes (s : Side) : ℕ := s.coords / 8
/-- The planes that seed `A` reads (Algorithm 4, step 1): carries 1 to `n - 1`, the four products, the masks 3 to `b - 1` and the
masked products 3 to `b - 1`. Other slots have no plane. -/
def planeA (s : Side) : Adder.Slot s.n → Option ℕ
  | .carry i => if 1 ≤ i.val then some (i.val - 1) else none
  | .first j => some (s.n - 1 + j.val)
  | .mask i => if 3 ≤ i.val ∧ i.val < s.b then some (s.n + 3 + (i.val - 3)) else none
  | .prod i => if 3 ≤ i.val ∧ i.val < s.b then some (s.n + s.b + (i.val - 3)) else none
/-- The planes that seed `B` reads from the start of the same stream: the masks 3 to `b - 1`. -/
def planeB (s : Side) : Adder.Slot s.n → Option ℕ
  | .mask i => if 3 ≤ i.val ∧ i.val < s.b then some (i.val - 3) else none
  | _ => none
/-- The planes of the dealt bytes (Algorithm 6, step 2): carries 1 to `n - 1`, the four products and the masked products 3 to
`b - 1`. -/
def planeD (s : Side) : Adder.Slot s.n → Option ℕ
  | .carry i => if 1 ≤ i.val then some (i.val - 1) else none
  | .first j => some (s.n - 1 + j.val)
  | .mask _ => none
  | .prod i => if 3 ≤ i.val ∧ i.val < s.b then some (s.n + 3 + (i.val - 3)) else none
/-- The bits of one item by coordinate and slot, where the plane number `p` of the item starts at byte `start + step * p`. A slot
with no plane is zero. -/
def planesAt (s : Side) (plane : Adder.Slot s.n → Option ℕ) (f : Flow) (start step : ℕ) : Fin s.coords → Adder.Seed s.n :=
  fun c l => (plane l).elim 0 fun p => bitsAt f (start + step * p) s.coords c
/-- The pad of the dealt halves of a side with `items` items, from byte `start` on: each plane holds all items in turn. Items past
the count are zero. -/
def dealtAt (s : Side) (items : ℕ) (f : Flow) (start : ℕ) : Halves s := fun k =>
  if k.val < items then planesAt s (planeD s) f (start + Side.bytes s * k.val) (Side.bytes s * items) else 0

variable {F : Field₂} {M : EtaMac} (e : B32 ≃ F.E) (e' : B32 ≃ M.F)
/-- The element of a field that the 32 bytes from place `i` on name (*Draw*). -/
def elemAt {E : Type} (e : B32 ≃ E) (f : Flow) (i : ℕ) : E := e (bitsAt f i 256)
/-- *Coin*: 32 bytes, kept if they name no node. -/
def coin : Rule := ⟨32, fun f i => ∀ j, elemAt e f i ≠ F.nd j⟩
/-- The element at place `i` as a point, if it is no node. -/
def pointAt (f : Flow) (i : ℕ) : F.Point := if h : ∀ j, elemAt e f i ≠ F.nd j then ⟨_, h⟩ else Classical.arbitrary _
/-- The coins of a signer's proof: the seed of the weights, then five points. -/
def coinsOf (f : Flow) : Coins F := (elemAt e f 0, fun k => pointAt e f ((coin e).spot f 32 k))
/-- The common end of both parts of the dealer's message, from byte `i` on: the final pair, five tags on coins, 256 key tags, and
for each attempt the tag on `η` followed by the two vector tags. -/
def tailAt (f : Flow) (i : ℕ) : FinalPair F × (Fin 5 → F.E) × (Fin 256 → TagWords) × (Fin cap → AttemptWords M) :=
  ((elemAt e f i, elemAt e f (i + 32)), fun k => elemAt e f (i + 64 + 32 * k.val), fun k => wordsAt f (i + 224 + 27 * k.val),
    fun a => (wordsAt f (i + 7136 + 86 * a.val + 32), wordsAt f (i + 7136 + 86 * a.val + 59), elemAt e' f (i + 7136 + 86 * a.val)))
/-- The pad of the part for `E₁` (Algorithm 6, step 7): six digests, then the common end. -/
def padOneOf (f : Flow) : PartOne F M := (fun j => bitsAt f (64 * j.val) 512, tailAt e e' f 384)
/-- The pad of the part for `E₂`, for `n` fresh nonces and `K` attempts: the dealt bytes of the nonce side (35 planes of
`160 n` bytes) and of the commitment side (32 planes of `192 K` bytes), the values of the five levels of the dealer's proof on
`5600 n + 6144 K` slots a lane, then the common end. The dealt bytes are as many as the slots of a lane. -/
def padTwoOf (f : Flow) (n K : Fin 65) : PartTwo F M :=
  let ns := 5600 * n.val + 6144 * K.val
  ((dealtAt .nonce n f 0, dealtAt .commit K f (5600 * n.val)),
    fun i v => if v.val < Check.count ns i.val then elemAt e f (ns + 32 * (Check.offset ns i.val + v.val)) else 0,
    tailAt e e' f (ns + 32 * Check.offset ns 5))
/-- **The seed** that the streams of one key at one name give. -/
def seedOf (str : Streams) : Seed F M where
  nonce k := nonceOf (str .nonce k)
  attempt a := attemptOf (str .attempt a)
  eta a j := ((str .eta a j).val : ZMod 16)
  halves s k := planesAt s (planeA s) (str (.adder s) k) 0 (Side.bytes s)
  halvesB s k := planesAt s (planeB s) (str (.adder s) k) 0 (Side.bytes s)
  salt := bitsAt (str .salt 0) 0 256
  proofDealer j := elemAt e (str .proofDealer 0) (32 * j.val)
  coins i := coinsOf e (str (.coins i) 0)
  proof i j := elemAt e (str (.proof i) 0) (32 * j.val)
  coinKeys i := (elemAt e (str (.coinKeys i) 0) 0, fun k => elemAt e (str (.coinKeys i) 0) (32 * (k.val + 1)))
  padOne := padOneOf e e' (str .dealer 0)
  padTwo := padTwoOf e e' (str .dealer 0)
  linkMac := bitsAt (str .linkMac 0) 0 256
  requestTag i := bitsAt (str (.request i) 0) 0 256
  exchangeMac := bitsAt (str .exchangeMac 0) 0 256
  onlineMac := bitsAt (str .onlineMac 0) 0 256
  batchKey := (fun r => (fun j => residue (str .chi 0) (2816 * r.val + j.val), fun j => residue (str .chi 0) (2816 * r.val + 1280 + j.val)),
    fun k r => residue (str .keyMasks 0) (9 * k.val + r.val))
  attemptKey a := (fun r => residue (str .tagMasks a) r, fun r => residue (str .tagMasks a) (9 + r.val),
    elemAt e' (str .etaKey a) 0, elemAt e' (str .etaKey a) 32)
/-- **The design's records**, over a function `G` in place of KMAC: the seed that the streams of `G` under the key give at the name. -/
def design (G : PairKey → Bytes × ℕ → Fin 256) : PairKey → Sid → Seed F M := fun k s =>
  seedOf e e' fun l n i => G k (input s l n, i)

/-- **The records of the byte game** (`Statement.Wire`): the seed, and as pads the first `L` bytes of the streams with the
labels of the signers' pads. -/
def wireDesign (L : ℕ) (G : PairKey → Bytes × ℕ → Fin 256) : PairKey → Sid → Wire.Record F M L := fun k s =>
  (design e e' G k s, fun i j t => G k (input s (.pad i) j, t))

/-! ## The solver -/
/-- The candidates that the solver reads for `n` kept values. -/
def tries (n : ℕ) : ℕ := 4 * n + 320
/-- The sampler keeps `n` candidates among the `tries n` from place `i` on. -/
def Rule.Fits (R : Rule) (f : Flow) (i n : ℕ) : Prop :=
  (∀ k < n, R.Finds f (R.place f i k)) ∧ R.place f i n ≤ i + R.width * tries n
/-- The count of streams of a label that a seed reads. The pads of the signers' bodies are no part of a seed. -/
def Label.items : Label → ℕ
  | .nonce | .attempt | .eta | .adder _ | .etaKey | .tagMasks => 64
  | .pad _ => 0
  | _ => 1
/-- The bytes that the solver reads of each stream of a label. -/
def Label.len : Label → ℕ
  | .nonce => 3 * tries 1280 + 1280 | .attempt => 2 * tries 1280 + 2 * tries 1536 + 1536 | .eta => 1536
  | .adder .nonce => 48 * 160 | .adder .commit => 43 * 192 | .proofDealer | .proof _ => 32 * 512 | .coins _ => 32 + 32 * tries 5
  | .coinKeys _ => 32 * 6 | .dealer => 772224 | .chi => 3 * tries 25344 | .keyMasks => 3 * tries 2304 | .etaKey => 64
  | .tagMasks => 3 * tries 18 | .salt | .linkMac | .request _ | .exchangeMac | .onlineMac => 32 | .pad _ => 0
/-- Every sampler of the record keeps its values within the bytes that the solver reads. -/
def Within (str : Streams) : Prop :=
  (∀ k < 64, belowQ.Fits (str .nonce k) 0 1280 ∧ (below 342 511).Fits (str .attempt k) 0 1280 ∧
    (below 18 31).Fits (str .attempt k) ((below 342 511).place (str .attempt k) 0 1280) 1536 ∧ belowQ.Fits (str .tagMasks k) 0 18) ∧
  belowQ.Fits (str .chi 0) 0 25344 ∧ belowQ.Fits (str .keyMasks 0) 0 2304 ∧ ∀ i, (coin e).Fits (str (.coins i) 0) 32 5
/-- A byte that the solver reads at one key and name: a label, an item and a place. -/
abbrev Place := Σ l : Label, Fin l.items × Fin l.len
/-- The streams that start with the given bytes and go on with zeros. -/
def streamsOf (x : Place → Fin 256) : Streams := fun l n i =>
  if h : n < l.items ∧ i < l.len then x ⟨l, ⟨n, h.1⟩, ⟨i, h.2⟩⟩ else 0
section Solver
variable {O : Type} {RO : O → Type}
/-- Asks for the bytes of all places of the key that party `p` lacks, at the name `s`. -/
def readAll (p : Party) (s : Sid) : Prog (O ⊕ Party × Bytes × ℕ) (Two RO fun _ => Fin 256) (Place → Fin 256) :=
  let n := Fintype.equivFin Place
  (· ∘ n) <$> each _ fun j => call (R := Two RO fun _ => Fin 256)
    (Sum.inr (p, input s (n.symm j).1 (n.symm j).2.1, (n.symm j).2.2.val))
/-- Answers a call for a seed from the bytes that it reads, and notes whether a sampler ran past them. -/
def answer : (x : O ⊕ Party × Sid) → Prop →
    Prog (O ⊕ Party × Bytes × ℕ) (Two RO fun _ => Fin 256) (Two RO (fun _ => Seed F M) x × Prop)
  | .inl y, past => (·, past) <$> call (R := Two RO fun _ => Fin 256) (Sum.inl y)
  | .inr (p, s), past => (fun x => (seedOf e e' (streamsOf x), past ∨ ¬ Within e (streamsOf x))) <$> readAll p s
/-- **The solver against KMAC**: it runs `D` once, answers its calls for seeds from the streams, and answers true if `D` does or if a
sampler ran past the bytes read. -/
def toStreams (D : Prog (O ⊕ Party × Sid) (Two RO fun _ => Seed F M) Prop) :
    Prog (O ⊕ Party × Bytes × ℕ) (Two RO fun _ => Fin 256) Prop :=
  (fun r => r.1 ∨ r.2) <$> D.serve (answer e e') False
/-- A pad of the byte game: the party that lacks the key, the name, the signer and the count. -/
abbrev PadAt := Party × Sid × Signer × Fin 1025
/-- Answers a call for a pad by the first `L` bytes of its stream, and passes other calls on. -/
def padReads {L : ℕ} : (x : (O ⊕ PadAt) ⊕ Party × Bytes × ℕ) → Prog (O ⊕ Party × Bytes × ℕ) (Two RO fun _ => Fin 256)
    (Two (Two RO fun _ => Fin L → Fin 256) (fun _ => Fin 256) x)
  | .inl (.inl y) => call (R := Two RO fun _ => Fin 256) (Sum.inl y)
  | .inl (.inr (p, s, i, j)) => each L fun t => call (R := Two RO fun _ => Fin 256) (Sum.inr (p, input s (.pad i) j, t.val))
  | .inr x => call (R := Two RO fun _ => Fin 256) (Sum.inr x)
end Solver
/-- The byte game with the values of the keys that the adversary lacks left as calls, as in `Wire.openProg`, but with one kind of
call for a pad and another for a seed. -/
def splitProg [EarlyRule] (W : World) (c : Corruption) {L : ℕ} (C : Wire.Code F M L) (Fw : PairKey → Sid → Wire.Record F M L)
    (strong : Bool) (B : Wire.Forger F M W) :
    Prog ((W.Q ⊕ PadAt) ⊕ Party × Sid) (Two (Two W.R fun _ => Fin L → Fin 256) fun _ => Seed F M) Prop :=
  let R := Two (Two (Two (Two W.R fun _ : PadAt => Fin L → Fin 256) fun _ : Party × Sid => Seed F M) (Call.Reply F M)) Wire.Hash.Reply
  aside (ν F M) (aside Wire.Hash.ν (Wire.play W c C Fw
    (fun | .inl y => call (R := R) (.inl (.inl (.inl (.inl y)))) | .inr y => call (R := R) (.inl (.inr y)))
    (fun y => call (R := R) (.inr y)) (fun p s => call (R := R) (.inl (.inl (.inr (p, s)))))
    (fun p s i j => call (R := R) (.inl (.inl (.inl (.inr (p, s, i, j)))))) strong B))

/-! ## The claims -/
/-- The forger makes at most `N` asks that read seeds: joins, adoptions, dealer's answers, parts, bodies, relayed bodies and link keys. -/
def Reads {W : World} (B : Forger F M W) (N : ℕ) : Prop := ∀ x, (B.rest x).Calls FAsk.isRead N
/-- **The PRF term of the engine is a PRF term of the streams.** For every world, every function `G` in place of KMAC, every
corruption, ordinary or strong game, and every forger of the real game with at most `N` asks that read seeds: the PRF term for
the design's records is at most the PRF term for `G` under the same keys, of the solver `toStreams`, plus `N / 2^304` for
samplers that run past the bytes read (an ask reads at most 195 records). No term for names with two requests is needed,
since a run with a slip counts as won on both sides. The claim says nothing of streams under other labels. -/
def Labelled : Prop := ∀ [EarlyRule] (W : World) (F : Field₂) (M : EtaMac) (e : B32 ≃ F.E) (e' : B32 ≃ M.F)
    (G : PairKey → Bytes × ℕ → Fin 256) (strong : Bool) (c : Corruption) (B : Forger F M W) (N : ℕ), Reads B N →
  let D := openProg W c (design e e' G) strong B
  Common.Channels.prfMany W.env (design e e' G) D ≤ Common.Channels.prfMany W.env G (toStreams e e' D) + N / 2 ^ 304
/-- **The engine under KMAC realizes the ideal preprocessing**: `Statement.Sim`'s `Realizes` for the design's records under
KMACXOF256, with the PRF term for KMAC itself. It leaves out what `Realizes` and `Labelled` leave out. -/
def RealizesKmac : Prop := ∀ [EarlyRule] (H : Bytes → Out) (expandA : Rho → Mat) (F : Field₂) (M : EtaMac) (e : B32 ≃ F.E)
    (e' : B32 ≃ M.F) (strong : Bool) (c : Corruption) (B : Forger F M (.plain H expandA)) (N : ℕ), Reads B N →
  let W : World := .plain H expandA
  let Fpr := design e e' kmac
  W.Pr (game W c Fpr strong B) ≤ W.Pr (Protocol.game W M strong c (sim W c Fpr B)) +
    Common.Channels.prfMany W.env kmac (toStreams e e' (openProg W c Fpr strong B)) + N / 2 ^ 304 +
    W.Pr (badGame W c Fpr strong B)
/-- **The PRF term of the byte game is a PRF term of the streams.** The same for the game of `Statement.Wire`, in which the
signers' bodies travel as bytes under pads of the same keys: for a forger with at most `N` asks that read seeds, counted on its
own asks, the PRF term for the design's records is at most the PRF term for `G` of the solver that runs the byte game once,
reads each seed as `toStreams` does and each pad as the first `L` bytes of its stream, plus `N / 2^304` (an ask reads at most 197
seeds). The solver asks for `L` bytes at each use of a pad, whatever the length of the body. -/
def WireLabelled : Prop := ∀ [EarlyRule] (W : World) (F : Field₂) (M : EtaMac) (L : ℕ) (C : Wire.Code F M L) (e : B32 ≃ F.E)
    (e' : B32 ≃ M.F) (G : PairKey → Bytes × ℕ → Fin 256) (strong : Bool) (c : Corruption) (B : Wire.Forger F M W) (N : ℕ),
  (∀ x, (B.rest x).Calls (Wire.back FAsk.isRead) N) →
  let Fw := wireDesign e e' L G
  Common.Channels.prfMany W.env Fw (Wire.openProg W c C Fw strong B) ≤
    Common.Channels.prfMany W.env G ((toStreams e e' (splitProg W c C Fw strong B)).via padReads) + N / 2 ^ 304
/-- **The byte game under KMAC, by counts**: `Wire.Bounded` for the design's records under KMACXOF256, with the PRF term for KMAC
itself. It leaves out what `Wire.Bounded` and `WireLabelled` leave out. -/
def BoundedKmac : Prop := ∀ [EarlyRule] (H : Bytes → Out) (expandA : Rho → Mat) (F : Field₂) (M : EtaMac) (L : ℕ)
    (C : Wire.Code F M L) (e : B32 ≃ F.E) (e' : B32 ≃ M.F) (strong : Bool) (c : Corruption)
    (B : Wire.Forger F M (.plain H expandA)) (n q : ℕ) (b : Budget), B.Counts n q → B.Within b →
  let W : World := .plain H expandA
  let Fw := wireDesign e e' L kmac
  W.Pr (Wire.game W c C Fw strong B) ≤ W.Pr (Protocol.game W M strong c (sim W c (design e e' kmac) (Wire.toLink c C Fw B))) +
    Common.Channels.prfMany W.env kmac ((toStreams e e' (splitProg W c C Fw strong B)).via padReads) + b.reads / 2 ^ 304 +
    slipBound F b + Wire.linkLoss n q
end Nunatak.Engine.Labels
