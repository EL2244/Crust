import Nunatak.Whole.Statement
import Common.Channels.Statement.Prf
/-! # Nunatak with ideal links in key generation, with both PRF terms at KMAC

`Whole.Statement` pays two terms for `joint L K kg`, which answers bytes of `K` at the names of batches and pads, and a record `kg` of
key generation at the name of a run. This file gives `kg` as the design reads it from streams of `K` (`design`), and takes both
terms to `K` as a PRF under one key. `K` is a function from a key, an input and a place to a byte, and the design's is
`Labels.kmac`. A lemma of the tie to the code shows that the code's record is `design` at `Labels.kmac`, label by label, under two
premises: the code's call for a stream is KMAC, and `ι` takes its eleven values as coefficients (`Refine.Nunatak.Joined.record_eq`).

**The links of key generation are ideal here**, as in `Whole.Statement`, and no implementation has such links. The design pads
and tags them under the same pair keys, so the term for their MAC in `Whole.Bytes` cannot be added to the bounds of this file.
`Whole.Bytes.Kmac` states these bounds with the links as bytes. The tie to the code goes through that file's terms, under many keys
at `d / 2^307` each (`Refine.Nunatak.joinedSecureKmac`) and under one key (`Refine.Nunatak.joinedSecureOneKey`).

**KMAC enters twice.** The terms here are for its streams. The digests and the MACs of both layers are KMACXOF256 too, under other
customization strings and under keys that come from `K`. The games take them as random oracles apart from `K`, and no term
pays for that. A party's own seed, a digest under the lasting secret of its identity, also keys `K`, for its coins of ML-KEM and its
fresh string. The games draw these uniformly, and no term pays for that either.

**One entry at each name.** `joint` is no PRF as one record, since the other entry of each answer is fixed. The two solvers of
key generation never read that entry (`Blind`), so their terms do not depend on it.

**The solver.** `toKmac` runs a solver of key generation once. At a call for a record it asks for the bytes that the record
reads: those of `Raw` at the name of a batch or a pad, and the start of each of 22 streams at the name of a run. It answers true
if a sampler runs past these bytes. The terms of key generation are absolute values, so each has two solvers, one for each sign,
and `term` is the larger advantage.

**Keys.** `term` is for a PRF under many keys. A run has one shared secret of the honest pair, and one pair key for each name that an
honest party gives the run, so two at most (`Keys`). By reading, a corrupt party reaches two when it sends the honest parties
different broadcasts. So `n` runs cost `3 n` terms of the standard game under one key (`oneKey`), and the forgery bounds pay three
in each run of `J`. Each such solver passes on the calls under one of the keys, and answers the others itself.

**The claims.** `Exact` ties the bytes to the design's records. `Keyed`, `Keys`, `PerRun` and `Queries` hold for every adversary of key
generation with bytes as the batches' records, so they also take the PRF terms of `Keygen.Realizes` to `K` there. `Unforgeable` and
`StrongUnforgeable` are those of `Whole.Statement` with these terms, and `AtKmac` is their case at KMACXOF256. `AskReads`, `HandedReads`
and `RunReads` count the records that the batches read, and `Total` counts the queries of each solver against `K` that the two bounds name.

**Sizes.** A delivery reads at most 500 records, and six samplers of a record run past their bytes with chance at most
`2^-320` each. So each term costs at most `d / 2^307` for `d` deliveries (`Keyed`). At most 20 deliveries of a run take a step, so a run
pays `20 / 2^306` for both terms (`PerRun`). The assumption needs outputs of `K` up to 772,224 bytes or `L` bytes, whichever is more
(`Exact`).

If a search for the key is the best attack on KMAC, which is a heuristic, the three terms of a run are about `3 T / 2^256`, where `T` is
the work of a solver and not of the forger. Each solver runs the batches with the engine's oracles as its own. At a new call of the
weights or of the coins it draws and keeps `2^24` elements of the field, or `2^29` bytes (`Witness.weights_drawn` for the weights), where the
forger pays for one hash. The solver against ML-KEM makes the same draws. So `2^128` such calls in all give `T = 2^157` bytes, or `2^150` blocks of 136 bytes. The three terms then lie within a bit below
`2^-97` by bytes and `2^-104` by blocks (`Witness.work`), against `2^-126` at `T = 2^128`. Drawing the weights as they are read would cut
this, and is not done. At these sizes the slips' `2^-65.6` still leads these terms.

**Cost.** `toKmac` keeps no table of bytes. It asks again at each call for a record, one call for each byte: 270,656 bytes at the
name of a run, and 5,123,456 and `2050 L` bytes at the name of a batch or a pad, of which the games use one field (`Queries`). An ask
that reads seeds reads at most 138 records of batches, and the hand-over reads two (`RunReads`). The solver under one key runs
`toKmac` and asks no more (`Fewer`, `Total`). At `L = 350,053` a delivery costs up to about `2^27` calls, a run `2^31.3`, a read of a batch's
record `2^29.4`, an ask that reads seeds `2^36.5`, and `2^64` such asks `2^100.5` (`Witness.sizes`). At the sizes of `Whole.Statement`, these
`2^64` asks stand for `2^58` runs of batches and at most `2^63` attempts, or `2^64` beside a corrupt signer. At pads of `2^20` bytes, the last three figures are `2^31`, `2^38.1`
and `2^102.1` (`Witness.figures`), and `Whole.Bytes.Kmac` gives those of the tie to the code. One call of the XOF for each of the 22 or
2,514 streams at a name would serve all of its places. These counts are of queries to the challenge alone. The solver for the second
pair key also keeps a table of each byte that it draws for the first, by reading up to 69 records for an ask, or `2^99.5` bytes for
`2^64` asks at `L = 350,053`.

The solver also computes `K` itself under all other keys, some of which the corrupt party shapes. There the samplers of `design`
have no cap, and a PRF assumption says nothing of such keys. At a function that gives 255 everywhere no candidate is kept
(`Witness.stuck`), and the code would not return. So the solver's work is small only if `K` has no long runs of refused candidates
under chosen keys, which no claim covers.

**Controls.** Programs with one call show that the term under one key sees a weak byte of a batch's seeds or pads (`batch_caught`) and a
weak stream of key generation (`oneKey_weak`), and that the test of the samplers is exact (`touch_within`, `touch_past`). An adversary
of key generation drives both terms close to 1 for weak functions (`pair_caught`, `shared_caught`), and it reads no record of a batch.
One ask reads at least 65 seeds (`deal_reads`). No control shows that 67 seeds, 2 pads or the asks of `oneRun` are reached.

**Modelling choices, the model's and not the design's.** KMACXOF256 is taken as a function to single bytes, as in
`Engine.Statement.Labels`. The field of the proofs is any field with a bijection `ι` from eleven values below `q`, and the design's
takes them as coefficients (`Witness.crate_reading`). The record holds 128 draws of each stream of a proof, of which a run reads
a start. On a stream with no further candidate to keep, a value is read off the next candidate.

**What is not covered.** The streams under the same keys for the pads and tags of key generation's messages and for the hedge of
a signer's fresh string, running time, and all else that `Whole.Statement` leaves out. -/
noncomputable section
namespace Nunatak.Whole.Kmac
open Classical Finset Function Common Nunatak.Protocol Nunatak.Engine
open Nunatak.Engine.Labels (Flow ascii bytesOf bitsAt residue masked below belowQ tries)
open Fips204.Keccak (leftEncode)
open scoped BigOperators
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000

/-! ## The design's record of a run -/
/-- The purposes for which key generation reads a stream of a shared secret or of a pair key. -/
inductive Label | pair | digit | dealt | piece | rho | proof | salt | held | opening | echo | pieceSalt
  deriving DecidableEq
instance : Fintype Label := ⟨{.pair, .digit, .dealt, .piece, .rho, .proof, .salt, .held, .opening, .echo, .pieceSalt},
  fun l => by cases l <;> simp⟩
/-- The text of a label. -/
def Label.text : Label → String
  | .pair => "nunatak/keygen-pair" | .digit => "nunatak/keygen-digit" | .dealt => "nunatak/keygen-dealt"
  | .piece => "nunatak/keygen-piece" | .rho => "nunatak/keygen-rho" | .proof => "nunatak/keygen-proof"
  | .salt => "nunatak/keygen-salt" | .held => "nunatak/keygen-held" | .opening => "nunatak/keygen-open"
  | .echo => "nunatak/keygen-echo" | .pieceSalt => "nunatak/keygen-seal"
/-- The input of KMAC for the name of a run, a label and an item number, in the form of `Labels.input`. -/
def input (s : Keygen.Str64) (l : Label) (n : ℕ) : Bytes :=
  bytesOf (n := 64) s ++ leftEncode (ascii l.text).length ++ ascii l.text ++ (List.range 4).map fun i => .ofNat 256 (n / 256 ^ i)
/-- The streams of one key at the name of a run, by label and item number. -/
abbrev Streams := Label → ℕ → Flow
variable {G : Keygen.FieldQ} {κ : Keygen.Kem} {L : ℕ} (ι : (Fin 11 → Fq) ≃ G.E)
/-- **The record** that the streams give: digits by Below(3, 2), values below `q` by BelowQ, an element of the proofs' field from
eleven such values, and each key of one use from the first 32 bytes of its stream. -/
def recordOf (str : Streams) : Keygen.KRec G where
  pair := bitsAt (str .pair 0) 0 256
  digit e := (masked 3 (str .digit 0) ((below 3 3).spot (str .digit 0) 0 e) : ℕ)
  dealt p := residue (str .dealt 0) p
  piece := (fun j => residue (str .piece 0) j, fun j => residue (str .piece 0) (1280 + j))
  rho j := str .rho 0 j
  proof p j := ι fun t => residue (str .proof p) (11 * j + t)
  salt p := bitsAt (str .salt p) 0 256
  held := bitsAt (str .held 0) 0 256
  opening j := bitsAt (str .opening j) 0 256
  echo i := bitsAt (str .echo i) 0 256
  hashSalt := bitsAt (str .pieceSalt 0) 0 256
/-- **The design's records of key generation**, over a function `K` in place of KMAC. -/
def design (K : PairKey → Bytes × ℕ → Fin 256) (k : PairKey) (s : Keygen.Str64) : Keygen.KRec G :=
  recordOf ι fun l n i => K k (input s l n, i)

/-! ## The solver -/
/-- The count of streams of a label that a record reads. -/
def Label.items : Label → ℕ | .proof | .salt | .echo => 3 | .opening => 6 | _ => 1
/-- The bytes that the solver reads of each stream of a label. -/
def Label.len : Label → ℕ
  | .digit => 2 * tries 5632 | .dealt => 3 * tries 11264 | .piece => 3 * tries 2816 | .proof => 3 * tries 1408 | _ => 32
/-- Every sampler of the record keeps its values within the bytes that the solver reads. -/
def Within (str : Streams) : Prop := (below 3 3).Fits (str .digit 0) 0 5632 ∧ belowQ.Fits (str .dealt 0) 0 11264 ∧
  belowQ.Fits (str .piece 0) 0 2816 ∧ ∀ p < 3, belowQ.Fits (str .proof p) 0 1408
/-- A byte that the solver reads at one key and the name of a run: a label, an item and a place. -/
abbrev Place := Σ l : Label, Fin l.items × Fin l.len
/-- The streams that start with the given bytes and go on with zeros. -/
def streamsOf (x : Place → Fin 256) : Streams := fun l n i =>
  if h : n < l.items ∧ i < l.len then x ⟨l, ⟨n, h.1⟩, ⟨i, h.2⟩⟩ else 0
/-- The bytes that the solver reads at a name: those of `Raw` at the name of a batch or a pad, and the starts of the streams at
the name of a run. -/
abbrev Places (L : ℕ) : Keygen.Name → Type
  | .inl _ => Labels.Place ⊕ Signer × Fin 1025 × Fin L
  | .inr _ => Place
instance (x : Keygen.Name) : Fintype (Places L x) := by cases x <;> infer_instance
/-- The input of KMAC and the place in its output for each of these bytes. -/
def addressAt : (x : Keygen.Name) → Places L x → Bytes × ℕ
  | .inl s, u => address s u
  | .inr s, u => (input s u.1 u.2.1, u.2.2)
/-- The answer that the bytes give, in the form of `joint`. -/
def readAt : (x : Keygen.Name) → (Places L x → Fin 256) → Raw L × Keygen.KRec G
  | .inl _, b => ((fun u => b (.inl u), fun i j t => b (.inr (i, j, t))), Classical.arbitrary _)
  | .inr _, b => (Classical.arbitrary _, recordOf ι (streamsOf b))
/-- No sampler runs past the bytes. -/
def FitsAt : (x : Keygen.Name) → (Places L x → Fin 256) → Prop
  | .inl _, _ => True
  | .inr _, b => Within (streamsOf b)
/-- An answer with the entry that the games read at the name, and the other entry fixed as in `joint`. -/
def maskAt : Keygen.Name → Raw L × Keygen.KRec G → Raw L × Keygen.KRec G
  | .inl _, y => (y.1, Classical.arbitrary _)
  | .inr _, y => (Classical.arbitrary _, y.2)
section Solver
variable {O H : Type} {RO : O → Type}
/-- A call for a record whose answer is masked in this way. Other calls are passed on. -/
def masking : (x : O ⊕ H × Keygen.Name) → Prog (O ⊕ H × Keygen.Name) (Two RO fun _ => Raw L × Keygen.KRec G)
    (Two RO (fun _ => Raw L × Keygen.KRec G) x)
  | .inl y => call (R := Two RO fun _ => Raw L × Keygen.KRec G) (.inl y)
  | .inr y => maskAt y.2 <$> call (R := Two RO fun _ => Raw L × Keygen.KRec G) (.inr y)
/-- Answers a call for a record from the bytes that it asks for, and notes whether a sampler ran past them. -/
def answer : (x : O ⊕ H × Keygen.Name) → Prop →
    Prog (O ⊕ H × Bytes × ℕ) (Two RO fun _ => Fin 256) (Two RO (fun _ => Raw L × Keygen.KRec G) x × Prop)
  | .inl y, past => (·, past) <$> call (R := Two RO fun _ => Fin 256) (.inl y)
  | .inr (h, x), past =>
    let n := Fintype.equivFin (Places L x)
    (fun b => (readAt ι x (b ∘ n), past ∨ ¬ FitsAt x (b ∘ n))) <$>
      each _ fun j => call (R := Two RO fun _ => Fin 256) (.inr (h, addressAt x (n.symm j)))
/-- **The solver against KMAC.** It runs `D` once and answers its calls for records from bytes. It answers true if a sampler ran
past the bytes, and else as `D` does (`sign = true`) or the opposite (`sign = false`). -/
def toKmac (sign : Bool) (D : Prog (O ⊕ H × Keygen.Name) (Two RO fun _ => Raw L × Keygen.KRec G) Prop) :
    Prog (O ⊕ H × Bytes × ℕ) (Two RO fun _ => Fin 256) Prop :=
  (fun r => (r.1 ↔ sign) ∨ r.2) <$> D.serve (answer ι) False
end Solver
/-- The term for `K` as a PRF under many keys that stands for a term on records: the larger advantage of the two solvers. -/
def term (K : PairKey → Bytes × ℕ → Fin 256) {H : Type}
    (D : Prog (Empty ⊕ H × Keygen.Name) (Two (fun _ => Unit) fun _ => Raw L × Keygen.KRec G) Prop) : ℝ :=
  max (Common.Channels.prfMany Env.closed K (toKmac ι true D)) (Common.Channels.prfMany Env.closed K (toKmac ι false D))
/-- The term for `K` as a PRF under one key that stands for a pair of solvers `S` under `n` keys: for each sign, the sum over the keys,
in the order of their first use, of the advantage of `Channels.toOneKey` in the standard game, and the larger of the two sums. -/
def oneKey (K : PairKey → Bytes × ℕ → Fin 256) {H : Type} (n : ℕ)
    (S : Bool → Prog (Empty ⊕ H × Bytes × ℕ) (Two (fun _ => Unit) fun _ => Fin 256) Prop) : ℝ :=
  let sum (sign : Bool) := ∑ m ∈ range n, Common.prf Env.closed (fun k x => pure (K k x)) (Common.Channels.toOneKey K m (S sign))
  max (sum true) (sum false)
/-- The terms of key generation for one run with the PRF terms at `K` under one key: those of `keygenLoss`, with one term for the
shared secret and two for the pair keys, and `20 / 2^306` for the samplers. -/
def kmacLoss (K : PairKey → Bytes × ℕ → Fin 256) (c : Party) (expandA : Rho → Mat) (A : KeyProg G κ (Raw L) Prop) (d q : ℕ) : ℝ :=
  let prf := joint L K (design ι K)
  κ.fails + |κ.drawn.cca Env.closed (Keygen.toCca prf c expandA A 0)| +
    oneKey K 1 (toKmac ι · (Keygen.toPrfShared prf c expandA A)) + oneKey K 2 (toKmac ι · (Keygen.toPrfPair prf c expandA A)) +
    Keygen.slack G 1 d (q + 200 * d) + 20 / 2 ^ 306

/-! ## The claims -/
/-- **The bytes are the design's.** The bytes that the solver reads at all names of both families lie at distinct inputs and
places of `K`, so they are uniform when `K` is a random function. Each place is below 772,224 or `L`. Unless a sampler runs past
them, the bytes give the answer of `joint` at the design's records. The claim leaves out the other streams under the same keys. -/
def Exact : Prop := ∀ (G : Keygen.FieldQ) (L : ℕ) (ι : (Fin 11 → Fq) ≃ G.E),
  (Injective fun x : Σ x : Keygen.Name, Places L x => addressAt x.1 x.2) ∧
    (∀ x (u : Places L x), (addressAt x u).2 < max 772224 L) ∧
    ∀ (K : PairKey → Bytes × ℕ → Fin 256) (k : PairKey) (x : Keygen.Name),
      let b (u : Places L x) := K k (addressAt x u)
      FitsAt x b → readAt ι x b = joint L K (design ι K) k x
/-- **The solvers read one entry.** For every function, corrupt party and adversary, each PRF solver of key generation is the same
program when its answers are masked. -/
def Blind : Prop := ∀ (G : Keygen.FieldQ) (κ : Keygen.Kem) (L : ℕ) (prf : PairKey → Keygen.Name → Raw L × Keygen.KRec G) (c : Party)
    (expandA : Rho → Mat) (A : KeyProg G κ (Raw L) Prop),
  (Keygen.toPrfShared prf c expandA A).via masking = Keygen.toPrfShared prf c expandA A ∧
    (Keygen.toPrfPair prf c expandA A).via masking = Keygen.toPrfPair prf c expandA A
/-- **From records to KMAC.** For every function `K` in place of KMAC and every adversary of key generation with at most `d`
deliveries and any count of runs, each PRF term on the design's records is at most a term for `K` under many keys and
`d / 2^307`. The claim leaves out the other streams under the same keys, and counts no keys (`Keys`) and no queries (`Queries`). -/
def Keyed : Prop := ∀ (G : Keygen.FieldQ) (κ : Keygen.Kem) (L : ℕ) (ι : (Fin 11 → Fq) ≃ G.E) (K : PairKey → Bytes × ℕ → Fin 256)
    (c : Party) (expandA : Rho → Mat) (A : KeyProg G κ (Raw L) Prop) (d : ℕ),
  A.Calls (fun x => x matches .inr (.deliver ..)) d →
  let prf := joint L K (design ι K)
  |Common.Channels.prfMany Env.closed prf (Keygen.toPrfShared prf c expandA A)| ≤
      term ι K (Keygen.toPrfShared prf c expandA A) + d / 2 ^ 307 ∧
    |Common.Channels.prfMany Env.closed prf (Keygen.toPrfPair prf c expandA A)| ≤
      term ι K (Keygen.toPrfPair prf c expandA A) + d / 2 ^ 307
/-- **From many keys to one.** For every adversary of key generation that starts at most `n` runs, the solvers under the shared
secrets call at most `n` keys and those under the pair keys at most `2 n`, on every path. So each term under many keys is a sum of
that many terms under one key. The claim does not show that `2 n` is reached. -/
def Keys : Prop := ∀ (G : Keygen.FieldQ) (κ : Keygen.Kem) (L : ℕ) (ι : (Fin 11 → Fq) ≃ G.E) (K : PairKey → Bytes × ℕ → Fin 256)
    (prf : PairKey → Keygen.Name → Raw L × Keygen.KRec G) (c : Party) (expandA : Rho → Mat) (A : KeyProg G κ (Raw L) Prop) (n : ℕ),
  A.Calls (fun x => x matches .inr (.start _)) n →
  let D := Keygen.toPrfShared prf c expandA A
  let D' := Keygen.toPrfPair prf c expandA A
  (∀ sign, Common.Channels.Handles n (toKmac ι sign D) ∅ ∧ Common.Channels.Handles (2 * n) (toKmac ι sign D') ∅) ∧
    term ι K D = oneKey K n (toKmac ι · D) ∧ term ι K D' = oneKey K (2 * n) (toKmac ι · D')
/-- **From records to KMAC under one key, by runs.** For every function `K` in place of KMAC and every adversary of key generation
that starts at most `n` runs, whatever its deliveries, the PRF terms on the design's records are at most `n` and `2 n` terms for `K`
under one key, and `20 n / 2^307` each. The claim leaves out the other streams under the same keys. -/
def PerRun : Prop := ∀ (G : Keygen.FieldQ) (κ : Keygen.Kem) (L : ℕ) (ι : (Fin 11 → Fq) ≃ G.E) (K : PairKey → Bytes × ℕ → Fin 256)
    (c : Party) (expandA : Rho → Mat) (A : KeyProg G κ (Raw L) Prop) (n : ℕ),
  A.Calls (fun x => x matches .inr (.start _)) n →
  let prf := joint L K (design ι K)
  let D := Keygen.toPrfShared prf c expandA A
  let D' := Keygen.toPrfPair prf c expandA A
  |Common.Channels.prfMany Env.closed prf D| ≤ oneKey K n (toKmac ι · D) + 20 * n / 2 ^ 307 ∧
    |Common.Channels.prfMany Env.closed prf D'| ≤ oneKey K (2 * n) (toKmac ι · D') + 20 * n / 2 ^ 307
/-- **The solvers' queries.** For every adversary of key generation with at most `n` runs and `r` reads of the batches' records, the
solvers ask their challenge for at most `10,000 · 270,656` bytes for each run, and those under the pair keys for
`5,123,456 + 2050 L` more at each read. The claim leaves out their other work, and `RunReads` counts the reads that `oneRun` makes. -/
def Queries : Prop := ∀ (G : Keygen.FieldQ) (κ : Keygen.Kem) (L : ℕ) (ι : (Fin 11 → Fq) ≃ G.E)
    (prf : PairKey → Keygen.Name → Raw L × Keygen.KRec G) (c : Party) (expandA : Rho → Mat) (A : KeyProg G κ (Raw L) Prop)
    (n r : ℕ) (sign : Bool),
  A.Calls (fun x => x matches .inr (.start _)) n → A.Calls (fun x => x matches .inr (.batch ..)) r →
  (toKmac ι sign (Keygen.toPrfShared prf c expandA A)).Calls Sum.isRight (10000 * 270656 * n) ∧
    (toKmac ι sign (Keygen.toPrfPair prf c expandA A)).Calls Sum.isRight (10000 * 270656 * n + (5123456 + 2050 * L) * r)
/-- **One key asks no more.** The solver under one key asks its challenge at most as often as the solver under many keys that it
runs. The claim leaves out its table and its own values of the function under later keys. -/
def Fewer : Prop := ∀ (H K X Y : Type) [Fintype K] [Nonempty K] [Fintype Y] [Nonempty Y] (f : K → X → Y)
    (S : Prog (Empty ⊕ H × X) (Two (fun _ => Unit) fun _ => Y) Prop) (m n : ℕ),
  S.Calls Sum.isRight n → (Common.Channels.toOneKey f m S).Calls Sum.isRight n
/-- **The reads of the batches.** For every program with at most `N` asks that read seeds, the batches read at most `67 N` seeds and
`2 N` pads under the honest pair's key, on every path. The claim leaves out the records under the keys of the corrupt party, which
are values of `Fw` and no calls. -/
def AskReads : Prop := ∀ [EarlyRule] (H : Bytes → Out) (expandA : Rho → Mat) (F : Field₂) (M : EtaMac) (L : ℕ) (C : Wire.Code F M L)
    (Fw : PairKey → Sid → Wire.Record F M L) (c : Party) (O α : Type) (RO : O → Type) (a : Rho × Mat) (s : Pair)
    (piece : Party → ModPair) (keys : Party → PairKey)
    (p : Prog (O ⊕ BatchCall F M (.plain H expandA)) (Two RO (BatchReply F M (.plain H expandA))) α) (N : ℕ),
  p.Calls (Sum.elim (fun _ => false) (Wire.back FAsk.isRead)) N →
  let P := batches c Fw H expandA C a s piece keys p
  P.Calls (· matches .inr (.inl _)) (67 * N) ∧ P.Calls (· matches .inr (.inr _)) (2 * N)
/-- **The reads after a hand-over.** Take any runs of key generation, and a class `o` of their calls in which a read of bytes counts once
at most and a read of a pair key does not count. For every second stage that makes no call of this class itself and at most `N` asks
that read seeds, the hand-over and the batches make at most `138 N + 2` calls of the class. The claim holds whatever test follows the
second stage, and leaves out the first stage. -/
def HandedReads : Prop := ∀ [EarlyRule] (H : Bytes → Out) (expandA : Rho → Mat) (F : Field₂) (M : EtaMac) (e : B32 ≃ F.E)
    (e' : B32 ≃ M.F) (L : ℕ) (C : Wire.Code F M L) (Fw : PairKey → Sid → Wire.Record F M L) (c : Party) (X : Runs L) (o : X.O → Bool)
    (α : Type) (k : ℕ) (u v : Keygen.Share) (p : BothProg X F M (.plain H expandA) α) (N : ℕ),
  (∀ k i j s, (X.bytes k i j s).Calls o 1) → (∀ k i, (X.link k i).Calls o 0) → p.Calls (Sum.elim o fun _ => false) 0 →
  p.Calls (Sum.elim (fun _ => false) (Wire.back FAsk.isRead)) N → (handed c e e' Fw H expandA C k u v p).Calls o (138 * N + 2)
/-- **The reads of one run.** For every forger of the whole with at most `N` asks that read seeds, the adversary for one run asks for
at most `138 N + 2` records of batches: those of both honest parties at each read, and two at the hand-over. The claim counts
asks, and `Total` counts their bytes. -/
def RunReads : Prop := ∀ [EarlyRule] (H : Bytes → Out) (expandA : Rho → Mat) (G : Keygen.FieldQ) (κ : Keygen.Kem) (F : Field₂)
    (M : EtaMac) (e : B32 ≃ F.E) (e' : B32 ≃ M.F) (L : ℕ) (C : Wire.Code F M L) (Fw : PairKey → Sid → Wire.Record F M L)
    (prf : PairKey → Keygen.Name → Raw L × Keygen.KRec G) (c : Party) (strong : Bool)
    (B : Forger (linked G κ L) F M (.plain H expandA)) (j N : ℕ), B.BatchCalls (Wire.back FAsk.isRead) N →
  (oneRun c e e' Fw prf expandA H C strong j B).Calls (fun x => x matches .inr (.batch ..)) (138 * N + 2)
/-- **The queries in the forgery bounds.** Take a forger of the whole with the budget `b`, and any run. Each solver under one key that
`kmacLoss` names asks its challenge for at most `10,000 · 270,656` bytes, and those for the pair keys for the bytes of
`138 b.reads + 2` records of batches more. The claim leaves out the values of `K` that a solver computes itself, its own draws and
its tables. -/
def Total : Prop := ∀ [EarlyRule] (H : Bytes → Out) (expandA : Rho → Mat) (G : Keygen.FieldQ) (κ : Keygen.Kem) (F : Field₂)
    (M : EtaMac) (e : B32 ≃ F.E) (e' : B32 ≃ M.F) (L : ℕ) (C : Wire.Code F M L) (ι : (Fin 11 → Fq) ≃ G.E)
    (K : PairKey → Bytes × ℕ → Fin 256) (c : Party) (strong : Bool) (B : Forger (linked G κ L) F M (.plain H expandA)) (j : ℕ)
    (b : Budget) (sign : Bool) (m : ℕ), B.Within b →
  let prf := joint L K (design ι K)
  let A := oneRun c e e' (Labels.wireDesign e e' L K) prf expandA H C strong j B
  (Common.Channels.toOneKey K m (toKmac ι sign (Keygen.toPrfShared prf c expandA A))).Calls Sum.isRight (10000 * 270656) ∧
    (Common.Channels.toOneKey K m (toKmac ι sign (Keygen.toPrfPair prf c expandA A))).Calls Sum.isRight
      (10000 * 270656 + (5123456 + 2050 * L) * (138 * b.reads + 2))
/-- **Unforgeability of the whole, with the PRF terms at `K`**, ordinary game: the bound of `Whole.Unforgeable` at the design's
records, with `kmacLoss` in place of `keygenLoss`. It leaves out what that claim leaves out, but for the step to KMAC's streams. The links
of key generation are ideal. -/
def UnforgeableAt (K : PairKey → Bytes × ℕ → Fin 256) : Prop := ∀ [EarlyRule] (H : Bytes → Out) (expandA : Rho → Mat)
    (G : Keygen.FieldQ) (κ : Keygen.Kem) (F : Field₂) (M : EtaMac) (e : B32 ≃ F.E) (e' : B32 ≃ M.F) (L : ℕ) (C : Wire.Code F M L)
    (ι : (Fin 11 → Fq) ≃ G.E) (c : Party)
    (B : Forger (linked G κ L) F M (.plain H expandA)) (J : Finset ℕ) (d q m r N P : ℕ) (b : Budget),
  2 ^ 16 < Fintype.card G.E → B.Generates d q → B.Counts m r → B.Within b → B.Requests N → 6 ≤ P →
  let W : World := .plain H expandA
  let Fw := Labels.wireDesign e e' L K
  let prf := joint L K (design ι K)
  let B' (j : ℕ) := toOnline W (corrupt c)
    (sim W (corrupt c) (Wire.seeds Fw) (Wire.toLink (corrupt c) C Fw (bytesAt c prf expandA H j B)))
  let w (D : W.Distinguisher (Vec 6 Fq)) := W.mlwe65 (Ladder.widenM widening D)
  chance c e e' Fw prf H expandA C false J B ≤
    ∑ j ∈ J, (W.euf65 true P (toStock W P (B' j)) +
      ∑ τ ∈ range N, (w (detachTest W false (B' j) τ) - w (detachTest W true (B' j) τ) + w (maskTest W P N (B' j) τ)) +
      N * (𝔼 rho, min 1 (7 / 4 * Regularity.fine (expandA rho))) + N / 2 ^ 299 + N * M.forgery + engineLoss F b m r +
      kmacLoss ι K c expandA (oneRun c e e' Fw prf expandA H C false j B) d q)
/-- **The same for the strong game**, from `Whole.StrongUnforgeable`. -/
def StrongUnforgeableAt (K : PairKey → Bytes × ℕ → Fin 256) : Prop := ∀ [EarlyRule] (H : Bytes → Out) (expandA : Rho → Mat)
    (G : Keygen.FieldQ) (κ : Keygen.Kem) (F : Field₂) (M : EtaMac) (e : B32 ≃ F.E) (e' : B32 ≃ M.F) (L : ℕ) (C : Wire.Code F M L)
    (ι : (Fin 11 → Fq) ≃ G.E) (c : Party)
    (B : Forger (linked G κ L) F M (.plain H expandA)) (J : Finset ℕ) (d q m r N P : ℕ) (b : Budget),
  2 ^ 16 < Fintype.card G.E → B.Generates d q → B.Counts m r → B.Within b → B.Requests N → 6 ≤ P →
  let W : World := .plain H expandA
  let Fw := Labels.wireDesign e e' L K
  let prf := joint L K (design ι K)
  let B' (j : ℕ) := toOnline W (corrupt c)
    (sim W (corrupt c) (Wire.seeds Fw) (Wire.toLink (corrupt c) C Fw (bytesAt c prf expandA H j B)))
  let w (D : W.Distinguisher (Vec 6 Fq)) := W.mlwe65 (Ladder.widenM widening D)
  chance c e e' Fw prf H expandA C true J B ≤
    ∑ j ∈ J, (W.suf65 true P (toStock W P (B' j)) +
      ∑ τ ∈ range N, (w (strongDetachTest W false (B' j) τ) - w (strongDetachTest W true (B' j) τ) +
        w (nearTest W N (B' j) τ) + w (strongMaskTest W P N (B' j) τ)) +
      N * (𝔼 rho, min 1 (7 / 4 * Regularity.fine (expandA rho))) + N / 2 ^ 299 + N * Nunatak.count + N * P / 2 ^ 25600 +
      N * M.forgery + engineLoss F b m r + kmacLoss ι K c expandA (oneRun c e e' Fw prf expandA H C true j B) d q)
/-- **The ordinary bound for every function in place of KMAC.** -/
def Unforgeable : Prop := ∀ K, UnforgeableAt K
/-- **The strong bound for every function in place of KMAC.** -/
def StrongUnforgeable : Prop := ∀ K, StrongUnforgeableAt K
/-- **Both bounds at KMACXOF256**, as `Labels.kmac` gives it. The digests and MACs stay random oracles. -/
def AtKmac : Prop := UnforgeableAt Labels.kmac ∧ StrongUnforgeableAt Labels.kmac
end Nunatak.Whole.Kmac
