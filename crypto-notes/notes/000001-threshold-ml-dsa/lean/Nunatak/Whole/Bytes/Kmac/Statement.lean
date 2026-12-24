import Nunatak.Whole.Bytes.Statement
import Nunatak.Whole.Kmac.Statement
/-! # Nunatak as a whole over bytes, with the PRF terms for the streams at KMAC

`Whole.Bytes` pays two terms for `joint L K kg` in each run. This file gives `kg` as the design reads it from streams of `K`: the record
of key generation as in `Whole.Kmac`, and for each of the 27 places of a message the key of the links' MAC and the pad. It takes
both terms to `K` as a PRF under one key, and states the bounds of `Whole.Bytes` with them. `K` is a function from a key, an input and
a place to a byte, and the design's is `Labels.kmac`. A lemma of the tie to the code shows that the code reads `design` at `Labels.kmac`,
label by label, if its call for a stream is KMAC, `ι` takes its eleven values as coefficients, and the names of pads have 64 bytes
(`Refine.Nunatak.Joined.expands_design`).

**The uses of KMAC**, and what each costs.

* The streams under the honest pair's shared secret and pair key: the terms for `K`.
* The links' MAC, under keys that are outputs of `K`: a term of its own as a PRF. `Mac` is any function here, and the design's is
  KMACXOF256 under another customization string.
* The digests, the keyed hashes of the openings and the MACs of the batches, under keys that come from `K`: random oracles apart
  from `K` and from `Mac`, with no term. In the design the keyed hash of an opening is the links' MAC under another label and key.
* The MAC of signing: the link is ideal, with no term (`Whole.Bytes`).
* The streams under a party's own seed, for its coins of ML-KEM and its fresh string, and the stream under a pair key for the hedge
  of a signer's fresh string: uniform draws, with no term.
* The digest that makes a party's own seed, under the lasting secret of its identity. This key does not come from `K` and serves all
  runs. The model has no such key, and no term.

**The solver.** The two solvers of key generation's byte game read the batches' bytes at the name of a batch, and the record with
the links' keys and pads at a name of key generation (`Blind`). `toKmac` runs such a solver once. At a call for a record it asks
for the bytes that the record reads, and it answers true if a sampler runs past them. The terms of key generation are absolute
values, so each has two solvers, and `term` is the larger advantage.

**Keys.** `term` is for a PRF under many keys. As in `Whole.Kmac`, `n` runs have at most `n` shared secrets and `2 n` pair keys (`Keys`),
so a run costs three terms of the standard game under one key. The solver against the MAC asks for at most 28 tags in a run
(`Bytes.FewTags`), so its term is a sum of 28 such terms.

**The claims.** `Exact` ties the bytes to the design's records. `Terms`, `Keys`, `PerRun` and `Queries` hold for any count of runs.
`Keyed` compares the terms for one run, under many keys. At one run that form differs from the one under one key by the samplers'
term alone (`Gap`), and the tie to the code has a bound in each form. `Realizes` and `Unforgeable` are those of `Whole.Bytes` with all PRF
terms under one key, and `AtKmac` is the second at KMACXOF256. `RunReads` counts the records that the batches read, and `Total` counts the
queries of each PRF solver that these bounds name.

**Sizes.** A delivery reads at most 1,000 records at names of key generation, and six samplers of a record run past their bytes
with chance at most `2^-320` each. So each term costs at most `d / 2^307` for `d` deliveries, and `20 / 2^307` in a run. At `2^64`
deliveries and `2^128` calls, the terms of key generation that are numbers sum to about `2^-119` in a run (`Bytes.Witness.slack_design`, and
ML-KEM-1024's failure at `2^-174.8`). The assumption needs outputs of `K` up to 772,224, `L` or `L'` bytes, whichever is most (`Exact`).
If a search for the key is the best attack on KMAC, which is a heuristic, the 31 PRF terms of a run are about `31 T / 2^256`, where `T`
is the work of a solver and not of the forger. As `Whole.Kmac` explains, each solver draws `2^29` bytes at a new call of the engine's weights
or coins, so `2^128` such calls give `T = 2^157` bytes. The 31 terms then lie within a bit below `2^-94`, or `2^-101` by blocks of 136 bytes
(`Whole.Kmac.Witness.work`), against `2^-123` at `T = 2^128`. At these sizes the slips' `2^-65.6` still leads them.

**Cost.** `toKmac` keeps no table of bytes, and makes one call for each. At a name of key generation it asks for 270,656 bytes of
the record, 864 bytes of keys and `27 L'` bytes of pads, of which the game uses one field (`Queries`). That is 1,203,803 bytes at
`L' = 34,529`, up to `2^30.2` for a delivery and `2^34.5` for a run (`Witness.sizes`). At the name of a batch it asks as in `Whole.Kmac`, and
an ask that reads seeds reads at most 138 records of batches (`RunReads`). At `L = 350,053` that is `2^29.4` bytes for a read
(`Whole.Kmac.Witness.sizes`), and `2^100.5` in all for `2^64` asks, which stand for `2^58` runs of batches and at most `2^63` attempts, or `2^64`
beside a corrupt signer, at the sizes of `Whole.Statement`. One call of the XOF for each of the 76 streams at a name of key generation, or of the 2,514 at the name of a
batch, would serve all of its places. The solver under one key runs `toKmac` and asks no more (`Total`).

These counts are of queries to the challenge alone. Each of the 28 solvers against the MAC asks for few tags, but it draws and keeps a
whole record at each new name that the batches read, by reading up to 69 records for an ask, or `2^99.5` bytes for `2^64` asks
(`Witness.beside`). The solver for the second pair key keeps a table of that size, of the bytes that it draws for the first. The solvers
compute `K` themselves under all other keys, where the samplers have no cap, as `Whole.Kmac` explains.

The tie to the code takes pads of `L' = 65,536` and `L = 2^20` bytes, which give 2,040,992 bytes for a record, `2^35.3` for a run and `2^102.1`
for `2^64` asks (`Witness.figures`). It counts three asks for each call of a batch, so `2^64` calls would give `2^103.7`. Its bounds hold
under `2^20` calls of the parties, where the count is `2^59.7` (`Witness.beside`). It pays the 31 terms twice, the second time on an
adversary other than `oneRun`. `RunReads` and `Total` do not reach that adversary. The tie counts its reads by `Whole.Kmac.HandedReads`
(`Refine.Nunatak.joinedForgedReads`), and the queries of its solvers (`Refine.Nunatak.joinedQueries`). At the tie's counts the slips are small, so under the heuristic above its 62 terms
pass its terms that are numbers in each run: `2^-93` by bytes and `2^-100` by blocks at `2^128` calls, against `2^-103.5`. Its terms for the
MAC of signing, for the stock forger and for MLWE are larger.

**Controls.** Programs with one call show that the term under one key sees a weak byte of a batch's seeds or pads (`batch_caught`) and a
weak key of the links' MAC (`weak_link_one_key`), and that the test of the samplers is exact (`touch_tests`). Adversaries of key
generation drive the two terms for `K` close to 1 for weak functions (`pair_caught`, `shared_caught`), and the sum of the 28 terms for a
constant MAC (`mac_caught`), with one tag. No control runs on `oneRun`.

**What is not covered.** The uses of KMAC above that have no term, running time, and all that `Whole.Bytes` lists as not covered. -/
noncomputable section
namespace Nunatak.Whole.Bytes.Kmac
open Classical Finset Function Common Nunatak.Protocol Nunatak.Engine
open Nunatak.Engine.Labels (Flow ascii bytesOf bitsAt)
open Nunatak.Whole.Kmac (recordOf streamsOf Within oneKey)
open Fips204.Keccak (leftEncode)
open scoped BigOperators
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000

/-! ## The design's records -/
/-- The label of the pads, or of the keys of the links' MAC. -/
def text (pad : Bool) : String := if pad then "nunatak/keygen-pad" else "nunatak/keygen-link"
/-- The input of KMAC for a name, one of these labels and the place of a message, in the form of Labels.input. The item number
of round r and sender i is 3 r + i. -/
def input (s : Keygen.Str64) (pad : Bool) (p : Keygen.Wire.Place) : Bytes :=
  bytesOf (n := 64) s ++ leftEncode (ascii (text pad)).length ++ ascii (text pad) ++
    (List.range 4).map fun i => .ofNat 256 ((3 * p.1.val + p.2.val) / 256 ^ i)
variable {G : Keygen.FieldQ} {κ : Keygen.Kem} {L : ℕ} (L' : ℕ) (ι : (Fin 11 → Fq) ≃ G.E)
/-- The keys and pads of the links: the first 32 bytes of one stream and the first L' bytes of the other. -/
def linksOf (str : Bool → Keygen.Wire.Place → Flow) : Keygen.Wire.Link L' :=
  (fun p => bitsAt (str false p) 0 256, fun p t => str true p t)
/-- **The design's records of key generation over bytes**, over a function K in place of KMAC. -/
def design (K : PairKey → Bytes × ℕ → Fin 256) (k : PairKey) (s : Keygen.Str64) : Keygen.Wire.Link L' × Keygen.KRec G :=
  (linksOf L' fun b p i => K k (input s b p, i), Whole.Kmac.design ι K k s)

/-! ## The solver -/
/-- The bytes that the solver reads at a name: those of Whole.Kmac, and at a name of key generation the keys and pads too. -/
abbrev Places (L L' : ℕ) : Keygen.Name → Type
  | .inl s => Whole.Kmac.Places L (.inl s)
  | .inr _ => Whole.Kmac.Place ⊕ Keygen.Wire.Place × (Fin 32 ⊕ Fin L')
instance (x : Keygen.Name) : Fintype (Places L L' x) := by cases x <;> infer_instance
variable {L'}
/-- The input of KMAC and the place in its output for each of these bytes. -/
def addressAt : (x : Keygen.Name) → Places L L' x → Bytes × ℕ
  | .inl s, u => address s u
  | .inr s, .inl u => (Whole.Kmac.input s u.1 u.2.1, u.2.2)
  | .inr s, .inr (p, .inl t) => (input s false p, t)
  | .inr s, .inr (p, .inr t) => (input s true p, t)
/-- The streams of the links that start with the given bytes and go on with zeros. -/
def linkStreams (b : Keygen.Wire.Place × (Fin 32 ⊕ Fin L') → Fin 256) : Bool → Keygen.Wire.Place → Flow
  | false, p, i => if h : i < 32 then b (p, .inl ⟨i, h⟩) else 0
  | true, p, i => if h : i < L' then b (p, .inr ⟨i, h⟩) else 0
/-- The answer that the bytes give, in the form of joint. -/
def readAt : (x : Keygen.Name) → (Places L L' x → Fin 256) → Both L L' × Keygen.KRec G
  | .inl _, b => (((fun u => b (.inl u), fun i j t => b (.inr (i, j, t))), Classical.arbitrary _), Classical.arbitrary _)
  | .inr _, b => ((Classical.arbitrary _, linksOf L' (linkStreams fun u => b (.inr u))), recordOf ι (streamsOf fun u => b (.inl u)))
/-- No sampler runs past the bytes. -/
def FitsAt : (x : Keygen.Name) → (Places L L' x → Fin 256) → Prop
  | .inl _, _ => True
  | .inr _, b => Within (streamsOf fun u => b (.inl u))
/-- An answer with the entries that the games read at the name, and the others fixed as in joint. -/
def maskAt : Keygen.Name → Both L L' × Keygen.KRec G → Both L L' × Keygen.KRec G
  | .inl _, y => ((y.1.1, Classical.arbitrary _), Classical.arbitrary _)
  | .inr _, y => ((Classical.arbitrary _, y.1.2), y.2)
section Solver
variable {O H : Type} {RO : O → Type}
/-- A call for a record whose answer is masked in this way. Other calls are passed on. -/
def masking : (x : O ⊕ H × Keygen.Name) → Prog (O ⊕ H × Keygen.Name) (Two RO fun _ => Both L L' × Keygen.KRec G)
    (Two RO (fun _ => Both L L' × Keygen.KRec G) x)
  | .inl y => call (R := Two RO fun _ => Both L L' × Keygen.KRec G) (.inl y)
  | .inr y => maskAt y.2 <$> call (R := Two RO fun _ => Both L L' × Keygen.KRec G) (.inr y)
/-- Answers a call for a record from the bytes that it asks for, and notes whether a sampler ran past them. -/
def answer : (x : O ⊕ H × Keygen.Name) → Prop →
    Prog (O ⊕ H × Bytes × ℕ) (Two RO fun _ => Fin 256) (Two RO (fun _ => Both L L' × Keygen.KRec G) x × Prop)
  | .inl y, past => (·, past) <$> call (R := Two RO fun _ => Fin 256) (.inl y)
  | .inr (h, x), past =>
    let n := Fintype.equivFin (Places L L' x)
    (fun b => (readAt ι x (b ∘ n), past ∨ ¬ FitsAt x (b ∘ n))) <$>
      each _ fun j => call (R := Two RO fun _ => Fin 256) (.inr (h, addressAt x (n.symm j)))
/-- **The solver against KMAC.** It runs S once and answers its calls for records from bytes. It answers true if a sampler ran
past the bytes, and else as S does (sign = true) or the opposite (sign = false). -/
def toKmac (sign : Bool) (S : Prog (O ⊕ H × Keygen.Name) (Two RO fun _ => Both L L' × Keygen.KRec G) Prop) :
    Prog (O ⊕ H × Bytes × ℕ) (Two RO fun _ => Fin 256) Prop :=
  (fun r => (r.1 ↔ sign) ∨ r.2) <$> S.serve (answer ι) False
end Solver
/-- The term for K as a PRF under many keys that stands for a term on records: the larger advantage of the two solvers. -/
def term (K : PairKey → Bytes × ℕ → Fin 256) {H : Type}
    (S : Prog (Empty ⊕ H × Keygen.Name) (Two (fun _ => Unit) fun _ => Both L L' × Keygen.KRec G) Prop) : ℝ :=
  max (Common.Channels.prfMany Env.closed K (toKmac ι true S)) (Common.Channels.prfMany Env.closed K (toKmac ι false S))
/-- The terms of key generation over bytes for one run with both PRF terms at K under many keys: those of keygenLoss, and
d / 2^306 for the samplers, for d deliveries. -/
def kmacLoss (K : PairKey → Bytes × ℕ → Fin 256) (c : Party) (D : Keygen.Wire.Code G L') (nm : Keygen.Str64 → Bytes → Keygen.Str64)
    (Mac : Keygen.Str32 → Bytes → Keygen.Wire.Tag) (expandA : Rho → Mat) (A : Keygen.Wire.Adversary G κ (Raw L)) (d q : ℕ) : ℝ :=
  let prf := joint L K (design L' ι K)
  κ.fails + |κ.drawn.cca .closed (Keygen.Wire.toCca D nm Mac prf c expandA A 0)| +
    term ι K (Keygen.Wire.toPrfShared D nm Mac prf c expandA A) + term ι K (Keygen.Wire.toPrfPair D nm Mac prf c expandA A) +
    |Channels.prfMany (O := Empty) (RO := fun _ => Unit) .closed Mac (Keygen.Wire.toPrfMac D nm Mac prf c expandA A)| +
    d / 2 ^ 256 + Keygen.slack G 1 d (q + 301 * d) + d / 2 ^ 306
/-- The same terms with each PRF term under one key: one for the shared secret, two for the pair keys and 28 for the links' MAC,
and 20 / 2^306 for the samplers. -/
def oneKeyLoss (K : PairKey → Bytes × ℕ → Fin 256) (c : Party) (D : Keygen.Wire.Code G L') (nm : Keygen.Str64 → Bytes → Keygen.Str64)
    (Mac : Keygen.Str32 → Bytes → Keygen.Wire.Tag) (expandA : Rho → Mat) (A : Keygen.Wire.Adversary G κ (Raw L)) (d q : ℕ) : ℝ :=
  let prf := joint L K (design L' ι K)
  κ.fails + |κ.drawn.cca .closed (Keygen.Wire.toCca D nm Mac prf c expandA A 0)| +
    oneKey K 1 (toKmac ι · (Keygen.Wire.toPrfShared D nm Mac prf c expandA A)) +
    oneKey K 2 (toKmac ι · (Keygen.Wire.toPrfPair D nm Mac prf c expandA A)) +
    |∑ m ∈ range 28, Common.prf .closed (fun k x => pure (Mac k x))
      (Channels.toOneKey Mac m (Keygen.Wire.toPrfMac D nm Mac prf c expandA A))| +
    d / 2 ^ 256 + Keygen.slack G 1 d (q + 301 * d) + 20 / 2 ^ 306

/-! ## The claims -/
/-- **The bytes are the design's.** The bytes that the solver reads at all names lie at distinct inputs and places of K. Each place
is below 772,224, L or L'. Unless a sampler runs past them, the bytes give the answer of joint at the design's records. The claim
leaves out the hedge's stream under the same keys. -/
def Exact : Prop := ∀ (G : Keygen.FieldQ) (L L' : ℕ) (ι : (Fin 11 → Fq) ≃ G.E),
  (Injective fun x : Σ x : Keygen.Name, Places L L' x => addressAt x.1 x.2) ∧
    (∀ x (u : Places L L' x), (addressAt x u).2 < max 772224 (max L L')) ∧
    ∀ (K : PairKey → Bytes × ℕ → Fin 256) (k : PairKey) (x : Keygen.Name),
      let b (u : Places L L' x) := K k (addressAt x u)
      FitsAt x b → readAt ι x b = joint L K (design L' ι K) k x
/-- **The solvers skip the fixed entries.** Each of the two PRF solvers on records in key generation's byte game is the same program when its answers are
masked. -/
def Blind : Prop := ∀ (G : Keygen.FieldQ) (κ : Keygen.Kem) (L L' : ℕ) (D : Keygen.Wire.Code G L')
    (nm : Keygen.Str64 → Bytes → Keygen.Str64) (Mac : Keygen.Str32 → Bytes → Keygen.Wire.Tag)
    (prf : PairKey → Keygen.Name → Both L L' × Keygen.KRec G) (c : Party) (expandA : Rho → Mat)
    (A : Keygen.Wire.Adversary G κ (Raw L)),
  (Keygen.Wire.toPrfShared D nm Mac prf c expandA A).via masking = Keygen.Wire.toPrfShared D nm Mac prf c expandA A ∧
    (Keygen.Wire.toPrfPair D nm Mac prf c expandA A).via masking = Keygen.Wire.toPrfPair D nm Mac prf c expandA A
/-- **From records to KMAC, term by term.** For every function K in place of KMAC and every adversary of key generation's byte game
with at most d deliveries and any count of runs, each PRF term on the design's records is at most a term for K under many keys
and d / 2^307. The claim counts no keys and no queries. -/
def Terms : Prop := ∀ (G : Keygen.FieldQ) (κ : Keygen.Kem) (L L' : ℕ) (ι : (Fin 11 → Fq) ≃ G.E) (D : Keygen.Wire.Code G L')
    (nm : Keygen.Str64 → Bytes → Keygen.Str64) (Mac : Keygen.Str32 → Bytes → Keygen.Wire.Tag)
    (K : PairKey → Bytes × ℕ → Fin 256) (c : Party) (expandA : Rho → Mat) (A : Keygen.Wire.Adversary G κ (Raw L)) (d : ℕ),
  A.Calls (fun x => x matches .inr (.deliver ..)) d →
  let prf := joint L K (design L' ι K)
  let S := Keygen.Wire.toPrfShared D nm Mac prf c expandA A
  let S' := Keygen.Wire.toPrfPair D nm Mac prf c expandA A
  |Channels.prfMany .closed prf S| ≤ term ι K S + d / 2 ^ 307 ∧ |Channels.prfMany .closed prf S'| ≤ term ι K S' + d / 2 ^ 307
/-- **The same for the terms of one run.** With at most d deliveries, keygenLoss at the design's records is at most kmacLoss. Both
are the forms for an adversary that starts one run, and the terms for K are under many keys. -/
def Keyed : Prop := ∀ (G : Keygen.FieldQ) (κ : Keygen.Kem) (L L' : ℕ) (ι : (Fin 11 → Fq) ≃ G.E) (D : Keygen.Wire.Code G L')
    (nm : Keygen.Str64 → Bytes → Keygen.Str64) (Mac : Keygen.Str32 → Bytes → Keygen.Wire.Tag)
    (K : PairKey → Bytes × ℕ → Fin 256) (c : Party) (expandA : Rho → Mat) (A : Keygen.Wire.Adversary G κ (Raw L)) (d q : ℕ),
  A.Calls (fun x => x matches .inr (.deliver ..)) d →
  keygenLoss c D nm Mac (joint L K (design L' ι K)) expandA A d q ≤ kmacLoss ι K c D nm Mac expandA A d q
/-- **From many keys to one.** For every adversary of the byte game that starts at most n runs, the solvers under the shared secrets
call at most n keys and those under the pair keys at most 2 n, on every path. So each term under many keys is a sum of that many
terms under one key. The claim does not show that 2 n is reached. -/
def Keys : Prop := ∀ (G : Keygen.FieldQ) (κ : Keygen.Kem) (L L' : ℕ) (ι : (Fin 11 → Fq) ≃ G.E) (D : Keygen.Wire.Code G L')
    (nm : Keygen.Str64 → Bytes → Keygen.Str64) (Mac : Keygen.Str32 → Bytes → Keygen.Wire.Tag)
    (K : PairKey → Bytes × ℕ → Fin 256) (prf : PairKey → Keygen.Name → Both L L' × Keygen.KRec G) (c : Party) (expandA : Rho → Mat)
    (A : Keygen.Wire.Adversary G κ (Raw L)) (n : ℕ),
  A.Calls (fun x => x matches .inr (.start _)) n →
  let S := Keygen.Wire.toPrfShared D nm Mac prf c expandA A
  let S' := Keygen.Wire.toPrfPair D nm Mac prf c expandA A
  (∀ sign, Channels.Handles n (toKmac ι sign S) ∅ ∧ Channels.Handles (2 * n) (toKmac ι sign S') ∅) ∧
    term ι K S = oneKey K n (toKmac ι · S) ∧ term ι K S' = oneKey K (2 * n) (toKmac ι · S')
/-- **From records to KMAC under one key, by runs.** For every adversary of the byte game that starts at most n runs, whatever its
deliveries, the PRF terms on the design's records are at most n and 2 n terms for K under one key, and 20 n / 2^307 each. -/
def PerRun : Prop := ∀ (G : Keygen.FieldQ) (κ : Keygen.Kem) (L L' : ℕ) (ι : (Fin 11 → Fq) ≃ G.E) (D : Keygen.Wire.Code G L')
    (nm : Keygen.Str64 → Bytes → Keygen.Str64) (Mac : Keygen.Str32 → Bytes → Keygen.Wire.Tag)
    (K : PairKey → Bytes × ℕ → Fin 256) (c : Party) (expandA : Rho → Mat) (A : Keygen.Wire.Adversary G κ (Raw L)) (n : ℕ),
  A.Calls (fun x => x matches .inr (.start _)) n →
  let prf := joint L K (design L' ι K)
  let S := Keygen.Wire.toPrfShared D nm Mac prf c expandA A
  let S' := Keygen.Wire.toPrfPair D nm Mac prf c expandA A
  |Channels.prfMany .closed prf S| ≤ oneKey K n (toKmac ι · S) + 20 * n / 2 ^ 307 ∧
    |Channels.prfMany .closed prf S'| ≤ oneKey K (2 * n) (toKmac ι · S') + 20 * n / 2 ^ 307
/-- **The solvers' queries.** For every adversary of the byte game with at most n runs and r reads of the batches' records, the
solvers ask their challenge for the bytes of at most 20,000 records for each run, and those under the pair keys for
5,123,456 + 2050 L bytes more at each read. The claim leaves out their other work, and RunReads counts the reads of oneRun. -/
def Queries : Prop := ∀ (G : Keygen.FieldQ) (κ : Keygen.Kem) (L L' : ℕ) (ι : (Fin 11 → Fq) ≃ G.E) (D : Keygen.Wire.Code G L')
    (nm : Keygen.Str64 → Bytes → Keygen.Str64) (Mac : Keygen.Str32 → Bytes → Keygen.Wire.Tag)
    (prf : PairKey → Keygen.Name → Both L L' × Keygen.KRec G) (c : Party) (expandA : Rho → Mat)
    (A : Keygen.Wire.Adversary G κ (Raw L)) (n r : ℕ) (sign : Bool),
  A.Calls (fun x => x matches .inr (.start _)) n → A.Calls (fun x => x matches .inr (.batch ..)) r →
  let runs := (270656 + 864 + 27 * L') * (20000 * n)
  (toKmac ι sign (Keygen.Wire.toPrfShared D nm Mac prf c expandA A)).Calls Sum.isRight runs ∧
    (toKmac ι sign (Keygen.Wire.toPrfPair D nm Mac prf c expandA A)).Calls Sum.isRight (runs + (5123456 + 2050 * L) * r)
/-- **The two forms at one run.** For an adversary that starts at most one run, the terms under one key equal those under many keys
but for the samplers' term. So the form under many keys holds the same 31 terms under one key. The claim bounds no forgery. -/
def Gap : Prop := ∀ (G : Keygen.FieldQ) (κ : Keygen.Kem) (L L' : ℕ) (ι : (Fin 11 → Fq) ≃ G.E) (D : Keygen.Wire.Code G L')
    (nm : Keygen.Str64 → Bytes → Keygen.Str64) (Mac : Keygen.Str32 → Bytes → Keygen.Wire.Tag)
    (K : PairKey → Bytes × ℕ → Fin 256) (c : Party) (expandA : Rho → Mat) (A : Keygen.Wire.Adversary G κ (Raw L)) (d q : ℕ),
  A.Calls (fun x => x matches .inr (.start _)) 1 →
  oneKeyLoss ι K c D nm Mac expandA A d q = kmacLoss ι K c D nm Mac expandA A d q - d / 2 ^ 306 + 20 / 2 ^ 306
/-- **The reads of one run.** For every forger of the whole over bytes with at most N asks that read seeds, the adversary for one
run asks for at most 138 N + 2 records of batches, as in Whole.Kmac. The claim counts asks, and Total counts their bytes. -/
def RunReads : Prop := ∀ [EarlyRule] (H : Bytes → Out) (expandA : Rho → Mat) (G : Keygen.FieldQ) (κ : Keygen.Kem) (F : Field₂)
    (M : EtaMac) (e : B32 ≃ F.E) (e' : B32 ≃ M.F) (L L' : ℕ) (C : Wire.Code F M L) (D : Keygen.Wire.Code G L')
    (nm : Keygen.Str64 → Bytes → Keygen.Str64) (Mac : Keygen.Str32 → Bytes → Keygen.Wire.Tag)
    (Fw : PairKey → Sid → Wire.Record F M L) (prf : PairKey → Keygen.Name → Both L L' × Keygen.KRec G) (c : Party)
    (strong : Bool) (B : Forger (wired G κ L L') F M (.plain H expandA)) (j N : ℕ), B.BatchCalls (Wire.back FAsk.isRead) N →
  (oneRun c e e' Fw D nm Mac prf expandA H C strong j B).Calls (fun x => x matches .inr (.batch ..)) (138 * N + 2)
/-- **The queries in the forgery bounds.** Take a forger of the whole over bytes with the budget b, and any run. Each solver against K
under one key that oneKeyLoss names asks its challenge for the bytes of at most 20,000 records of key generation, and those for the
pair keys for the bytes of 138 b.reads + 2 records of batches more. Each solver against the links' MAC asks for at most 28 tags. The
claim leaves out the values of K and of the MAC that a solver computes itself, its own draws and its tables. -/
def Total : Prop := ∀ [EarlyRule] (H : Bytes → Out) (expandA : Rho → Mat) (G : Keygen.FieldQ) (κ : Keygen.Kem) (F : Field₂)
    (M : EtaMac) (e : B32 ≃ F.E) (e' : B32 ≃ M.F) (L L' : ℕ) (C : Wire.Code F M L) (D : Keygen.Wire.Code G L')
    (nm : Keygen.Str64 → Bytes → Keygen.Str64) (Mac : Keygen.Str32 → Bytes → Keygen.Wire.Tag)
    (K : PairKey → Bytes × ℕ → Fin 256) (ι : (Fin 11 → Fq) ≃ G.E) (c : Party) (strong : Bool)
    (B : Forger (wired G κ L L') F M (.plain H expandA)) (j : ℕ) (b : Budget) (sign : Bool) (m : ℕ), B.Within b →
  let prf := joint L K (design L' ι K)
  let A := oneRun c e e' (Labels.wireDesign e e' L K) D nm Mac prf expandA H C strong j B
  let run := (270656 + 864 + 27 * L') * 20000
  (Channels.toOneKey K m (toKmac ι sign (Keygen.Wire.toPrfShared D nm Mac prf c expandA A))).Calls Sum.isRight run ∧
    (Channels.toOneKey K m (toKmac ι sign (Keygen.Wire.toPrfPair D nm Mac prf c expandA A))).Calls Sum.isRight
      (run + (5123456 + 2050 * L) * (138 * b.reads + 2)) ∧
    (Channels.toOneKey Mac m (Keygen.Wire.toPrfMac D nm Mac prf c expandA A)).Calls Sum.isRight 28
/-- **The whole over bytes against ideal key generation and preprocessing, with the PRF terms at K**: the bound of Bytes.Realizes
at the design's records, with oneKeyLoss in place of keygenLoss. It leaves out what that claim leaves out, but for the step to
KMAC's streams. -/
def Realizes : Prop := ∀ [EarlyRule] (H : Bytes → Out) (expandA : Rho → Mat) (G : Keygen.FieldQ) (κ : Keygen.Kem) (F : Field₂)
    (M : EtaMac) (e : B32 ≃ F.E) (e' : B32 ≃ M.F) (L L' : ℕ) (C : Wire.Code F M L) (D : Keygen.Wire.Code G L')
    (nm : Keygen.Str64 → Bytes → Keygen.Str64) (Mac : Keygen.Str32 → Bytes → Keygen.Wire.Tag)
    (K : PairKey → Bytes × ℕ → Fin 256) (ι : (Fin 11 → Fq) ≃ G.E) (c : Party)
    (strong : Bool) (B : Forger (wired G κ L L') F M (.plain H expandA)) (J : Finset ℕ) (d q m r : ℕ) (b : Budget),
  2 ^ 16 < Fintype.card G.E → Generates B d q → B.Counts m r → B.Within b →
  let W : World := .plain H expandA
  let Fw := Labels.wireDesign e e' L K
  let prf := joint L K (design L' ι K)
  let S (j : ℕ) := sim W (corrupt c) (Wire.seeds Fw) (Wire.toLink (corrupt c) C Fw (bytesAt c D nm Mac prf expandA H j B))
  chance c e e' Fw D nm Mac prf expandA H C strong J B ≤
    ∑ j ∈ J, (W.Pr (Protocol.game W M strong (corrupt c) (S j)) + engineLoss F b m r +
      oneKeyLoss ι K c D nm Mac expandA (oneRun c e e' Fw D nm Mac prf expandA H C strong j B) d q)
/-- **Unforgeability of the whole over bytes, with the PRF terms at K**, in the ordinary and in the strong game: the bounds of
Bytes.Unforgeable at the design's records, with oneKeyLoss in place of keygenLoss. It leaves out what that claim leaves out, but
for the step to KMAC's streams. -/
def UnforgeableAt (K : PairKey → Bytes × ℕ → Fin 256) : Prop := ∀ [EarlyRule] (H : Bytes → Out) (expandA : Rho → Mat)
    (G : Keygen.FieldQ) (κ : Keygen.Kem) (F : Field₂) (M : EtaMac) (e : B32 ≃ F.E) (e' : B32 ≃ M.F) (L L' : ℕ) (C : Wire.Code F M L)
    (D : Keygen.Wire.Code G L') (nm : Keygen.Str64 → Bytes → Keygen.Str64) (Mac : Keygen.Str32 → Bytes → Keygen.Wire.Tag)
    (ι : (Fin 11 → Fq) ≃ G.E) (c : Party)
    (B : Forger (wired G κ L L') F M (.plain H expandA)) (J : Finset ℕ) (d q m r N P : ℕ) (b : Budget),
  2 ^ 16 < Fintype.card G.E → Generates B d q → B.Counts m r → B.Within b → B.Requests N → 6 ≤ P →
  let W : World := .plain H expandA
  let Fw := Labels.wireDesign e e' L K
  let prf := joint L K (design L' ι K)
  let B' (j : ℕ) := toOnline W (corrupt c)
    (sim W (corrupt c) (Wire.seeds Fw) (Wire.toLink (corrupt c) C Fw (bytesAt c D nm Mac prf expandA H j B)))
  let w (T : W.Distinguisher (Vec 6 Fq)) := W.mlwe65 (Ladder.widenM widening T)
  let rare (strong : Bool) (j : ℕ) := N * (𝔼 rho, min 1 (7 / 4 * Regularity.fine (expandA rho))) + N / 2 ^ 299 + N * M.forgery +
    engineLoss F b m r + oneKeyLoss ι K c D nm Mac expandA (oneRun c e e' Fw D nm Mac prf expandA H C strong j B) d q
  chance c e e' Fw D nm Mac prf expandA H C false J B ≤
    ∑ j ∈ J, (W.euf65 true P (toStock W P (B' j)) +
      ∑ τ ∈ range N, (w (detachTest W false (B' j) τ) - w (detachTest W true (B' j) τ) + w (maskTest W P N (B' j) τ)) +
      rare false j) ∧
  chance c e e' Fw D nm Mac prf expandA H C true J B ≤
    ∑ j ∈ J, (W.suf65 true P (toStock W P (B' j)) +
      ∑ τ ∈ range N, (w (strongDetachTest W false (B' j) τ) - w (strongDetachTest W true (B' j) τ) +
        w (nearTest W N (B' j) τ) + w (strongMaskTest W P N (B' j) τ)) + N * Nunatak.count + N * P / 2 ^ 25600 + rare true j)
/-- **These bounds for every function in place of KMAC.** -/
def Unforgeable : Prop := ∀ K, UnforgeableAt K
/-- **These bounds at KMACXOF256**, as Labels.kmac gives it. The digests and keyed hashes stay random oracles. -/
def AtKmac : Prop := UnforgeableAt Labels.kmac
end Nunatak.Whole.Bytes.Kmac
