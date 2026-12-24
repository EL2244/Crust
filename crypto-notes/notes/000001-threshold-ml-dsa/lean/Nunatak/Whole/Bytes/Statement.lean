import Nunatak.Whole.Statement
import Nunatak.Engine.Keygen.Statement.Wire
/-! # Nunatak as a whole, with the links of key generation as bytes

This file states the game of `Whole.Statement` over key generation's byte game (`Keygen.Statement.Wire`), in place of the ideal
link between its honest parties. From round 2 on, each message of key generation travels as padded and tagged bytes on an open
network. The rest is as there. The forger corrupts one party `c` from the start, runs any number of runs, opens those that it
likes, names one that it did not open, and runs batches and signing on its key. The game counts a win on a run in a set `J`.

**The premise on broadcasts.** The broadcasts of rounds 0 and 1 travel as values on ideal links: an honest party takes the other
honest party's broadcast of the same run, or none. So these links are authenticated **and bound to their run**.
Links that authenticate the sender alone do not suffice. An opening shows the draws of
both honest parties, and the lower party's broadcasts of an opened run fit a new run. Given them, the higher party keeps a share
of a key whose three pieces the forger holds (`Witness.Replay`), and by hand the forger then signs under that key.
`Whole.Bound.Statement` replaces this premise by a check of a digest of the run, at `n²` terms in place of `n`, and `Whole.Late.Statement`
pays `n²` on the terms of key generation alone.

**The reductions** take one run `j` at a time, and each runs the forger once. `oneRun j` plays the other runs itself (`others`),
so it is an adversary of the byte game with one run. `Keygen.Wire.Realizes` takes it to the ideal key generation behind
`Keygen.Wire.toLink`. There `bytesAt j` plants the key of the engine's byte game as in `Whole.Statement`, with the layer of `toLink`
below `others` (`front`).

**The claims.** `Realizes` bounds a win on a run in `J` by a sum over `J` of wins of the engine's simulator in the signing game with
ideal key generation and preprocessing, with the terms of the engine and of key generation. `Unforgeable` carries the sum down to
the stock games. A forger that fixes its run ahead pays one term, and one that chooses among the `n` runs that its first stage
starts pays `n` terms (`Started`). By hand, a forger that uses `n` keys after all were made and picks its target last pays `n` terms
too: for each `j`, name run `j` and open the others. The honest parties' calls of the oracles on the opened keys then count among
the forger's. `Skips` and `FewTags` bear on the PRF terms.

**Assumptions**, each for the solvers of each run in `J`. Unforgeability of stock ML-DSA-65 on ideal draws with `t` shown whole.
`3N` or `4N` terms of ML-DSA-65's own MLWE instance. A term for the matrix, which is a premise on ExpandA. IND-CCA of `κ` and its
rate of failure. Two terms for `prf` as a PRF, and one for the links' MAC as a PRF under many keys. The oracles of key generation,
of the engine and of the signers' link are random oracles, while FIPS 204's hash and ExpandA are any fixed functions. The
claims hold for `P ≥ 6` passes of the stock signer, and `P = 814` is the instance to quote.

**The PRF terms.** The claims hold for all functions `Fw` and `prf`. `Fw` gives the records of the batches under the pair keys with
`c`, and needs no assumption. `prf` gives the records of key generation and of its links, and the honest pair's bytes for the
batches. In the design both come from one function `K` in place of KMAC: `Fw` is `Labels.wireDesign e e' L K`, and `prf` agrees with
`joint L K kg` on the entries that the games read (`SameReads`). `joint` is no PRF as one record, since its other entries are fixed
and one call finds them (`Witness.told`). The honest parties and the solvers of key generation skip these entries (`Skips`), so the
game and the terms of key generation are those of any function that fills them. **No claim of this file takes the two terms to
KMAC.** `Bytes.Kmac.Statement` gives `kg` from the design's streams, and states `Realizes` and `Unforgeable` with both terms at `K`,
for `20 / 2^306` more in each run.

**Sizes.** Take those of `Whole.Statement`: `2^58` runs of batches, `2^59` requests, `d = N = 2^64`, `2^128` calls in each class that the bound counts, and
the design's fields. For one run, key generation's statistical term with the guessed tags `d / 2^256 = 2^-192` lies between
`2^-120` and `2^-119` (`Witness.slack_design`). So the sizes there stand, and the slips lead the statistical terms with `2^-65.6`.
A set of `n` runs pays each term `n` times, so the slips give `2^-45.6` at `n = 2^20`. The count `d` holds the deliveries of all runs
and is paid in each, where by hand one run meets at most 14 guessed tags.

The MLWE terms number `3 n N` or `4 n N`, which costs 65.6 or 66 bits and `log₂ n` more. Take an estimate of 181 bits for
ML-DSA-65's instance (core-SVP), and take the advantage as linear in the work, which is a heuristic. The terms then lead the
bound. They leave about `115 - log₂ n` bits if a solver works as long as the forger, and `80 - log₂ n` with the simulator's factor
`2^35`, so they pass 1 before `2^128` calls. Each term equals one at the masks' own distribution (`Statement.Widened`), an instance
estimated 76 bits higher. Priced there, they leave about `192 - log₂ n` or `157 - log₂ n` bits. These figures are for the MLWE
terms alone. At the same 181 bits for a forgery under one key, the stock forger's term leaves `181 - log₂ n` bits, or
`146 - log₂ n` with the factor `2^35`, so it then leads these terms and sets the margin of the bound. In the strong game it rests on
MSIS at an estimated 176 bits, five bits lower.

**Cost.** No claim counts steps. `FewTags` counts the tags, `Bytes.Kmac.Statement` counts the queries under the shared secret and
the pair keys, and the other counts are read from the programs. Those of `Whole.Statement` stand. A record of `prf` holds
723,665,253 bytes for the batches and the links at `L = 350,053` and `L' = 34,529` (`2^32.4` bits, `Witness.card_both`), of which a
read uses one field. `toPrfPair` asks for a whole record at each name, also at up to
two names of pads in a delivery of run `j`. `toPrfMac` runs all batches and draws a whole record at each new name that they read,
which makes up to 69 records (`2^38.5` bits) for one ask that reads seeds. `Keygen.Wire.Counts` gives it `2 d` tags (`2^65`), but on
`oneRun j` it meets run `j` alone and asks for at most 28 (`FewTags`). So it uses at most 28 keys, and a hybrid from many keys to
one pays at most that factor.

**What is not covered.**

* *The link between two honest signers in signing is ideal.* The steps of signing pass as values, and no term pays for the
  design's MAC on them. The forger may even read the key of that MAC (`RAsk.onlineKey`), which no party of the model uses. By hand,
  a corrupt dealer that runs the network and holds this key could speak for a signer in the design. The tie to the code pays for
  this MAC (`Refine.Nunatak.Statement.JoinedLink`).
* The bytes and the authentication of rounds 0 and 1. A request and the dealer's message of a batch travel as values too.
* Other keys in batches before the forger names its run: the first stage calls no oracle of the engine or of the signers' link.
* The hiding of `t₀`, which costs about `2^38` more signatures and a term for atypical keys (`Common.LowBits`).
* Later corruption, calls in superposition, state that is copied or restored, timing, the import of a key, a refresh and a
  repair, and all else that the layers leave out. One party is always corrupt, though it may follow the protocol.

The modelling choices of `Whole.Statement` and of `Keygen.Statement.Wire` hold here too. Among them, fresh strings and the coins
of ML-KEM are uniform draws, so runs share no secret, and the links' MAC is a function apart from the oracles. -/
noncomputable section
namespace Nunatak.Whole.Bytes
open Classical Finset Function Common Nunatak.Protocol Nunatak.Engine
open scoped BigOperators
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000

section Calls
variable (G : Keygen.FieldQ) (κ : Keygen.Kem) (L L' : ℕ)
/-- The part of a record of key generation's PRF beside key generation's own values: the bytes for the batches, and the keys and pads of the links. -/
abbrev Both := Raw L × Keygen.Wire.Link L'
/-- The calls of key generation's byte game: its oracles and its asks. -/
abbrev ByteCall := Keygen.Call G κ ⊕ Keygen.Wire.Ask G κ (Raw L)
/-- Their answers. -/
abbrev ByteReply : ByteCall G κ L → Type := Two Keygen.Call.Reply Keygen.Wire.Ask.Reply
/-- A program with these calls. -/
abbrev ByteProg := Prog (ByteCall G κ L) (ByteReply G κ L)
/-- These calls, and the opening of a run: `inr k` asks for all that the game keeps of run `k`. -/
abbrev RunCall := ByteCall G κ L ⊕ ℕ
/-- Their answers. An opened run shows both honest parties' states and their coins of ML-KEM. -/
abbrev RunReply : RunCall G κ L → Type := Two (ByteReply G κ L) fun _ => Option (Keygen.Run G κ (Both L L'))
/-- A program with these calls. -/
abbrev RunProg := Prog (RunCall G κ L) (RunReply G κ L L')
variable {G κ L L'}
/-- One ask of the byte game. -/
def askByte (x : Keygen.Wire.Ask G κ (Raw L)) : ByteProg G κ L x.Reply := call (R := ByteReply G κ L) (.inr x)
/-- The same, beside the openings. -/
def askRun (x : Keygen.Wire.Ask G κ (Raw L)) : RunProg G κ L L' x.Reply := call (R := RunReply G κ L L') (.inl (.inr x))
/-- The forger's calls, as in `Whole.guard`: an opening is refused in the runs that `shut` marks, a read of a share or of a
record is always refused, and every other call is passed on. -/
def guard (shut : ℕ → Prop) : (x : RunCall G κ L) → RunProg G κ L L' (RunReply G κ L L' x)
  | .inl (.inr (.share ..)) => pure none
  | .inl (.inr (.batch ..)) => pure none
  | .inr k => if shut k then pure none else call (R := RunReply G κ L L') (.inr k)
  | x => call x
variable (G κ L L') in
/-- The runs of key generation's byte game, with openings. -/
abbrev wired : Runs L := ⟨RunCall G κ L, RunReply G κ L L', fun k i => askRun (.share k i), fun k i p s => askRun (.batch k i p s),
  fun k i => Option.map Prod.snd <$> askRun (.link k i), Sum.getRight?, guard⟩
end Calls
/-- The records of the design: the bytes of `K` at the name of a batch or of a signer's pad, and `kg` at the names of key
generation. The other entries are fixed. -/
def joint {G : Keygen.FieldQ} (L : ℕ) {L' : ℕ} (K : PairKey → Bytes × ℕ → Fin 256)
    (kg : PairKey → Keygen.Str64 → Keygen.Wire.Link L' × Keygen.KRec G) : PairKey → Keygen.Name → Both L L' × Keygen.KRec G
  | k, .inl s => ((rawOf L K k s, Classical.arbitrary _), Classical.arbitrary _)
  | k, .inr s => ((Classical.arbitrary _, (kg k s).1), (kg k s).2)
/-- Two functions agree on the entries that `joint` fills: the batches' bytes at the names of the batches, and the links' keys and
pads and key generation's values at the names of key generation. -/
def SameReads {G : Keygen.FieldQ} {L L' : ℕ} (prf prf' : PairKey → Keygen.Name → Both L L' × Keygen.KRec G) : Prop := ∀ k s,
  (prf k (.inl s)).1.1 = (prf' k (.inl s)).1.1 ∧ (prf k (.inr s)).1.2 = (prf' k (.inr s)).1.2 ∧
    (prf k (.inr s)).2 = (prf' k (.inr s)).2

variable {G : Keygen.FieldQ} {κ : Keygen.Kem} {F : Field₂} {M : EtaMac} {L L' : ℕ} (c : Party) (e : B32 ≃ F.E) (e' : B32 ≃ M.F)
  (Fw : PairKey → Sid → Wire.Record F M L) (D : Keygen.Wire.Code G L') (nm : Keygen.Str64 → Bytes → Keygen.Str64)
  (Mac : Keygen.Str32 → Bytes → Keygen.Wire.Tag) (prf : PairKey → Keygen.Name → Both L L' × Keygen.KRec G) (expandA : Rho → Mat)
/-- The honest parties of all runs, as in the byte game, with the openings. -/
def realRuns : (x : RunCall G κ L) → List (Keygen.Run G κ (Both L L')) →
    Prog (Keygen.Call G κ) Keygen.Call.Reply (RunReply G κ L L' x × List (Keygen.Run G κ (Both L L')))
  | .inl y, s => (Keygen.Wire.host (X := Empty) (RX := fun e => e.elim) D nm Mac prf c expandA (fun _ => .real)
      (fun _ => .byRecord) y s).via fun
    | .inl x => call x
    | .inr e => e.elim
  | .inr k, s => pure (s[k]?, s)
/-- The chance that a program answers true over these runs, with random oracles. -/
def realPr (A : RunProg G κ L L' Prop) : ℝ :=
  (Env.random Keygen.Call.law).Pr (Prod.fst <$> A.serve (realRuns c D nm Mac prf expandA) [])
/-- **The game of the whole over bytes**: the chance that the forger wins, ordinary or strong, on a run in `J`. With `J` the set
of all numbers, every win counts. -/
def chance [EarlyRule] (H : Bytes → Out) (C : Wire.Code F M L) (strong : Bool) (J : Set ℕ)
    (B : Forger (wired G κ L L') F M (.plain H expandA)) : ℝ :=
  realPr c D nm Mac prf expandA (outer c e e' Fw H expandA C strong J B)
/-- Plays the honest parties of every run but `j`, with secrets of its own, and passes the asks of run `j` on as asks of run 0
of a byte game. At place `j` its list holds a blank run, which it never reads. It refuses to open run `j`. -/
def others (j : ℕ) : (x : RunCall G κ L) → List (Keygen.Run G κ (Both L L')) →
    ByteProg G κ L (RunReply G κ L L' x × List (Keygen.Run G κ (Both L L'))) :=
  let own (x : RunCall G κ L) s := (realRuns c D nm Mac prf expandA x s).via fun y => call (R := ByteReply G κ L) (.inl y)
  let blank (roles : Roles) : Keygen.Run G κ (Both L L') :=
    ⟨roles, Classical.arbitrary _, fun i => .init i roles 0, 0, fun _ _ _ => none, (fun _ => none, fun _ _ => none)⟩
  fun
  | .inl (.inl y), s => own (.inl (.inl y)) s
  | .inl (.inr (.start roles)), s =>
    if s.length = j then (·, s ++ [blank roles]) <$> askByte (.start roles) else own (.inl (.inr (.start roles))) s
  | .inl (.inr (.deliver k i bad honest xs)), s =>
    if k = j then (·, s) <$> askByte (.deliver 0 i bad honest xs) else own (.inl (.inr (.deliver k i bad honest xs))) s
  | .inl (.inr (.share k i)), s => if k = j then (·, s) <$> askByte (.share 0 i) else own (.inl (.inr (.share k i))) s
  | .inl (.inr (.batch k i p x)), s => if k = j then (·, s) <$> askByte (.batch 0 i p x) else own (.inl (.inr (.batch k i p x))) s
  | .inl (.inr (.link k i)), s => if k = j then (·, s) <$> askByte (.link 0 i) else own (.inl (.inr (.link k i))) s
  | .inr k, s => if k = j then pure (none, s) else own (.inr k) s
/-- **The adversary of key generation's byte game for run `j`**: all that lies outside that one run. It answers whether the
forger won on run `j`. -/
def oneRun [EarlyRule] (H : Bytes → Out) (C : Wire.Code F M L) (strong : Bool) (j : ℕ)
    (B : Forger (wired G κ L L') F M (.plain H expandA)) : Keygen.Wire.Adversary G κ (Raw L) :=
  (Prod.fst <$> (outer c e e' Fw H expandA C strong {j} B).serve (others c D nm Mac prf expandA j) [] : ByteProg G κ L Prop)
/-- The front for run `j`: `others`, and below it the layer of `Keygen.Wire.toLink`. -/
def front (j : ℕ) (x : RunCall G κ L) (s : List (Keygen.Run G κ (Both L L')) × List (Keygen.Wire.Note G κ)) :
    KeyProg G κ (Both L L') (RunReply G κ L L' x × List (Keygen.Run G κ (Both L L')) × List (Keygen.Wire.Note G κ)) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (others c D nm Mac prf expandA j x s.1).serve (Keygen.Wire.layer D nm Mac prf c) s.2
/-- **The forger of the engine's byte game for run `j`**: `Whole.toBytes` on that front. -/
def bytesAt (H : Bytes → Out) (j : ℕ) (B : Forger (wired G κ L L') F M (.plain H expandA)) : Wire.Forger F M (.plain H expandA) :=
  toBytes c prf expandA (X := wired G κ L L') (front c D nm Mac prf expandA j) ([], []) H j B
/-- The first stage starts at most `n` runs. -/
def Starts {W : World} (B : Forger (wired G κ L L') F M W) (n : ℕ) : Prop := B.first.Calls (· matches .inl (.inr (.start _))) n
/-- The forger's counts in key generation, over all runs and both stages: at most `d` deliveries and `q` calls of its oracles. -/
def Generates {W : World} (B : Forger (wired G κ L L') F M W) (d q : ℕ) : Prop :=
  B.KeyCalls (· matches .inl (.inr (.deliver ..))) d ∧ B.KeyCalls (· matches .inl (.inl _)) q
/-- **The terms of key generation over bytes** (`Keygen.Wire.Realizes` at one run) for the adversary `A`: ML-KEM's rate of
failure, one advantage against IND-CCA, the advantages against `prf` under the honest pair's shared secret and under its pair key,
the advantage against the MAC under many keys, one guessed tag for each delivery, and the statistical term. In that term the
honest parties of the other runs make at most 300 calls of the oracles at each delivery, and `toLink` makes one. -/
def keygenLoss (A : Keygen.Wire.Adversary G κ (Raw L)) (d q : ℕ) : ℝ :=
  κ.fails + |κ.drawn.cca .closed (Keygen.Wire.toCca D nm Mac prf c expandA A 0)| +
    |Channels.prfMany (O := Empty) (RO := fun _ => Unit) .closed prf (Keygen.Wire.toPrfShared D nm Mac prf c expandA A)| +
    |Channels.prfMany (O := Empty) (RO := fun _ => Unit) .closed prf (Keygen.Wire.toPrfPair D nm Mac prf c expandA A)| +
    |Channels.prfMany (O := Empty) (RO := fun _ => Unit) .closed Mac (Keygen.Wire.toPrfMac D nm Mac prf c expandA A)| +
    d / 2 ^ 256 + Keygen.slack G 1 d (q + 301 * d)

/-! ## The claims -/
/-- **Only a started run can be won.** A forger whose first stage starts at most `n` runs wins only on one of the first `n`. -/
def Started : Prop := ∀ [EarlyRule] (H : Bytes → Out) (expandA : Rho → Mat) (G : Keygen.FieldQ) (κ : Keygen.Kem) (F : Field₂)
    (M : EtaMac) (e : B32 ≃ F.E) (e' : B32 ≃ M.F) (L L' : ℕ) (C : Wire.Code F M L) (D : Keygen.Wire.Code G L')
    (nm : Keygen.Str64 → Bytes → Keygen.Str64) (Mac : Keygen.Str32 → Bytes → Keygen.Wire.Tag)
    (Fw : PairKey → Sid → Wire.Record F M L) (prf : PairKey → Keygen.Name → Both L L' × Keygen.KRec G) (c : Party)
    (strong : Bool) (B : Forger (wired G κ L L') F M (.plain H expandA)) (n : ℕ), Starts B n →
  chance c e e' Fw D nm Mac prf expandA H C strong Set.univ B ≤ chance c e e' Fw D nm Mac prf expandA H C strong (range n) B
/-- **The other entries are skipped.** Two functions that agree on the entries that `joint` fills give the same honest parties, and
the same terms of key generation for every adversary. `chance` and `oneRun` read `prf` through `realRuns` alone, so they are the same
too. The claim leaves out the step to KMAC. -/
def Skips : Prop := ∀ (expandA : Rho → Mat) (G : Keygen.FieldQ) (κ : Keygen.Kem) (L L' : ℕ) (D : Keygen.Wire.Code G L')
    (nm : Keygen.Str64 → Bytes → Keygen.Str64) (Mac : Keygen.Str32 → Bytes → Keygen.Wire.Tag)
    (prf prf' : PairKey → Keygen.Name → Both L L' × Keygen.KRec G) (c : Party), SameReads prf prf' →
  realRuns (κ := κ) c D nm Mac prf expandA = realRuns c D nm Mac prf' expandA ∧
    ∀ (A : Keygen.Wire.Adversary G κ (Raw L)) (d q : ℕ),
      keygenLoss c D nm Mac prf expandA A d q = keygenLoss c D nm Mac prf' expandA A d q
/-- **The solver against the MAC asks for few tags.** On the adversary for one run it asks its challenge for at most 28 tags,
whatever the forger's counts, so it uses at most 28 keys. The claim leaves out the solver's other work. -/
def FewTags : Prop := ∀ [EarlyRule] (H : Bytes → Out) (expandA : Rho → Mat) (G : Keygen.FieldQ) (κ : Keygen.Kem) (F : Field₂)
    (M : EtaMac) (e : B32 ≃ F.E) (e' : B32 ≃ M.F) (L L' : ℕ) (C : Wire.Code F M L) (D : Keygen.Wire.Code G L')
    (nm : Keygen.Str64 → Bytes → Keygen.Str64) (Mac : Keygen.Str32 → Bytes → Keygen.Wire.Tag)
    (Fw : PairKey → Sid → Wire.Record F M L) (prf : PairKey → Keygen.Name → Both L L' × Keygen.KRec G) (c : Party)
    (strong : Bool) (B : Forger (wired G κ L L') F M (.plain H expandA)) (j : ℕ),
  (Keygen.Wire.toPrfMac D nm Mac prf c expandA (oneRun c e e' Fw D nm Mac prf expandA H C strong j B)).Calls Sum.isRight 28
/-- **The whole over bytes against ideal key generation and preprocessing.** Take every function in place of FIPS 204's hash, of
ExpandA, of the names of key generation's pads, of the links' MAC and of the records, every ML-KEM, code and corrupt party, the ordinary or the
strong game, every finite set `J` of runs, and every forger with its counts. It wins on a run in `J` at most as often as the sum,
over `j` in `J`, of the chance that the simulator of the engine, run on `bytesAt j`, wins `Statement.Protocol`'s game, and of the
terms of the engine and of key generation for run `j`. The game takes the broadcasts of rounds 0 and 1 as authenticated and bound
to their run. The claim leaves out the link of signing, which is ideal, and the step from KMAC to `prf`. -/
def Realizes : Prop := ∀ [EarlyRule] (H : Bytes → Out) (expandA : Rho → Mat) (G : Keygen.FieldQ) (κ : Keygen.Kem) (F : Field₂)
    (M : EtaMac) (e : B32 ≃ F.E) (e' : B32 ≃ M.F) (L L' : ℕ) (C : Wire.Code F M L) (D : Keygen.Wire.Code G L')
    (nm : Keygen.Str64 → Bytes → Keygen.Str64) (Mac : Keygen.Str32 → Bytes → Keygen.Wire.Tag)
    (Fw : PairKey → Sid → Wire.Record F M L) (prf : PairKey → Keygen.Name → Both L L' × Keygen.KRec G) (c : Party)
    (strong : Bool) (B : Forger (wired G κ L L') F M (.plain H expandA)) (J : Finset ℕ) (d q m r : ℕ) (b : Budget),
  2 ^ 16 < Fintype.card G.E → Generates B d q → B.Counts m r → B.Within b →
  let W : World := .plain H expandA
  let S (j : ℕ) := sim W (corrupt c) (Wire.seeds Fw) (Wire.toLink (corrupt c) C Fw (bytesAt c D nm Mac prf expandA H j B))
  chance c e e' Fw D nm Mac prf expandA H C strong J B ≤
    ∑ j ∈ J, (W.Pr (Protocol.game W M strong (corrupt c) (S j)) + engineLoss F b m r +
      keygenLoss c D nm Mac prf expandA (oneRun c e e' Fw D nm Mac prf expandA H C strong j B) d q)
/-- **Unforgeability of the whole over bytes**, in the ordinary and in the strong game. A forger with at most `N` signing requests
gives, for each run `j` in `J`, a forger of stock ML-DSA-65 with `t` given, by a signer of `P` passes. Its chance on `J` is at most the
sum, over these runs, of that forger's chance, `3N` terms of ML-DSA-65's own MLWE instance, and `rare`: the term for the matrix,
which is a premise on ExpandA, the statistical terms of signing, and the terms of the engine and of key generation. The strong
game has `4N` terms of MLWE and two more statistical terms, and a signature counts as given once its attempt opens and passes, as in
`Statement.Protocol`. The claim leaves out what `Realizes` leaves out, and the hiding of `t₀`. -/
def Unforgeable : Prop := ∀ [EarlyRule] (H : Bytes → Out) (expandA : Rho → Mat) (G : Keygen.FieldQ) (κ : Keygen.Kem) (F : Field₂)
    (M : EtaMac) (e : B32 ≃ F.E) (e' : B32 ≃ M.F) (L L' : ℕ) (C : Wire.Code F M L) (D : Keygen.Wire.Code G L')
    (nm : Keygen.Str64 → Bytes → Keygen.Str64) (Mac : Keygen.Str32 → Bytes → Keygen.Wire.Tag)
    (Fw : PairKey → Sid → Wire.Record F M L) (prf : PairKey → Keygen.Name → Both L L' × Keygen.KRec G) (c : Party)
    (B : Forger (wired G κ L L') F M (.plain H expandA)) (J : Finset ℕ) (d q m r N P : ℕ) (b : Budget),
  2 ^ 16 < Fintype.card G.E → Generates B d q → B.Counts m r → B.Within b → B.Requests N → 6 ≤ P →
  let W : World := .plain H expandA
  let B' (j : ℕ) := toOnline W (corrupt c)
    (sim W (corrupt c) (Wire.seeds Fw) (Wire.toLink (corrupt c) C Fw (bytesAt c D nm Mac prf expandA H j B)))
  let w (T : W.Distinguisher (Vec 6 Fq)) := W.mlwe65 (Ladder.widenM widening T)
  let rare (strong : Bool) (j : ℕ) := N * (𝔼 rho, min 1 (7 / 4 * Regularity.fine (expandA rho))) + N / 2 ^ 299 + N * M.forgery +
    engineLoss F b m r + keygenLoss c D nm Mac prf expandA (oneRun c e e' Fw D nm Mac prf expandA H C strong j B) d q
  chance c e e' Fw D nm Mac prf expandA H C false J B ≤
    ∑ j ∈ J, (W.euf65 true P (toStock W P (B' j)) +
      ∑ τ ∈ range N, (w (detachTest W false (B' j) τ) - w (detachTest W true (B' j) τ) + w (maskTest W P N (B' j) τ)) +
      rare false j) ∧
  chance c e e' Fw D nm Mac prf expandA H C true J B ≤
    ∑ j ∈ J, (W.suf65 true P (toStock W P (B' j)) +
      ∑ τ ∈ range N, (w (strongDetachTest W false (B' j) τ) - w (strongDetachTest W true (B' j) τ) +
        w (nearTest W N (B' j) τ) + w (strongMaskTest W P N (B' j) τ)) + N * Nunatak.count + N * P / 2 ^ 25600 + rare true j)
end Nunatak.Whole.Bytes
