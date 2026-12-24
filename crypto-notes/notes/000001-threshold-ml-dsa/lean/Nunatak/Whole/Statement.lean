import Nunatak.Engine.Keygen.Statement.Game
import Nunatak.Engine.Statement.Labels
import Nunatak.Statement.Widened
/-! # Nunatak as a whole: key generation, preprocessing and signing

This file joins the three layers of the protocol in one game: key generation with no trusted party (`Engine.Keygen`), the
batches of preprocessing with the signers' link as bytes (`Engine.Statement.Wire`), and signing (`Statement.Protocol`). It bounds
the chance of a forger of this game by forgers of stock ML-DSA-65 and by solvers of the other problems under Assumptions.

**The forger.** It corrupts one party `c` before the first run of key generation, plays it, and runs the network. In its first
stage it starts runs of key generation, delivers their messages and calls their oracles, and then it names one run. In its
second stage it runs batches and signing on the key of that run, with the asks of the byte game, and goes on with key
generation as it likes. In both stages it may *open* a run. An opening shows all that the game keeps of the honest parties
there: fresh strings, coins of ML-KEM, pair keys, messages and shares, from which the salts, piece hashes and records follow. The
forger loses if it names a run that it opened, and it may not open the named run later. It plays the batches and signing of an
opened key itself, and it can call the oracles of the engine and of the link for that in the second stage alone.

**The game** (`chance`) runs the honest parties of key generation's real game (`realRuns`) below the rest of the protocol with
the forger (`outer`). It counts a win on a run in a set `J`. What follows the first stage depends on the honest parties
`c + 1` and `c + 2` of the named run.

* *Both kept a share.* They hand the batches the public key, the three pieces (each is held by an honest party) and the pair keys
  (`handed`). One function `K` in place of KMAC gives the records of the batches. Under a key with `c` the record is the design's
  (`Labels.wireDesign`). Under the honest pair's key the game takes the bytes that the batches read (`Raw`), and reads a seed off
  them as the design does (`pairRead`). The byte game then runs on these values (`batches`), and the forger wins as it does there:
  with a forgery, a slip of the engine, or a body that passed a link and was not sent. A message counts as signed at step 2 of
  signing, and at step 1 if the second signer is corrupt (`Statement.Protocol`). The batches hold one copy of what the two honest
  parties share, so the forger also wins if the shares do not agree on a key of ML-DSA-65 (`Agree`), or at a *fault*: the two
  parties' bytes differ at a read, or a sampler runs past them.
* *One kept a share.* A batch needs all three parties, so the game runs none (`alone`). The forger wins with any signature that
  the stock verifier accepts under the public key of that share.
* *None kept a share.* There is no key, and the forger loses.

**The reductions** take one run `j` at a time, and each runs the forger once. `oneRun j` is an adversary of key generation that
starts one run: it plays the honest parties of all other runs itself (`others`) and passes run `j` on. `bytesAt j` is a forger of
the byte game. It plays run `j` as the simulator and the ideal functionality of `Engine.Keygen` do, with oracles of its own and
with the public key of the byte game (`planted`). After the first stage it names the corrupt party's two pieces and two pair keys
as the simulator's honest parties hold them. It passes the asks of the batches on if the forger named run `j` unopened and both
honest parties kept a share, and else makes no ask.

**The claims.** `Exact` ties the bytes to the design's records. `Started`, `Splits` and `Plants` are the steps of the join, and
rest on no assumption. `Realizes` bounds a win on a run in `J` by a sum over `J` of wins of the engine's simulator in the signing
game with ideal key generation and preprocessing, with the terms of the engine and of key generation. It bounds this chance from
above, and does not state that two games look alike. `Unforgeable` and `StrongUnforgeable` carry the sum down to the stock games.
A forger that fixes its run ahead pays one term. One that chooses among the `n` runs that its first stage starts pays `n` terms
(`Started`). On the stock game this pays for the corrupt party's choice among keys: it may stop a run once it has seen `ρ` or `t`
and start another. On the MLWE terms, the term for the matrix and the statistical terms it is a loss of this proof. By hand, a
forger that uses `n` keys after all were made and picks its target last pays `n` terms too: for each `j`, name run `j` and open
the others. The honest parties' calls of the oracles on the opened keys then count among the forger's.

**Assumptions**, each for the solvers of each run in `J`. Unforgeability of stock ML-DSA-65 with `t` shown whole; hiding `t₀`
costs about `2^38` more signatures and a term for atypical keys (`Common.LowBits`), a step that is not composed here. `3N` or
`4N` terms of ML-DSA-65's own MLWE instance. A term for the matrix, which is a premise on ExpandA. IND-CCA of `κ`, which is any
triple of functions, so its rate of failure is a premise too. Two PRF terms, below. The oracles of key generation, of the engine
and of the link are random oracles, while FIPS 204's hash and ExpandA are any fixed functions. The broadcasts of rounds 0 and 1
of key generation are authenticated and bound to their run (`Whole.Bytes.Statement` says why both are needed). The claims hold for `P ≥ 6` passes of the stock signer, and `P = 814` is the instance to
quote.

**The PRF terms.** The honest pair's records of both layers come from one pair key, so one term pays for both: that of
`toPrfPair` on `oneRun j`, which meets the records of run `j` alone. At the name of a batch or a pad, `prf` answers bytes of `K`
at distinct inputs and places (`Exact`), which are uniform when `K` is a random function. At the name of the run it answers
`kg`, which is any function. So the two PRF terms end here at `joint L K kg`, which is no PRF as one record: the other entry of
each answer is fixed, and the solvers never read it. **`Whole.Kmac.Statement` proves this, gives `kg` from the design's streams,
and takes both terms to `K`.** The pads and tags of key generation's messages are a third family under the same keys. This game
has an ideal link in their place, and `Keygen.Statement.Wire` pays for them with one more term for the MAC and `d / 2^256`.
`Whole.Bytes.Statement` composes that step with this game, and `Whole.Bytes.Kmac.Statement` takes its terms to `K`.

**Sizes**, by hand. Take `2^58` runs of batches, `2^59` requests, `2^64` asks in each other class, `2^128` calls in each class that the bound counts, and the
design's fields. For one run, the slips give `2^-65.6`, key generation's statistical term `2^-119`, the tags of signing
`2^-143`, ML-KEM-1024's failure `2^-174.8`, the link `2^-192`, and the rest less than `2^-234`. The term for the matrix is under
`2^-330` in the mean over a uniform matrix. With `n` runs each is multiplied by `n`, so the slips give `2^-45.6` at `n = 2^20`.
They reach 1 at about `2^193.6 / n` calls: at `2^192` calls one run has 0.33 and four runs pass 1, and `2^20` runs pass 1 at
`2^174` calls. The MLWE terms number `3 n N` or `4 n N`, which costs `65.6` or `66` bits and `log₂ n` more at `N = 2^64`.

**Cost.** No claim counts steps. An ask that reads seeds makes at most 67 reads of seeds and 2 of pads under the honest pair's
key, and each read makes two asks, so `toPrfPair` makes at most 138 queries for it, beside two at the hand-over and those of run
`j` itself. `Whole.Kmac.Statement` proves these counts, and the others are read from the programs. An answer holds 5,123,456
bytes for the seed and `2050 L` bytes of pads (`2^32.4` bits at `L = 350,053`), of which a read uses the seed or one pad. The engine's
simulator, which each stock and MLWE solver runs, draws seeds of `2^35` bits and costs up to about `2^35` times the forger's calls
(`Engine.Statement.Sim`). These solvers also run up to `208 P (P - 1)` simulated passes for each attempt (`Statement.Online`),
which is `2^27` at `P = 814`.

**Modelling choices, each the model's and not the specification's.** The forger names its run once, and batches start after
that. A party that kept a share while the other honest party did not takes part in no batch, where the design's party would
still show its fresh bytes, its tag on a request and its first bodies. Fresh strings and the coins of ML-KEM are uniform draws,
where the design derives them from a fresh seed and a lasting identity secret, and hedges a signer's fresh string with a pair
key. So runs share no secret here, and an opening shows no identity secret. The three families of oracles are apart.

**What is not covered.** The first stage calls none of the oracles of the engine or of the link, as in `Engine.Statement.Real`,
so no other key is used in batches on these oracles before the forger names its run. The link between the two honest parties is
ideal in key generation and in signing. Corruption is static, one party is always corrupt (it may follow the protocol), calls are
classical, and state is never copied or restored. The import of a key, a refresh and a repair are left out, and so is all that
the three layers leave out. -/
noncomputable section
namespace Nunatak.Whole
open Classical Finset Function Common Nunatak.Protocol Nunatak.Engine
open scoped BigOperators
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000

/-! ## The bytes under a pair key -/
/-- The bytes that the batches read of the honest pair's key at one name: the start of each stream of a seed
(`Labels.Place`), and the pads of the signers' bodies. -/
abbrev Raw (L : ℕ) := (Labels.Place → Fin 256) × Wire.Pads L
/-- The input of KMAC and the place in its output that give a byte at the name `s`: of a seed's stream, or of a pad. -/
def address {L : ℕ} (s : Sid) : Labels.Place ⊕ Signer × Fin 1025 × Fin L → Bytes × ℕ
  | .inl u => (Labels.input s u.1 u.2.1, u.2.2)
  | .inr (i, j, t) => (Labels.input s (.pad i) j, t)
/-- The bytes that a function `K` in place of KMAC gives under the key `k` at the name `s`. -/
def rawOf (L : ℕ) (K : PairKey → Bytes × ℕ → Fin 256) (k : PairKey) (s : Sid) : Raw L :=
  (fun u => K k (address (L := L) s (.inl u)), fun i j t => K k (address s (.inr (i, j, t))))
/-- The PRF of key generation's games: the bytes of `K` at the name of a batch or a pad, and key generation's record `kg` at
the name of a run. Neither PRF solver of key generation reads the other entry of an answer (`Kmac.Blind`). -/
def joint {G : Keygen.FieldQ} (L : ℕ) (K : PairKey → Bytes × ℕ → Fin 256) (kg : PairKey → Keygen.Str64 → Keygen.KRec G) :
    PairKey → Keygen.Name → Raw L × Keygen.KRec G
  | k, .inl s => (rawOf L K k s, Classical.arbitrary _)
  | k, .inr s => (Classical.arbitrary _, kg k s)

/-! ## The runs and the forger -/
/-- The runs of key generation as the rest of the protocol meets them: a family of calls, the three reads of the hand-over, the
run that a call opens, and the calls as the forger may make them. The game below takes `linked`. -/
structure Runs (L : ℕ) where
  (O : Type) (RO : O → Type)
  /-- The share that honest party `i` kept in run `k`. -/
  share : (k : ℕ) → (i : Party) → Prog O RO (Option Keygen.Share)
  /-- Its bytes under the pair key `K_p` at a name, once it kept its share. -/
  bytes : (k : ℕ) → (i p : Party) → Sid → Prog O RO (Option (Raw L))
  /-- Its pair key with the corrupt party. -/
  link : (k : ℕ) → (i : Party) → Prog O RO (Option PairKey)
  /-- The run that a call opens, if it opens one. -/
  opens : O → Option ℕ
  /-- A call of the forger, when it may not open the runs that `shut` marks. -/
  guard : (shut : ℕ → Prop) → (x : O) → Prog O RO (RO x)
section Calls
variable (G : Keygen.FieldQ) (κ : Keygen.Kem) (Y : Type) (L : ℕ)
/-- The calls of key generation: its oracles and its asks, with records of type `Y` for the batches. -/
abbrev KeyCall := Keygen.Call G κ ⊕ Keygen.Ask G κ Y
/-- Their answers. -/
abbrev KeyReply : KeyCall G κ Y → Type := Two Keygen.Call.Reply Keygen.Ask.Reply
/-- A program with the calls of key generation. -/
abbrev KeyProg := Prog (KeyCall G κ Y) (KeyReply G κ Y)
/-- These calls with bytes as records, and the opening of a run: `inr k` asks for all that the game keeps of run `k`. -/
abbrev RunCall := KeyCall G κ (Raw L) ⊕ ℕ
/-- Their answers. An opened run shows both honest parties' states (fresh strings, pair keys, messages and shares) and their
coins of ML-KEM. -/
abbrev RunReply : RunCall G κ L → Type := Two (KeyReply G κ (Raw L)) fun _ => Option (Keygen.Run G κ (Raw L))
/-- A program with these calls. -/
abbrev RunProg := Prog (RunCall G κ L) (RunReply G κ L)
variable {G κ Y L}
/-- One ask of key generation. -/
def askKey (x : Keygen.Ask G κ Y) : KeyProg G κ Y x.Reply := call (R := KeyReply G κ Y) (.inr x)
/-- The same, beside the openings. -/
def askRun (x : Keygen.Ask G κ (Raw L)) : RunProg G κ L x.Reply := call (R := RunReply G κ L) (.inl (.inr x))
/-- The forger's calls. An opening is refused in the runs that `shut` marks. A read of a share or of a record is always refused,
since an opening shows more. Every other call is passed on. -/
def guard (shut : ℕ → Prop) : (x : RunCall G κ L) → RunProg G κ L (RunReply G κ L x)
  | .inl (.inr (.share ..)) => pure none
  | .inl (.inr (.batch ..)) => pure none
  | .inr k => if shut k then pure none else call (R := RunReply G κ L) (.inr k)
  | x => call x
variable (G κ L) in
/-- The runs of key generation's real game, with its ideal link between the honest parties, and with openings. -/
abbrev linked : Runs L := ⟨RunCall G κ L, RunReply G κ L, fun k i => askRun (.share k i), fun k i p s => askRun (.batch k i p s),
  fun k i => Option.map Prod.snd <$> askRun (.link k i), Sum.getRight?, guard⟩
end Calls
section Forger
variable {L : ℕ} (X : Runs L) (F : Field₂) (M : EtaMac) (W : World)
/-- The calls of the batches and of signing: the engine's oracles and the asks of the byte game. -/
abbrev BatchCall := (W.Q ⊕ Call F M) ⊕ Wire.Ask F M
/-- Their answers. -/
abbrev BatchReply : BatchCall F M W → Type := Two (Two W.R (Call.Reply F M)) (Wire.Ask.Reply F M)
/-- A program with the calls of both layers. -/
abbrev BothProg := Prog (X.O ⊕ BatchCall F M W) (Two X.RO (BatchReply F M W))
/-- A forger of the whole. Its first stage runs key generation and names a run. Its second stage runs batches and signing on
the key of that run, beside key generation, and ends with a message and a signature. It is given the run's public key and
whether both honest parties kept a share. -/
structure Forger where
  (σ : Type) (first : Prog X.O X.RO (ℕ × σ)) (rest : σ → Nunatak.Key → Bool → BothProg X F M W (Bytes × Sig))
variable {X F M W} (B : Forger X F M W)
/-- The first stage, which may open any run. It also gives the list of the runs that it opened. -/
def Forger.one : Prog X.O X.RO ((ℕ × B.σ) × List ℕ) :=
  B.first.serve (fun x opened => (·, (X.opens x).toList ++ opened) <$> X.guard (fun _ => False) x) []
/-- The second stage after the forger named run `k`, which it may not open. -/
def Forger.two (k : ℕ) (x : B.σ) (pk : Nunatak.Key) (both : Bool) : BothProg X F M W (Bytes × Sig) :=
  (B.rest x pk both).via fun
    | .inl y => (X.guard (· = k) y).via fun z => call (R := Two X.RO (BatchReply F M W)) (.inl z)
    | .inr y => call (R := Two X.RO (BatchReply F M W)) (.inr y)
end Forger

/-! ## What key generation hands on -/
variable {G : Keygen.FieldQ} {κ : Keygen.Kem} {F : Field₂} {M : EtaMac} {L : ℕ} {X : Runs L} (c : Party)
/-- The corruption of the batches and of signing: party `c` is corrupt. -/
def corrupt : Corruption := ⟨c, true⟩
/-- The three pieces, listed by the party that lacks them, from the share `u` of party `c + 1` and the share `v` of party
`c + 2`. -/
def piecesOf (u v : Keygen.Share) : Party → ModPair := fun p => if p = c + 1 then v.pieces p else u.pieces p
/-- The key that the pieces share: their sum, with centred coefficients. -/
def keyOf (piece : Party → ModPair) : Pair := (centred (∑ p, piece p).1, centred (∑ p, piece p).2)
/-- The two honest shares agree on a key of ML-DSA-65: they hold one public key, with the matrix of its `ρ`, and one copy of the
piece that `c` lacks, the sum of the pieces has its coefficients in `[-4, 4]`, and `t` is its image. -/
def Agree (expandA : Rho → Mat) (u v : Keygen.Share) : Prop :=
  let s := keyOf (piecesOf c u v)
  u.key = v.key ∧ u.key.1.2 = expandA u.key.1.1 ∧ u.pieces c = v.pieces c ∧ size s.1 ≤ 4 ∧ size s.2 ≤ 4 ∧
    u.key.2 = image u.key.1.2 s
/-- The pair keys that the honest parties of run `k` share with `c`, listed by the party that lacks them: `K_(c+1)` as party
`c + 2` holds it, and `K_(c+2)` as party `c + 1` does. The entry of `c` is not read. -/
def pairKeys (k : ℕ) : Prog X.O X.RO (Party → PairKey) := do
  let l ← X.link k (c + 1)
  let l' ← X.link k (c + 2)
  pure fun p => (if p = c + 1 then l' else l).getD 0
/-- A read under the honest pair's key: the seed at a name, or a pad at a name, for a signer and a count. -/
abbrev Read := Sid ⊕ Sid × Signer × Fin 1025
/-- The answers. -/
abbrev Read.Reply (F : Field₂) (M : EtaMac) (L : ℕ) : Read → Type := Two (fun _ => Seed F M) fun _ => Fin L → Fin 256
variable (e : B32 ≃ F.E) (e' : B32 ≃ M.F)
/-- A read under the key of the honest pair of run `k`. Both parties' bytes at the name are read, and those of `c + 1` give the
answer: a seed by the design's readers (`Labels.seedOf`), a pad as it is. The state notes a *fault*: the two parties' bytes of
that seed or pad differed, or a sampler ran past the bytes. Other calls are passed on. -/
def pairRead (k : ℕ) : (x : X.O ⊕ Read) → Prop → Prog X.O X.RO (Two X.RO (Read.Reply F M L) x × Prop)
  | .inl y, fault => (·, fault) <$> call y
  | .inr (.inl s), fault => do
    let v ← X.bytes k (c + 1) c s
    let v' ← X.bytes k (c + 2) c s
    let y := Labels.streamsOf ((v.map Prod.fst).getD 0)
    pure (Labels.seedOf e e' y, fault ∨ v.map Prod.fst ≠ v'.map Prod.fst ∨ ¬ Labels.Within e y)
  | .inr (.inr (s, i, j)), fault => do
    let v ← X.bytes k (c + 1) c s
    let v' ← X.bytes k (c + 2) c s
    pure ((v.map (·.2 i j)).getD 0, fault ∨ v.map (·.2 i j) ≠ v'.map (·.2 i j))

/-! ## The game -/
variable (Fw : PairKey → Sid → Wire.Record F M L)
section Game
variable [EarlyRule] (H : Bytes → Out) (expandA : Rho → Mat) (C : Wire.Code F M L)
/-- **Batches and signing** on the matrix `a`, the key `s`, its pieces and the pair keys with `c`, whose records are `Fw`'s: the
second part of the byte game (`Wire.play`), with the oracles of the engine and of the link random. The calls `O` of the program
`p` are passed on, and a read under the honest pair's key is a call. It gives the result of `p`, the log of signing, and
whether a slip came or a link passed a body that was not sent. -/
def batches {O α : Type} {RO : O → Type} (a : Rho × Mat) (s : Pair) (piece : Party → ModPair) (keys : Party → PairKey)
    (p : Prog (O ⊕ BatchCall F M (.plain H expandA)) (Two RO (BatchReply F M (.plain H expandA))) α) :
    Prog (O ⊕ Read) (Two RO (Read.Reply F M L)) (α × List (Bytes × Option Sig) × Prop) :=
  let W : World := .plain H expandA
  let R := Two (Two (Two RO (Read.Reply F M L)) (Call.Reply F M)) Wire.Hash.Reply
  let hook := Wire.hook W (corrupt c) Fw (fun | .inl e => Empty.elim e | .inr y => call (R := R) (.inl (.inr y)))
    (fun _ name => call (R := R) (.inl (.inl (.inr (.inl name))))) a s piece keys
  let pads (p : Party) (name : Sid) (i : Signer) (j : Fin 1025) : Prog _ R (Fin L → Fin 256) :=
    if p = c then call (R := R) (.inl (.inl (.inr (.inr (name, i, j))))) else pure ((Fw (keys p) name).2 i j)
  let host := Wire.host C hook (fun y => call (R := R) (.inr y)) pads a.2 (corrupt c) piece
  aside (ν F M) (aside Wire.Hash.ν do
    let (r, ((z, st), f)) ← p.serve (fun | .inl y, u => (·, u) <$> call (R := R) (.inl (.inl (.inl y))) | .inr y, u => host y u)
      ((RState.init F M, RandState.init), False)
    pure (r, st.proto.log, Bad z ∨ f))
/-- **The hand-over**: the batches on what the honest parties of run `k` hold, namely the shares `u` and `v`, their pair keys with
`c` and the bytes under their own pair key. It also gives whether a read had a fault. It first compares the two parties' bytes
of the seed at the name 0, so that two copies of the key that differ there are a fault from the start. -/
def handed {α : Type} (k : ℕ) (u v : Keygen.Share) (p : BothProg X F M (.plain H expandA) α) :
    Prog X.O X.RO ((α × List (Bytes × Option Sig) × Prop) × Prop) := do
  let piece := piecesOf c u v
  let keys ← pairKeys c k
  let w ← X.bytes k (c + 1) c 0
  let w' ← X.bytes k (c + 2) c 0
  (batches c Fw H expandA C u.key.1 (keyOf piece) piece keys p).serve (pairRead c e e' k) (w.map Prod.fst ≠ w'.map Prod.fst)
/-- A refusal, as an answer to an ask of the engine. -/
def refusal : (x : RAsk F M) → x.Reply
  | .sign x => refuse x
  | .spoil _ => ()
  | .start .. | .join .. | .adopt .. | .deal .. | .part .. | .body .. | .relay .. | .view .. | .onlineKey .. => none
/-- **The second stage with no batch**: the oracles of the engine and of the link are random, every ask of a batch or of
signing is refused, and the calls `O` are passed on. -/
def alone {O α : Type} {RO : O → Type}
    (p : Prog (O ⊕ BatchCall F M (.plain H expandA)) (Two RO (BatchReply F M (.plain H expandA))) α) : Prog O RO α :=
  let R := Two (Two RO (Call.Reply F M)) Wire.Hash.Reply
  aside (ν F M) (aside Wire.Hash.ν (p.via fun
    | .inl y => call (R := R) (.inl (.inl y))
    | .inr (.inl (.inl e)) => Empty.elim e
    | .inr (.inl (.inr y)) => call (R := R) (.inl (.inr y))
    | .inr (.inr (.hash y)) => call (R := R) (.inr y)
    | .inr (.inr (.pass x _)) => pure (refusal x)
    | .inr (.inr (.part ..)) | .inr (.inr (.bytes ..)) => pure none))
/-- What follows the first stage, in which the forger named run `k`: its second stage `p`, and whether it won (the file's doc). -/
def after (strong : Bool) (k : ℕ) (p : Nunatak.Key → Bool → BothProg X F M (.plain H expandA) (Bytes × Sig)) :
    Prog X.O X.RO Prop := do
  let u ← X.share k (c + 1)
  let v ← X.share k (c + 2)
  match u, v with
  | some u, some v =>
    if Agree c expandA u v then do
      let (((m, σ), log, slip), fault) ← handed c e e' Fw H expandA C k u v (p u.key true)
      let ok ← accepts (fun x => pure (H x)) 55 (.of u.key.1 u.key.2) m σ
      pure ((ok ∧ if strong then (m, some σ) ∉ log else m ∉ log.map Prod.fst) ∨ slip ∨ fault)
    else pure True
  | some u, none | none, some u => do
    let (m, σ) ← alone H expandA (p u.key false)
    accepts (fun x => pure (H x)) 55 (.of u.key.1 u.key.2) m σ
  | none, none => pure False
/-- **All that lies outside key generation**: the forger's first stage, then the batches and signing with its second stage. It
answers whether the forger won on a run in `J` that it did not open. -/
def outer (strong : Bool) (J : Set ℕ) (B : Forger X F M (.plain H expandA)) : Prog X.O X.RO Prop := do
  let ((k, x), opened) ← B.one
  if k ∈ J ∧ k ∉ opened then after c e e' Fw H expandA C strong k (B.two k x) else pure False
end Game
section Real
variable (prf : PairKey → Keygen.Name → Raw L × Keygen.KRec G)
/-- The honest parties of all runs, as in key generation's real game (`Keygen.host`), with the openings. -/
def realRuns (expandA : Rho → Mat) : (x : RunCall G κ L) → List (Keygen.Run G κ (Raw L)) →
    Prog (Keygen.Call G κ) Keygen.Call.Reply (RunReply G κ L x × List (Keygen.Run G κ (Raw L)))
  | .inl y, s => (Keygen.host (X := Empty) (RX := fun e => e.elim) prf c expandA (fun _ => .real) y s).via fun
    | .inl x => call x
    | .inr e => e.elim
  | .inr k, s => pure (s[k]?, s)
/-- The chance that a program answers true over real key generation with random oracles. -/
def realPr (expandA : Rho → Mat) (A : RunProg G κ L Prop) : ℝ :=
  (Env.random Keygen.Call.law).Pr (Prod.fst <$> A.serve (realRuns c prf expandA) [])
/-- **The game of the whole**: the chance that the forger wins, ordinary or strong, on a run in `J`. With `J` the set of all
numbers, every win counts. -/
def chance [EarlyRule] (H : Bytes → Out) (expandA : Rho → Mat) (C : Wire.Code F M L) (strong : Bool) (J : Set ℕ)
    (B : Forger (linked G κ L) F M (.plain H expandA)) : ℝ :=
  realPr c prf expandA (outer c e e' Fw H expandA C strong J B)

/-! ## The reductions -/
variable (expandA : Rho → Mat)
/-- Plays the honest parties of every run but `j`, with secrets of its own, and passes the asks of run `j` on as asks of run 0
of a game of key generation. At place `j` its list holds a blank run, which it never reads. It refuses to open run `j`. -/
def others (j : ℕ) : (x : RunCall G κ L) → List (Keygen.Run G κ (Raw L)) →
    KeyProg G κ (Raw L) (RunReply G κ L x × List (Keygen.Run G κ (Raw L))) :=
  let own (x : RunCall G κ L) s := (realRuns c prf expandA x s).via fun y => call (R := KeyReply G κ (Raw L)) (.inl y)
  let blank (roles : Roles) : Keygen.Run G κ (Raw L) :=
    ⟨roles, Classical.arbitrary _, fun i => .init i roles 0, 0, fun _ _ _ => none, (fun _ => none, fun _ _ => none)⟩
  fun
  | .inl (.inl y), s => own (.inl (.inl y)) s
  | .inl (.inr (.start roles)), s =>
    if s.length = j then (·, s ++ [blank roles]) <$> askKey (.start roles) else own (.inl (.inr (.start roles))) s
  | .inl (.inr (.deliver k i bad honest)), s =>
    if k = j then (·, s) <$> askKey (.deliver 0 i bad honest) else own (.inl (.inr (.deliver k i bad honest))) s
  | .inl (.inr (.share k i)), s => if k = j then (·, s) <$> askKey (.share 0 i) else own (.inl (.inr (.share k i))) s
  | .inl (.inr (.batch k i p x)), s => if k = j then (·, s) <$> askKey (.batch 0 i p x) else own (.inl (.inr (.batch k i p x))) s
  | .inl (.inr (.link k i)), s => if k = j then (·, s) <$> askKey (.link 0 i) else own (.inl (.inr (.link k i))) s
  | .inr k, s => if k = j then pure (none, s) else own (.inr k) s
/-- **The adversary of key generation for run `j`**: all that lies outside that one run. It answers whether the forger won on
run `j`. -/
def oneRun [EarlyRule] (H : Bytes → Out) (C : Wire.Code F M L) (strong : Bool) (j : ℕ)
    (B : Forger (linked G κ L) F M (.plain H expandA)) : KeyProg G κ (Raw L) Prop :=
  Prod.fst <$> (outer c e e' Fw H expandA C strong {j} B).serve (others c prf expandA j) []
end Real
section Reduction
variable {Y S : Type} [Fintype Y] [Nonempty Y] (prf : PairKey → Keygen.Name → Y × Keygen.KRec G) (expandA : Rho → Mat)
/-- The ideal functionality of key generation with the public key `pk` in run 0. It lacks the secret key, and stores `d` in its
place, which only a read of a share would show. -/
def planted {Q Y : Type} {R : Q → Type} (pk : Nunatak.Key) (d : Pair) :
    (x : Keygen.IAsk) → (ℕ → Keygen.IRun Y) → Prog Q R (x.Reply × (ℕ → Keygen.IRun Y))
  | .key k, s => if k = 0 then pure (pk, update s k { s k with key := some (pk.1, d) }) else Keygen.ideal expandA (.key k) s
  | x, s => Keygen.ideal expandA x s
/-- The state of key generation's ideal game: the simulator's runs and the functionality's. -/
abbrev KeyState (G : Keygen.FieldQ) (κ : Keygen.Kem) (Y : Type) := List (Keygen.SRun G κ Y) × (ℕ → Keygen.IRun Y)
/-- The host of key generation's ideal game (`Keygen.idealHost`) over that functionality. -/
def plantedHost (pk : Nunatak.Key) (d : Pair) : (x : KeyCall G κ Y) → KeyState G κ Y →
    Prog (Keygen.Call G κ) Keygen.Call.Reply (KeyReply G κ Y x × KeyState G κ Y)
  | .inr (.deliver k i bad honest), s => match s.1[k]? with
    | none => pure (none, s)
    | some sr => do
      let ((o, sr), f) ← (Keygen.simDeliver prf c expandA k i bad honest sr).serve
        (fun | .inl x, f => (·, f) <$> call (R := Keygen.Call.Reply) x | .inr y, f => planted expandA pk d y f) s.2
      pure (o, (s.1.set k sr, f))
  | x, s => Keygen.idealHost prf c expandA x s
/-- The table of key generation's oracles. -/
abbrev KeyTable (G : Keygen.FieldQ) (κ : Keygen.Kem) := (x : Keygen.Call G κ) → Option x.Reply
variable (front : (x : X.O) → S → KeyProg G κ Y (X.RO x × S))
/-- Key generation as the reduction plays it: a front that serves the calls on runs (`others j` in the claims), below it the
simulator on the public key `pk`, and the oracles drawn as they are read. It makes no call. -/
def played {Q : Type} {R : Q → Type} (pk : Nunatak.Key) (x : X.O) (s : S × KeyState G κ Y × KeyTable G κ) :
    Prog Q R (X.RO x × S × KeyState G κ Y × KeyTable G κ) :=
  (fun r => (r.1.1.1, r.1.1.2, r.1.2, r.2)) <$> ((front x s.1).serve (plantedHost c prf expandA pk 0) s.2.1).serve
    (fun y T => keeps Keygen.Call.law (.inr y) T) s.2.2
/-- **The forger of the byte game for run `j`** (the file's doc), with the front's first state `s₀`. -/
def toBytes (s₀ : S) (H : Bytes → Out) (j : ℕ) (B : Forger X F M (.plain H expandA)) : Wire.Forger F M (.plain H expandA) where
  σ := Nunatak.Key × ((ℕ × B.σ) × List ℕ) × S × KeyState G κ Y × KeyTable G κ
  first pk := do
    let ((r, keys), s) ← (do let r ← B.one; pure (r, ← pairKeys c j)).serve (played c prf expandA front pk)
      (s₀, ([], fun _ => .init), fun _ => none)
    pure ((((s.2.1.2 0).named).map Prod.fst).getD 0, keys, (pk, r, s))
  rest y :=
    let (pk, ((k, x), opened), s) := y
    if k = j ∧ k ∉ opened ∧ ∀ i ≠ c, (Keygen.idealShare c (s.2.1.2 0) i).isSome then
      Prod.fst <$> (B.two k x pk true).serve (fun
        | .inl y, s => played c prf expandA front pk y s
        | .inr y, s => (·, s) <$> call (R := BatchReply F M (.plain H expandA)) y) s
    else Prod.fst <$> (alone H expandA (B.two k x pk false)).serve (played c prf expandA front pk) s
end Reduction
variable (prf : PairKey → Keygen.Name → Raw L × Keygen.KRec G)
/-- That forger for the game of the whole. -/
def bytesAt (expandA : Rho → Mat) (H : Bytes → Out) (j : ℕ) (B : Forger (linked G κ L) F M (.plain H expandA)) :
    Wire.Forger F M (.plain H expandA) :=
  toBytes c prf expandA (X := linked G κ L) (others c prf expandA j) [] H j B

/-! ## The counts and the terms -/
section Claims
variable {W : World} (B : Forger X F M W)
/-- Over both stages, the forger makes at most `m` calls on runs in the class `o`. -/
def Forger.KeyCalls (o : X.O → Bool) (m : ℕ) : Prop := ∀ pk both,
  (do let (_, x) ← B.first.via fun y => call (R := Two X.RO (BatchReply F M W)) (.inl y)
      B.rest x pk both).Calls (Sum.elim o fun _ => false) m
/-- In its second stage, the forger makes at most `m` calls of the batches in the class `o`. -/
def Forger.BatchCalls (o : BatchCall F M W → Bool) (m : ℕ) : Prop :=
  ∀ x pk both, (B.rest x pk both).Calls (Sum.elim (fun _ => false) o) m
/-- The first stage starts at most `n` runs. -/
def Forger.Starts (B : Forger (linked G κ L) F M W) (n : ℕ) : Prop := B.first.Calls (· matches .inl (.inr (.start _))) n
/-- The forger's counts in key generation, over all runs: at most `d` deliveries and `q` calls of its oracles. -/
def Forger.Generates (B : Forger (linked G κ L) F M W) (d q : ℕ) : Prop :=
  B.KeyCalls (· matches .inl (.inr (.deliver ..))) d ∧ B.KeyCalls (· matches .inl (.inl _)) q
/-- Its counts on the signers' links, as in `Wire.Forger.Counts`: at most `m` parts and deliveries of bytes, and `r` calls
of the oracle that names pads. -/
def Forger.Counts (m r : ℕ) : Prop :=
  B.BatchCalls (fun | .inr (.part ..) | .inr (.bytes ..) => true | _ => false) m ∧
    B.BatchCalls (fun | .inr (.hash (.name ..)) => true | _ => false) r
/-- Its budget in the batches, as in `Wire.Forger.Within`. -/
def Forger.Within (b : Budget) : Prop :=
  B.BatchCalls (Wire.back FAsk.isRun) b.runs ∧ B.BatchCalls (Wire.back FAsk.isStart) b.starts ∧
    B.BatchCalls (Wire.back FAsk.isName) b.names ∧ B.BatchCalls (Wire.back FAsk.isKey) b.keys ∧
    B.BatchCalls (Wire.back FAsk.isRead) b.reads ∧ B.BatchCalls (Wire.back FAsk.isPart) b.parts ∧
    B.BatchCalls (Wire.back FAsk.isBody) b.bodies ∧ B.BatchCalls (Wire.back FAsk.isWeights) b.weights ∧
    B.BatchCalls (Wire.back FAsk.isChain) b.chain ∧ B.BatchCalls (Wire.back FAsk.isRequest) b.requests
/-- It makes at most `N` signing requests: steps 1 and 2 of signing. -/
def Forger.Requests (N : ℕ) : Prop := B.BatchCalls (fun | .inr (.pass (.sign y) _) => y.isRequest | _ => false) N
end Claims

/-- **The terms of key generation** (`Keygen.Realizes` at one run) for the adversary `A`: ML-KEM's rate of failure, one advantage
against IND-CCA, the advantages against `prf` under the honest pair's shared secret and under its pair key, and the statistical
term, in which the honest parties of the other runs make at most 200 calls of the oracles at each delivery. -/
def keygenLoss (expandA : Rho → Mat) (A : Keygen.Adversary G κ (Raw L)) (d q : ℕ) : ℝ :=
  κ.fails + |κ.drawn.cca .closed (Keygen.toCca prf c expandA A 0)| +
    |Channels.prfMany (O := Empty) (RO := fun _ => Unit) .closed prf (Keygen.toPrfShared prf c expandA A)| +
    |Channels.prfMany (O := Empty) (RO := fun _ => Unit) .closed prf (Keygen.toPrfPair prf c expandA A)| +
    Keygen.slack G 1 d (q + 200 * d)
/-- **The terms of the engine**, all statistical: a slip, a forged body or a repeated name of a pad, and a sampler that runs past
its bytes. -/
def engineLoss (F : Field₂) (b : Budget) (m r : ℕ) : ℝ := slipBound F b + Wire.linkLoss m r + b.reads / 2 ^ 304

/-! ## The claims -/
/-- **The bytes are the design's.** Distinct bytes of the records lie at distinct inputs and places of `K`, so they are uniform
when `K` is a random function. Unless a sampler runs past them, they give the design's seed, and the pads are the design's. -/
def Exact : Prop := ∀ (F : Field₂) (M : EtaMac) (e : B32 ≃ F.E) (e' : B32 ≃ M.F) (L : ℕ),
  Injective (uncurry (address (L := L))) ∧ ∀ (K : PairKey → Bytes × ℕ → Fin 256) (k : PairKey) (s : Sid),
    let y := Labels.streamsOf (rawOf L K k s).1
    (Labels.Within e y → Labels.seedOf e e' y = (Labels.wireDesign e e' L K k s).1) ∧
      (rawOf L K k s).2 = (Labels.wireDesign e e' L K k s).2
/-- **Only a started run can be won.** A forger whose first stage starts at most `n` runs wins only on one of the first `n`. -/
def Started : Prop := ∀ [EarlyRule] (H : Bytes → Out) (expandA : Rho → Mat) (G : Keygen.FieldQ) (κ : Keygen.Kem) (F : Field₂)
    (M : EtaMac) (e : B32 ≃ F.E) (e' : B32 ≃ M.F) (L : ℕ) (C : Wire.Code F M L) (Fw : PairKey → Sid → Wire.Record F M L)
    (prf : PairKey → Keygen.Name → Raw L × Keygen.KRec G) (c : Party) (strong : Bool)
    (B : Forger (linked G κ L) F M (.plain H expandA)) (n : ℕ), B.Starts n →
  chance c e e' Fw prf H expandA C strong Set.univ B ≤ chance c e e' Fw prf H expandA C strong (range n) B
/-- **One run at a time.** A win on a run in `J` is a win of `oneRun j` in key generation's real game for some `j` in `J`. The
claim rests on no assumption. -/
def Splits : Prop := ∀ [EarlyRule] (H : Bytes → Out) (expandA : Rho → Mat) (G : Keygen.FieldQ) (κ : Keygen.Kem) (F : Field₂)
    (M : EtaMac) (e : B32 ≃ F.E) (e' : B32 ≃ M.F) (L : ℕ) (C : Wire.Code F M L) (Fw : PairKey → Sid → Wire.Record F M L)
    (prf : PairKey → Keygen.Name → Raw L × Keygen.KRec G) (c : Party) (strong : Bool)
    (B : Forger (linked G κ L) F M (.plain H expandA)) (J : Finset ℕ),
  chance c e e' Fw prf H expandA C strong J B ≤
    ∑ j ∈ J, Keygen.realPr prf c expandA (oneRun c e e' Fw prf expandA H C strong j B)
/-- **The planted key.** With ideal key generation in run `j`, a forger with at most `N` asks that read seeds wins on that run at
most as often as `toBytes j` wins the byte game in which the honest pair's records are a random function of the name, up to
`N / 2^304` for samplers that run past their bytes. The claim rests on no assumption. -/
def Plants : Prop := ∀ [EarlyRule] (H : Bytes → Out) (expandA : Rho → Mat) (G : Keygen.FieldQ) (κ : Keygen.Kem) (F : Field₂)
    (M : EtaMac) (e : B32 ≃ F.E) (e' : B32 ≃ M.F) (L : ℕ) (C : Wire.Code F M L) (Fw : PairKey → Sid → Wire.Record F M L)
    (prf : PairKey → Keygen.Name → Raw L × Keygen.KRec G) (c : Party) (strong : Bool)
    (B : Forger (linked G κ L) F M (.plain H expandA)) (j N : ℕ), B.BatchCalls (Wire.back FAsk.isRead) N →
  let W : World := .plain H expandA
  Keygen.idealPr prf c expandA (oneRun c e e' Fw prf expandA H C strong j B) ≤
    W.Pr (aside (fun _ => unif (Wire.Record F M L))
      (Wire.openProg W (corrupt c) C Fw strong (bytesAt c prf expandA H j B))) + N / 2 ^ 304
/-- **The whole against ideal key generation and preprocessing.** Take every function in place of FIPS 204's hash, of ExpandA, of KMAC
and of key generation's records, every ML-KEM, code and corrupt party, the ordinary or the strong game, every finite set `J` of
runs, and every forger with its counts. It wins on a run in `J` at most as often as the sum, over `j` in `J`, of the chance that
the simulator of the engine, run on `bytesAt j`, wins `Statement.Protocol`'s game, and of the terms of the engine and of key
generation for run `j`. The claim leaves out the step from KMAC to `kg` (`Whole.Kmac.Statement`), and the links of key generation and signing. -/
def Realizes : Prop := ∀ [EarlyRule] (H : Bytes → Out) (expandA : Rho → Mat) (G : Keygen.FieldQ) (κ : Keygen.Kem) (F : Field₂)
    (M : EtaMac) (e : B32 ≃ F.E) (e' : B32 ≃ M.F) (L : ℕ) (C : Wire.Code F M L) (K : PairKey → Bytes × ℕ → Fin 256)
    (kg : PairKey → Keygen.Str64 → Keygen.KRec G) (c : Party) (strong : Bool) (B : Forger (linked G κ L) F M (.plain H expandA))
    (J : Finset ℕ) (d q m r : ℕ) (b : Budget),
  2 ^ 16 < Fintype.card G.E → B.Generates d q → B.Counts m r → B.Within b →
  let W : World := .plain H expandA
  let Fw := Labels.wireDesign e e' L K
  let prf := joint L K kg
  let S (j : ℕ) := sim W (corrupt c) (Wire.seeds Fw) (Wire.toLink (corrupt c) C Fw (bytesAt c prf expandA H j B))
  chance c e e' Fw prf H expandA C strong J B ≤
    ∑ j ∈ J, (W.Pr (Protocol.game W M strong (corrupt c) (S j)) + engineLoss F b m r +
      keygenLoss c prf expandA (oneRun c e e' Fw prf expandA H C strong j B) d q)
/-- **Unforgeability of the whole**, ordinary game. A forger with at most `N` signing requests gives, for each run `j` in `J`, a
forger of stock ML-DSA-65 with `t` given, by a signer of `P` passes. Its chance on `J` is at most the sum, over these runs, of
that forger's chance, `3N` terms of ML-DSA-65's own MLWE instance, the term for the matrix, and the terms of signing, of the
engine and of key generation. The claim leaves out what `Realizes` leaves out, and the hiding of `t₀`. -/
def Unforgeable : Prop := ∀ [EarlyRule] (H : Bytes → Out) (expandA : Rho → Mat) (G : Keygen.FieldQ) (κ : Keygen.Kem)
    (F : Field₂) (M : EtaMac) (e : B32 ≃ F.E) (e' : B32 ≃ M.F) (L : ℕ) (C : Wire.Code F M L)
    (K : PairKey → Bytes × ℕ → Fin 256) (kg : PairKey → Keygen.Str64 → Keygen.KRec G) (c : Party)
    (B : Forger (linked G κ L) F M (.plain H expandA)) (J : Finset ℕ) (d q m r N P : ℕ) (b : Budget),
  2 ^ 16 < Fintype.card G.E → B.Generates d q → B.Counts m r → B.Within b → B.Requests N → 6 ≤ P →
  let W : World := .plain H expandA
  let Fw := Labels.wireDesign e e' L K
  let prf := joint L K kg
  let B' (j : ℕ) := toOnline W (corrupt c)
    (sim W (corrupt c) (Wire.seeds Fw) (Wire.toLink (corrupt c) C Fw (bytesAt c prf expandA H j B)))
  let w (D : W.Distinguisher (Vec 6 Fq)) := W.mlwe65 (Ladder.widenM widening D)
  chance c e e' Fw prf H expandA C false J B ≤
    ∑ j ∈ J, (W.euf65 true P (toStock W P (B' j)) +
      ∑ τ ∈ range N, (w (detachTest W false (B' j) τ) - w (detachTest W true (B' j) τ) + w (maskTest W P N (B' j) τ)) +
      N * (𝔼 rho, min 1 (7 / 4 * Regularity.fine (expandA rho))) + N / 2 ^ 299 + N * M.forgery + engineLoss F b m r +
      keygenLoss c prf expandA (oneRun c e e' Fw prf expandA H C false j B) d q)
/-- **Unforgeability of the whole**, strong game. The same, with `4N` terms of MLWE. A signature counts as given once its
attempt opens and passes, as in `Statement.Protocol`. -/
def StrongUnforgeable : Prop := ∀ [EarlyRule] (H : Bytes → Out) (expandA : Rho → Mat) (G : Keygen.FieldQ) (κ : Keygen.Kem)
    (F : Field₂) (M : EtaMac) (e : B32 ≃ F.E) (e' : B32 ≃ M.F) (L : ℕ) (C : Wire.Code F M L)
    (K : PairKey → Bytes × ℕ → Fin 256) (kg : PairKey → Keygen.Str64 → Keygen.KRec G) (c : Party)
    (B : Forger (linked G κ L) F M (.plain H expandA)) (J : Finset ℕ) (d q m r N P : ℕ) (b : Budget),
  2 ^ 16 < Fintype.card G.E → B.Generates d q → B.Counts m r → B.Within b → B.Requests N → 6 ≤ P →
  let W : World := .plain H expandA
  let Fw := Labels.wireDesign e e' L K
  let prf := joint L K kg
  let B' (j : ℕ) := toOnline W (corrupt c)
    (sim W (corrupt c) (Wire.seeds Fw) (Wire.toLink (corrupt c) C Fw (bytesAt c prf expandA H j B)))
  let w (D : W.Distinguisher (Vec 6 Fq)) := W.mlwe65 (Ladder.widenM widening D)
  chance c e e' Fw prf H expandA C true J B ≤
    ∑ j ∈ J, (W.suf65 true P (toStock W P (B' j)) +
      ∑ τ ∈ range N, (w (strongDetachTest W false (B' j) τ) - w (strongDetachTest W true (B' j) τ) +
        w (nearTest W N (B' j) τ) + w (strongMaskTest W P N (B' j) τ)) +
      N * (𝔼 rho, min 1 (7 / 4 * Regularity.fine (expandA rho))) + N / 2 ^ 299 + N * Nunatak.count + N * P / 2 ^ 25600 +
      N * M.forgery + engineLoss F b m r + keygenLoss c prf expandA (oneRun c e e' Fw prf expandA H C true j B) d q)
end Nunatak.Whole
