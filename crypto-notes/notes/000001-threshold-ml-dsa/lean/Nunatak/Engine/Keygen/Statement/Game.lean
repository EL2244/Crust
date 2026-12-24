import Nunatak.Engine.Keygen.Statement.Party
import Common.Channels.Statement
/-! # Key generation against a corrupt party: the real game, the ideal game and the claims

**The adversary.** It corrupts one party `c` before the first run (static corruption), plays it, and runs the network: it
starts runs in roles of its choice, gives each honest party the input of each round, sees every message that concerns the
corrupt party and the kind of every other one, and reads what the honest parties keep and the keys that they share with the
corrupt party. It calls the oracles as it likes, and ends with a guess (`Adversary`).

**Links.** The link between the two honest parties of a run is private and authenticated in order: the adversary sees the
kind of each message on it (its length), and delivers it or drops it; from round 2 on it carries a message only between two
honest parties with one `sid`. The broadcasts of rounds 0 and 1 are shown to all. A link with the corrupt party is plain.
In the design the links from round 2 on are padded and tagged under the pair keys, with the heads that `Msg` carries. The claim
that this realizes the private link is that of `Statement.Wire`, whose byte game enters at random records, beside `Simulates`.
It needs each honest party's `sid` and pair key with the corrupt party, so these are shown (`Ask.link`), in the real game and,
from the simulator's honest parties, in the ideal game. In the design the adversary computes that key itself, unless it sent a
malformed or copied ciphertext, or an encapsulation key whose secret key it lacks; then the ask shows more than the design
does, which only strengthens the claims.

**The real game** (`realGame`). The honest parties of each run follow `Statement.Party`. ML-KEM runs on coins that the game
draws for each party and each peer, and `F` gives the pair keys and the records that the parties read. Once a party has kept
its share, the adversary may read it, and the records of the batches under each of its pair keys. Once it has formed its pair
keys, the adversary may read its `sid` and its key with the corrupt party.

**The ideal game** (`idealGame`). Each run has the key generation of `Statement.Protocol`: the ideal functionality draws a
stock key when the simulator first asks, and shows `ρ`, its matrix and `t`. The simulator names the corrupt party's two
pieces and each honest party's pair key with the corrupt party; the piece that the corrupt party lacks is the key less the
two named pieces. An honest party's share is its two pieces of that key with `ρ`, the matrix and `t`, once the simulator
lets it keep. The record of the batches under the honest pair's key is a random function of the run and the name, and under
an honest party's key with the corrupt party it is `F` under the named key.

**The simulator** (`simDeliver`). It runs the honest parties' code with two changes. The honest pair's pair key and records
come from random functions that it draws as they are read, in place of `F` under their shared secret and their pair key.
And before an honest party's first step from round 5 on, it asks the ideal key, names the corrupt party's pieces as the
honest parties hold them, and gives the honest parties, as the parts of `ρ` and `t` of the piece that the corrupt party
lacks, the public key's less the parts of the two named pieces (`fix`). It reads nothing of the key but `ρ`, the matrix and
`t`, and runs the adversary once.

**The claims.** `Simulates`: in the game where every run's honest pair reads random functions in place of `F` under its keys
(`simRun`), the chance of the adversary's guess is that of the ideal game up to a statistical term (`slack`). `Realizes`: for
every adversary, the chances of its guess in the real and the ideal game differ by at most: for each run,
ML-KEM's rate of failure and the advantage of one written-out solver against IND-CCA of ML-KEM (`toCca`); the advantages of
one solver against `F` as a PRF under many shared secrets (`toPrfShared`) and of one against `F` under many pair keys
(`toPrfPair`); and a statistical term (`slack`) for the proofs under Fiat–Shamir, collisions and guessed keys. Each solver
runs the adversary once, with the oracles drawn as they are asked.

**One key among many runs.** The ideal functionality draws a fresh key for each run that reaches its openings, and the
adversary may stop a run after it sees `ρ` or `t` and start another. So a bound that speaks of one key, as the signing layer's
does, pays a factor of the number of runs: its reduction guesses the run whose key the adversary attacks. That reduction
belongs with the composition of key generation and signing, and is not part of the claims here.

**Joining with the batches.** The batches read `F` under the pair keys at names of batches (`Name.inl`), as `Ask.batch`
shows them, and nothing of a run's shared secrets or of its records at names of key generation. In the ideal game the honest
pair's records at names of batches are a random function of the run and the name; a game of the batches that gives the honest
pair a uniform pair key under `F` meets it after one PRF term. Key generation's oracles (`Call`) are its own: a game that runs
key generation and batches side by side takes the sum of both families, whose inputs the design keeps apart by labels and
customizations, and for the digests of a proof, which carry no label, by their key.

**The PRF terms.** They ask `F` to look uniform as one record for each key and name, and `Ask.batch` shows the honest pair's
record of a batch whole. The design's record of a batch has slots that are zero under every function in place of KMAC
(`Engine.Statement.Labels`). So **with that record as `Yb`, the term of `toPrfPair` is not small once the adversary reads one
such record, already at one run, and `Realizes` then bounds nothing.** It keeps its content for a `Yb` of raw bytes of the
streams, and for an adversary that reads no record of the honest pair.

**Completion** (`Completes`, `ControlWins`). When all three parties follow the protocol and every message arrives, they
agree on a key of ML-DSA-65, but for the failures of ML-KEM; and in the real game, an adversary that plays the corrupt party
as the protocol says and delivers every message sees the honest parties keep such shares (`control`). It sees this in the ideal
game too, up to the bound of `Realizes` (`Witness.Ideal`).

**Modelling choices, each the model's and not the specification's**, beside those of `Statement.Basic` and
`Statement.Party`: both honest parties of a run take the roles that the adversary names when it starts the run; the corrupt
party may send each honest party other broadcasts in rounds 0 and 1. An honest party's share holds its two pieces and the
public key, and the adversary reads the records of the batches under its pair keys, which is all that the batches read of
them; the honest pair's key, the salts and the piece hash are not shown.

**What is left out.** Corruption during or after key generation, and a run with no corrupt party (an adversary may play one
party as the protocol says). A party whose state is copied or restored and goes on with other input: the identity secret in
the party's own seed, the pads named by the tags, the coins of an encapsulation that hash the peer's key, and the fresh
strings hedged with the caller's clock serve that case, and the claims neither need nor test them; the digests of the
dealing are checked as heads and read by the salts, which the claims use only as the protocol's checks. The import of a stock key, a refresh and a repair. Running time, and calls in superposition. -/
noncomputable section
namespace Nunatak.Engine.Keygen
open Classical Finset Function Common Nunatak.Protocol

variable {G : FieldQ} {κ : Kem} {Yb X : Type} {RX : X → Type}

/-! ## What the adversary asks and sees -/

/-- What the adversary sees of a message that an honest party sends: a message to the corrupt party or a broadcast whole,
and of a body to the other honest party its kind. -/
inductive Shown (G : FieldQ) (κ : Kem)
  | msg (m : Msg G κ)
  | kind (k : Kind)
/-- What the adversary sees of a message `m` to party `j`, with `c` corrupt. -/
def shown (c j : Party) (m : Msg G κ) : Shown G κ :=
  if j = c then .msg m else match m with
    | .body _ b => .kind b.kind
    | m => .msg m

/-- The asks of the adversary to the honest parties. Runs are counted from 0 in the order of their start. -/
inductive Ask (G : FieldQ) (κ : Kem) (Yb : Type)
  /-- Starts a run in the given roles. -/
  | start (roles : Roles)
  /-- Gives honest party `i` of run `k` the input of its next round: the corrupt party's message `bad`, and if `honest`, the
  message that the other honest party sent it in the round before. -/
  | deliver (k : ℕ) (i : Party) (bad : Option (Msg G κ)) (honest : Bool)
  /-- Reads the share that honest party `i` kept in run `k`. -/
  | share (k : ℕ) (i : Party)
  /-- Reads, once honest party `i` of run `k` has kept its share, the record of the batches under its pair key `K_p` at the
  name `x` of a batch. -/
  | batch (k : ℕ) (i p : Party) (x : Str64)
  /-- Reads, once honest party `i` of run `k` has formed its pair keys, its `sid` and its pair key with the corrupt party,
  which the adversary can most often compute itself in the design; the byte game of the links reads them to pad and tag the
  messages between that party and the corrupt one. -/
  | link (k : ℕ) (i : Party)
/-- The answers: what an honest party sends, as shown, or `none` if it stops or has nothing to take; a share; a record; a
`sid` with a pair key. -/
abbrev Ask.Reply : Ask G κ Yb → Type
  | .start _ => Unit
  | .deliver .. => Option (Party → Option (Shown G κ))
  | .share .. => Option Share
  | .batch .. => Option Yb
  | .link .. => Option (Str64 × Str32)
/-- An adversary: it calls the oracles, plays the corrupt party, runs the network, reads what the honest parties keep, and
ends with a guess. -/
abbrev Adversary (G : FieldQ) (κ : Kem) (Yb : Type) := Prog (Call G κ ⊕ Ask G κ Yb) (Two Call.Reply Ask.Reply) Prop

/-! ## Runs, modes and the host -/

/-- The tables of the random functions that some games use for the honest pair: the one in place of `F` under their shared
secret, and the one in place of `F` under their pair key at each `sid`. -/
abbrev Tables (G : FieldQ) (Yb : Type) := (Name → Option (Yb × KRec G)) × (Str64 → Name → Option (Yb × KRec G))

/-- A run as a game keeps it: its roles, the coins of ML-KEM of each party toward each peer, the honest parties' states, a
uniform shared secret for the honest pair, which some games read, the messages that each honest party sent, by round,
sender and receiver, and the tables. -/
structure Run (G : FieldQ) (κ : Kem) (Yb : Type) where
  roles : Roles
  coins : Party → Party → κ.Coins
  party : Party → PState G κ
  key : Str32
  sent : ℕ → Party → Party → Option (Msg G κ)
  tables : Tables G Yb
/-- A new run in the given roles: the fresh strings, the coins and the shared secret drawn uniformly. -/
def Run.draw {Q : Type} {R : Q → Type} (roles : Roles) : Prog Q R (Run G κ Yb) := do
  let fresh ← sample (unif (Party → Str32))
  let coins ← sample (unif (Party → Party → κ.Coins))
  let key ← sample (unif Str32)
  pure ⟨roles, coins, fun i => .init i roles (fresh i), key, fun _ _ _ => none, (fun _ => none, fun _ _ => none)⟩

/-- A program of a game, with outer calls `X` beside the oracles. -/
abbrev GProg (G : FieldQ) (κ : Kem) (X : Type) (RX : X → Type) := Prog (Call G κ ⊕ X) (Two Call.Reply RX)
/-- One call of an oracle in a game. -/
def oracle (x : Call G κ) : GProg G κ X RX x.Reply := call (R := Two Call.Reply RX) (.inl x)
/-- One outer call in a game. -/
def outerCall (y : X) : GProg G κ X RX (RX y) := call (R := Two Call.Reply RX) (.inr y)

/-- How a game treats the honest pair's ML-KEM: as in the real game (`real`); both honest parties taking the encapsulated
secret (`agreed`); both taking the run's uniform secret (`uniform`); or the encapsulation key, ciphertext and secret of an
IND-CCA game, with its decapsulation of other ciphertexts (`planted`). -/
inductive KemMode (G : FieldQ) (κ : Kem) (X : Type) (RX : X → Type) : Type 1
  | real
  | agreed
  | uniform
  | planted (ek : κ.EK) (ct : κ.CT) (K : Str32) (dec : κ.CT → GProg G κ X RX Str32)
/-- Where a game takes a record of the honest pair that the real game takes from `F`: from `F` (`byF`), from a random
function that the game draws as it is read (`random`), or from an outer oracle, at a handle `H` and a name (`outer`). -/
inductive Source (G : FieldQ) (κ : Kem) (Yb X : Type) (RX : X → Type) (H : Type) : Type 1
  | byF
  | random
  | outer (hid : H → Name → GProg G κ X RX (Yb × KRec G))
/-- How a game treats the honest pair of a run, whose pair key is `K_c`: its ML-KEM, its pair key (the record under the
shared secret), and its records under the pair key, at each `sid`. -/
structure Mode (G : FieldQ) (κ : Kem) (Yb X : Type) (RX : X → Type) : Type 1 where
  kem : KemMode G κ X RX
  pair : Source G κ Yb X RX Unit
  vals : Source G κ Yb X RX Str64

/-- The value of a random function at `x` from its table, drawn uniformly at the first read. -/
def lookupRec {Q : Type} {R : Q → Type} {N : Type} [Fintype Yb] [Nonempty Yb] (T : N → Option (Yb × KRec G)) (x : N) :
    Prog Q R ((Yb × KRec G) × (N → Option (Yb × KRec G))) :=
  match T x with
  | some v => pure (v, T)
  | none => do
    let v ← sample (unif (Yb × KRec G))
    pure (v, update T x (some v))

variable [Fintype Yb] [Nonempty Yb] (F : Str32 → Name → Yb × KRec G) (c : Party) (expandA : Rho → Mat)

/-- The record of the honest pair under the shared secret `ss` at the name `x`, from `src`. -/
def pairRec (src : Source G κ Yb X RX Unit) (ss : Str32) (x : Name) (T : Tables G Yb) :
    GProg G κ X RX ((Yb × KRec G) × Tables G Yb) :=
  match src with
  | .byF => pure (F ss x, T)
  | .random => (fun v => (v.1, (v.2, T.2))) <$> lookupRec T.1 x
  | .outer hid => (·, T) <$> hid () x
/-- The record of the honest pair under its pair key `k` of the run named `s`, at the name `x`, from `src`. -/
def valsRec (src : Source G κ Yb X RX Str64) (k : Str32) (s : Str64) (x : Name) (T : Tables G Yb) :
    GProg G κ X RX ((Yb × KRec G) × Tables G Yb) :=
  match src with
  | .byF => pure (F k x, T)
  | .random => (fun v => (v.1, (T.1, update T.2 s v.2))) <$> lookupRec (T.2 s) x
  | .outer hid => (·, T) <$> hid s x

/-- Answers the calls of honest party `i` of run `r` under the mode `m`: the oracles by the game, ML-KEM from the party's
coins, and `F` under its shared secrets and pair keys, but for the honest pair, whose pair key is `K_c`, as `m` says. The
state is the run's tables. -/
def answer (m : Mode G κ Yb X RX) (r : Run G κ Yb) (i : Party) :
    (x : PCall G κ) → Tables G Yb → GProg G κ X RX (x.Reply × Tables G Yb)
  | .oracle x, T => (·, T) <$> oracle x
  | .keypair j, T => pure ((match m.kem with
      | .planted ek .. => if third i j = c then ek else (κ.keygen (r.coins i j)).1
      | _ => (κ.keygen (r.coins i j)).1), T)
  | .encaps j ek, T => pure ((if third i j = c then (match m.kem with
      | .real => κ.encaps ek (r.coins i j)
      | .agreed => κ.encaps ek (r.coins i j)
      | .planted _ ct K _ => (ct, K)
      | .uniform => ((κ.encaps ek (r.coins i j)).1, r.key)) else κ.encaps ek (r.coins i j)), T)
  | .decaps j ct, T => (·, T) <$> (if third i j = c then (match m.kem with
      | .real => pure (κ.decaps (κ.keygen (r.coins i j)).2 ct)
      | .agreed => pure (κ.encaps (κ.keygen (r.coins i j)).1 (r.coins j i)).2
      | .planted _ ct' K dec => if ct = ct' then pure K else dec ct
      | .uniform => pure r.key) else pure (κ.decaps (κ.keygen (r.coins i j)).2 ct))
  | .derive p ss s, T => if p = c then (fun v => (v.1.2.pair, v.2)) <$> pairRec F m.pair ss (.inr s) T
      else pure ((F ss (.inr s)).2.pair, T)
  | .seed p k s, T => if p = c then (fun v => (v.1.2, v.2)) <$> valsRec F m.vals k s (.inr s) T
      else pure ((F k (.inr s)).2, T)

/-- Party `i`'s step in run `r` on its input, under the mode `m` and the map `ext`: its messages and state, or `none` if it
stops; and the run with its tables. -/
def runStep (m : Mode G κ Yb X RX) (r : Run G κ Yb) (i : Party) (ext : Over) (inbox : Outbox G κ) :
    GProg G κ X RX (Option (Outbox G κ × PState G κ) × Run G κ Yb) :=
  (fun o => (o.1, { r with tables := o.2 })) <$>
    ((r.party i).step ext expandA inbox).run.serve (answer F c m r i) r.tables

/-- Party `i`'s input: the corrupt party's message `bad`, and if `honest`, the message that the other honest party sent it in
the round before, from round 2 on only if both have one `sid`. -/
def inboxOf (r : Run G κ Yb) (i : Party) (bad : Option (Msg G κ)) (honest : Bool) : Outbox G κ :=
  let st := r.party i
  let h := third i c
  let fromH := if honest ∧ 1 ≤ st.stage ∧ (st.stage ≤ 2 ∨ st.sid = (r.party h).sid) then r.sent (st.stage - 1) h i else none
  fun j => if j = c then bad else if j = h then fromH else none

/-- A party that stops. -/
def PState.stop (st : PState G κ) : PState G κ := { st with stopped := true }
/-- A party that takes no more input: it stopped or kept its share. -/
def PState.done (st : PState G κ) : Prop := st.stopped ∨ 10 ≤ st.stage
/-- The run after party `i`'s step with the result `o`, which it took at the stage `s`: its new state or its stop, and the
messages that it sent. -/
def Run.after (r : Run G κ Yb) (i : Party) (s : ℕ) (o : Option (Outbox G κ × PState G κ)) : Run G κ Yb :=
  match o with
  | none => { r with party := update r.party i (r.party i).stop }
  | some (out, st) => { r with party := update r.party i st, sent := update r.sent s (update (r.sent s) i out) }
/-- What the adversary sees of a step's messages. -/
def showAll (out : Outbox G κ) : Party → Option (Shown G κ) := fun j => (out j).map (shown c j)
/-- Honest party `i`'s `sid` and pair key with the corrupt party, once it has formed them. -/
def linkOf (r : Run G κ Yb) (i : Party) : Option (Str64 × Str32) :=
  if i ≠ c ∧ 3 ≤ (r.party i).stage then some ((r.party i).sid, (r.party i).keys (third i c)) else none

/-- The host of a game with the mode `mode k` for run `k`: it passes the oracles on, starts runs, gives honest parties their
steps, and shows what they keep. -/
def host (mode : ℕ → Mode G κ Yb X RX) :
    (x : Call G κ ⊕ Ask G κ Yb) → List (Run G κ Yb) → GProg G κ X RX (Two Call.Reply Ask.Reply x × List (Run G κ Yb))
  | .inl x, s => (·, s) <$> oracle x
  | .inr (.start roles), s => do pure ((), s ++ [← Run.draw roles])
  | .inr (.deliver k i bad honest), s => match s[k]? with
    | none => pure (none, s)
    | some r =>
      if i = c ∨ (r.party i).done then pure (none, s) else do
        let (o, r') ← runStep F c expandA (mode k) r i (fun _ => none) (inboxOf c r i bad honest)
        pure (o.map fun x => showAll c x.1, s.set k (r'.after i (r.party i).stage o))
  | .inr (.share k i), s => pure (if i = c then none else (s[k]?).bind fun r => (r.party i).kept, s)
  | .inr (.batch k i p x), s => match s[k]? with
    | none => pure (none, s)
    | some r =>
      let st := r.party i
      if i = c ∨ p = i ∨ st.kept.isNone then pure (none, s)
      else if p = c then do
        let (v, T) ← valsRec F (mode k).vals (st.keys p) st.sid (.inl x) r.tables
        pure (some v.1, s.set k { r with tables := T })
      else pure (some (F (st.keys p) (.inl x)).1, s)
  | .inr (.link k i), s => pure ((s[k]?).bind fun r => linkOf c r i, s)

/-- The game with the modes `mode`, its outer calls left open. -/
def playWith (mode : ℕ → Mode G κ Yb X RX) (A : Adversary G κ Yb) : GProg G κ X RX Prop :=
  Prod.fst <$> A.serve (host F c expandA mode) []

/-- The mode of the real game. -/
def Mode.real : Mode G κ Yb X RX := ⟨.real, .byF, .byF⟩
/-- **The real game.** -/
def realGame (A : Adversary G κ Yb) : Prog (Call G κ) Call.Reply Prop :=
  (playWith (X := Empty) (RX := fun e => e.elim) F c expandA (fun _ => .real) A).via fun
    | .inl x => call x
    | .inr e => e.elim
/-- The chance of the adversary's guess in the real game, with random oracles. -/
def realPr (A : Adversary G κ Yb) : ℝ := (Env.random Call.law).Pr (realGame F c expandA A)

/-! ## The ideal game -/

/-- A run of the ideal functionality: the stock key with its seed and matrix once drawn, the corrupt party's two pieces and
the honest parties' pair keys with it once named, the honest parties that may keep, and the table of the random function of
the batches under the honest pair's key. -/
structure IRun (Yb : Type) where
  key : Option ((Rho × Mat) × Pair)
  named : Option ((Party → ModPair) × (Party → Str32))
  kept : Party → Bool
  table : Str64 → Option Yb
/-- A run of the ideal functionality before any ask. -/
def IRun.init : IRun Yb := ⟨none, none, fun _ => false, fun _ => none⟩

/-- The simulator's asks to the ideal functionality. -/
inductive IAsk
  /-- The stock key of run `k`, drawn at the first ask: its answer is `ρ`, the matrix and `t`. -/
  | key (k : ℕ)
  /-- Names the corrupt party's two pieces of run `k`, listed by the party that lacks them (the entry of the corrupt party is
  not read), and each honest party's pair key with the corrupt party, listed by honest party. It counts once the key is
  drawn, and once only. -/
  | name (k : ℕ) (pieces : Party → ModPair) (keys : Party → Str32)
  /-- Lets honest party `i` of run `k` keep its share, once the pieces are named. -/
  | keep (k : ℕ) (i : Party)
/-- The answers of the ideal functionality. -/
abbrev IAsk.Reply : IAsk → Type
  | .key _ => Nunatak.Key
  | .name .. => Unit
  | .keep .. => Unit

/-- The ideal functionality's answers. A key is drawn as in `Protocol.game` over `World.plain`: a uniform seed `ρ`, its
matrix, and a key of the stock distribution. -/
def ideal {Q : Type} {R : Q → Type} : (x : IAsk) → (ℕ → IRun Yb) → Prog Q R (x.Reply × (ℕ → IRun Yb))
  | .key k, s => match (s k).key with
    | some (a, key) => pure ((a, image a.2 key), s)
    | none => do
      let ρ ← sample (unif Rho)
      let key ← sample Stock.key
      let a := (ρ, expandA ρ)
      pure ((a, image a.2 key), update s k { s k with key := some (a, key) })
  | .name k pieces keys, s =>
    pure ((), if (s k).key.isSome ∧ (s k).named.isNone then update s k { s k with named := some (pieces, keys) } else s)
  | .keep k i, s => pure ((), if (s k).named.isSome then update s k { s k with kept := update (s k).kept i true } else s)

/-- The pieces of a run in the ideal game: the named ones, and for the corrupt party's missing piece the key less them, as in
`Protocol.game`. -/
def idealPieces (key : Pair) (named : Party → ModPair) : Party → ModPair :=
  update named c ((modq key.1, modq key.2) - ∑ p ∈ univ.erase c, named p)
/-- An honest party's share in the ideal game, once it may keep: its two pieces, and `ρ`, the matrix and `t`. -/
def idealShare (ir : IRun Yb) (i : Party) : Option Share := do
  let (a, key) ← ir.key
  let (named, _) ← ir.named
  if ir.kept i then some ⟨fun p => if p = i then 0 else idealPieces c key named p, (a, image a.2 key)⟩ else none

/-- A run as the simulator keeps it: the honest parties' run, the parts of `ρ` and `t` that it gives them, and whether it
has fixed them. -/
structure SRun (G : FieldQ) (κ : Kem) (Yb : Type) where
  run : Run G κ Yb
  ext : Over
  fixed : Bool

/-- A program of the simulator: it calls the oracles and asks the ideal functionality. -/
abbrev SProg (G : FieldQ) (κ : Kem) := GProg G κ IAsk IAsk.Reply
/-- The mode of the simulator's honest parties: ML-KEM with a uniform shared secret for the honest pair, which no call reads,
and the pair key and records of the honest pair from random functions. -/
def Mode.sim : Mode G κ Yb X RX := ⟨.uniform, .random, .random⟩

/-- Fixes the parts of the piece that the corrupt party lacks, in run `k`, before the first opening. It asks the ideal key,
names the corrupt party's two pieces as the honest parties hold them (piece `c + 1` at party `c + 2`, and piece `c + 2` at
party `c + 1`; a piece that a party cannot yet form reads as 0) with each honest party's pair key with `c`, and sets the
parts of piece `c` of `ρ` and `t` to those of the public key less those of the named pieces. -/
def fix (k : ℕ) (sr : SRun G κ Yb) : SProg G κ (SRun G κ Yb) := do
  let r := sr.run
  let read {α : Type} (i : Party) (p : PProg G κ α) (d : α) (T : Tables G Yb) : SProg G κ (α × Tables G Yb) := do
    let (o, T) ← p.run.serve (answer F c .sim r i) T
    pure (o.getD d, T)
  let (a, t) ← outerCall (G := G) (κ := κ) (RX := IAsk.Reply) (IAsk.key k)
  let (p₁, T) ← read (c + 2) ((r.party (c + 2)).piece (c + 1)) 0 r.tables
  let (p₂, T) ← read (c + 1) ((r.party (c + 1)).piece (c + 2)) 0 T
  let (ρ₁, T) ← read (c + 2) (do pure (← (r.party (c + 2)).valuesAt (c + 1)).rho) 0 T
  let (ρ₂, T) ← read (c + 1) (do pure (← (r.party (c + 1)).valuesAt (c + 2)).rho) 0 T
  let named : Party → ModPair := fun p => if p = c + 1 then p₁ else if p = c + 2 then p₂ else 0
  let keys : Party → Str32 := fun i => (r.party i).keys (third i c)
  let _ ← outerCall (G := G) (κ := κ) (RX := IAsk.Reply) (IAsk.name k named keys)
  let ext : Over := update (fun _ => none) c (some (xor (xor a.1 ρ₁) ρ₂, t - tOf a.2 p₁ - tOf a.2 p₂))
  pure { sr with run := { r with tables := T }, fixed := true, ext := ext }

/-- **The simulator's step** of honest party `i` of run `k`: the honest code under the random functions, with the parts of
the missing piece fixed before the first step from round 5 on, and a kept share passed to the ideal functionality. -/
def simDeliver (k : ℕ) (i : Party) (bad : Option (Msg G κ)) (honest : Bool) (sr : SRun G κ Yb) :
    SProg G κ (Option (Party → Option (Shown G κ)) × SRun G κ Yb) := do
  let st := sr.run.party i
  if i = c ∨ st.done then return (none, sr)
  let ib := inboxOf c sr.run i bad honest
  let sr ← if 5 ≤ st.stage ∧ ¬ sr.fixed then fix F c k sr else pure sr
  let (o, r) ← runStep F c expandA .sim sr.run i sr.ext ib
  if (o.map fun x => x.2.kept.isSome) = some true then
    let _ ← outerCall (G := G) (κ := κ) (RX := IAsk.Reply) (IAsk.keep k i)
  return (o.map fun x => showAll c x.1, { sr with run := r.after i st.stage o })

/-- The ideal game's host: the simulator answers the adversary's starts, deliveries and reads of links, with the ideal
functionality behind it, and the functionality answers the reads of shares and of the batches' records. -/
def idealHost : (x : Call G κ ⊕ Ask G κ Yb) → List (SRun G κ Yb) × (ℕ → IRun Yb) →
    Prog (Call G κ) Call.Reply (Two Call.Reply Ask.Reply x × (List (SRun G κ Yb) × (ℕ → IRun Yb)))
  | .inl x, s => (·, s) <$> call (R := Call.Reply) x
  | .inr (.start roles), s => do pure ((), (s.1 ++ [⟨← Run.draw roles, fun _ => none, false⟩], s.2))
  | .inr (.deliver k i bad honest), s => match s.1[k]? with
    | none => pure (none, s)
    | some sr => do
      let ((o, sr), f) ← (simDeliver F c expandA k i bad honest sr).serve
        (fun | .inl x, f => (·, f) <$> call (R := Call.Reply) x | .inr y, f => ideal expandA y f) s.2
      pure (o, (s.1.set k sr, f))
  | .inr (.share k i), s => pure (if i = c then none else idealShare c (s.2 k) i, s)
  | .inr (.batch k i p x), s =>
    let ir := s.2 k
    match ir.named with
    | none => pure (none, s)
    | some (_, keys) =>
      if i = c ∨ p = i ∨ ¬ ir.kept i then pure (none, s)
      else if p = c then (match ir.table x with
        | some v => pure (some v, s)
        | none => do
          let v ← sample (unif Yb)
          pure (some v, (s.1, update s.2 k { ir with table := update ir.table x (some v) })))
      else pure (some (F (keys i) (.inl x)).1, s)
  | .inr (.link k i), s => pure ((s.1[k]?).bind fun sr => linkOf c sr.run i, s)

/-- **The ideal game.** -/
def idealGame (A : Adversary G κ Yb) : Prog (Call G κ) Call.Reply Prop :=
  Prod.fst <$> A.serve (idealHost F c expandA) ([], fun _ => .init)
/-- The chance of the adversary's guess in the ideal game, with random oracles. -/
def idealPr (A : Adversary G κ Yb) : ℝ := (Env.random Call.law).Pr (idealGame F c expandA A)

/-! ## The solvers -/

/-- The modes of the solver against ML-KEM for run `k`: runs before `k` take a uniform shared secret, run `k` holds the
challenge, and later runs are real. In run `k` the honest pair's ciphertext is the challenge, whose secret is the challenge
secret; the decapsulation oracle of IND-CCA answers any other ciphertext. -/
def ccaModes (k : ℕ) (ek : κ.EK) (ct : κ.CT) (K : Str32) : ℕ → Mode G κ Yb κ.CT (fun _ => Option Str32) := fun j =>
  if j < k then ⟨.uniform, .byF, .byF⟩
  else if j = k then ⟨.planted ek ct K (fun d => do pure ((← outerCall d).getD K)), .byF, .byF⟩
  else .real
/-- **The solver against ML-KEM** for run `k`: it plays the game with the challenge in run `k`, draws the oracles as they are
asked, and passes the adversary's guess on. -/
def toCca (A : Adversary G κ Yb) (k : ℕ) (y : κ.drawn.EK × κ.drawn.CT × Str32) :
    Prog (Empty ⊕ κ.drawn.CT) (Two (fun _ => Unit) fun _ => Option Str32) Prop :=
  aside Call.law ((playWith F c expandA (ccaModes k y.1 y.2.1 y.2.2) A).via fun
    | .inl x => call (R := Two (Two (fun _ => Unit) fun _ => Option Str32) Call.Reply) (.inr x)
    | .inr d => call (R := Two (Two (fun _ => Unit) fun _ => Option Str32) Call.Reply) (.inl (.inr d)))

/-- The outer calls of a solver against `F` as a PRF under many keys, at handles `H`: a handle and a name. -/
abbrev PrfCall (H : Type) := H × Name
/-- **The solver against `F` under the shared secrets**: every run takes a uniform shared secret for the honest pair, and
reads its pair key from the challenge oracle at the handle of the run. -/
def toPrfShared (A : Adversary G κ Yb) :
    Prog (Empty ⊕ PrfCall ℕ) (Two (fun _ => Unit) fun _ => Yb × KRec G) Prop :=
  aside Call.law ((playWith F c expandA (fun k => ⟨.uniform, .outer fun _ x => outerCall (k, x), .byF⟩) A).via fun
    | .inl x => call (R := Two (Two (fun _ => Unit) fun _ => Yb × KRec G) Call.Reply) (.inr x)
    | .inr y => call (R := Two (Two (fun _ => Unit) fun _ => Yb × KRec G) Call.Reply) (.inl (.inr y)))
/-- **The solver against `F` under the pair keys**: every run takes the honest pair's pair key from a random function, and
reads the pair's records from the challenge oracle at the handle of the run and its `sid`. -/
def toPrfPair (A : Adversary G κ Yb) :
    Prog (Empty ⊕ PrfCall (ℕ × Str64)) (Two (fun _ => Unit) fun _ => Yb × KRec G) Prop :=
  aside Call.law ((playWith F c expandA (fun k => ⟨.uniform, .random, .outer fun s x => outerCall ((k, s), x)⟩) A).via fun
    | .inl x => call (R := Two (Two (fun _ => Unit) fun _ => Yb × KRec G) Call.Reply) (.inr x)
    | .inr y => call (R := Two (Two (fun _ => Unit) fun _ => Yb × KRec G) Call.Reply) (.inl (.inr y)))

/-! ## The claims -/

/-- The game in which every run's honest pair takes its pair key and its records from random functions, as the simulator's
honest parties do, with its last state. -/
def simRun (A : Adversary G κ Yb) : Prog (Call G κ) Call.Reply (Prop × List (Run G κ Yb)) :=
  (A.serve (host (X := Empty) (RX := fun e => e.elim) F c expandA fun _ => .sim) []).via fun
    | .inl x => call x
    | .inr e => e.elim
/-- The chance of the adversary's guess in that game, with random oracles. -/
def simPr (A : Adversary G κ Yb) : ℝ := (Env.random Call.law).Pr (Prod.fst <$> simRun F c expandA A)

/-- The statistical part of the bound, for `n` runs, `d` deliveries and `q` calls of the oracles by the adversary, with
`t = q + d + 2^12 n` counting besides the honest parties' calls (fewer than `2^12` in a run). Each call of `Chain` is one
chance of at most `31 / (|E| - 2^16)` for a false statement to pass a proof (Lemma 6 of proofs/nunatak.md, level by level);
both verifiers run on one chain, since the heads of the message that carries a final compare their digests. The term
`2^8 n t / 2^256` covers the calls that hit one of the keys and salts of 32 bytes of the honest pair in a run (fewer than
`2^8`, counting the salts of the signers' proofs by call), and the keyed hashes of openings that a false value meets;
`8 t^2 / 2^512` covers the collisions of the digests and of SHA3-512. At the design's field, with `q^11` elements, and
`t = 2^64`, the three terms are at most `2^-184`, `2^-132` (as `n ≤ t / 2^12`) and `2^-381`. -/
def slack (G : FieldQ) (n d q : ℕ) : ℝ :=
  let t : ℝ := q + d + 2 ^ 12 * n
  t * 31 / ((Fintype.card G.E - 2 ^ 16 : ℕ) : ℝ) + 2 ^ 8 * n * t / 2 ^ 256 + 8 * t ^ 2 / 2 ^ 512

/-- **The simulation**, the core of `Realizes`: in the game where every run's honest pair reads random functions, the chance
of the adversary's guess is that of the ideal game up to `slack`. The step from the real game to this one pays ML-KEM and the
PRF, and the byte game of the links (`Statement.Wire`) enters between the two, at random records. -/
def Simulates : Prop :=
  ∀ (G : FieldQ) (κ : Kem) (Yb : Type) [Fintype Yb] [Nonempty Yb] (F : Str32 → Name → Yb × KRec G)
    (expandA : Rho → Mat) (c : Party) (A : Adversary G κ Yb) (n d q : ℕ), 2 ^ 16 < Fintype.card G.E →
    A.Calls (fun x => x matches .inr (.start _)) n → A.Calls (fun x => x matches .inr (.deliver ..)) d →
    A.Calls Sum.isLeft q →
    |simPr F c expandA A - idealPr F c expandA A| ≤ slack G n d q

/-- **Key generation realizes the ideal key generation**, against one corrupt party `c` that runs the network. For every
field of the proofs with more than `2^16` elements, every ML-KEM, every function `F` in place of the PRF, every ExpandA, and
every adversary that starts at most `n` runs, makes at most `d` deliveries and at most `q` calls of the oracles, the chances
of its guess in the real and in the ideal game differ by at most the sum over the runs of ML-KEM's rate of failure and the
advantage of the solver against IND-CCA for that run, the advantages of the two solvers against `F` under many keys, and
`slack`. An advantage carries a sign, and stands here as its absolute value. The reads of shares, of links and of records of the
batches make no call of the oracles and are not counted; the solver `toPrfPair` passes each read of a record of the honest
pair at a name of a batch to its challenge, so its queries are not bounded by `n`, `d` and `q`. The PRF terms under many keys
hold one handle for each run, and for the pair keys one for each `sid` of an honest party of a run, two at most. The term of
`toCca` is one of IND-CPA, since no answer of decapsulation bears on it (`Statement.Passive`). Every field `FieldQ` has more than `2^16`
elements, since `φ` is one to one on `ℤ/q`, so the premise on its size only keeps the coins' law well defined. -/
def Realizes : Prop :=
  ∀ (G : FieldQ) (κ : Kem) (Yb : Type) [Fintype Yb] [Nonempty Yb] (F : Str32 → Name → Yb × KRec G)
    (expandA : Rho → Mat) (c : Party) (A : Adversary G κ Yb) (n d q : ℕ), 2 ^ 16 < Fintype.card G.E →
    A.Calls (fun x => x matches .inr (.start _)) n → A.Calls (fun x => x matches .inr (.deliver ..)) d →
    A.Calls Sum.isLeft q →
    |realPr F c expandA A - idealPr F c expandA A| ≤
      ∑ k ∈ range n, (κ.fails + |κ.drawn.cca .closed (toCca F c expandA A k)|) +
        |Channels.prfMany (O := Empty) (RO := fun _ => Unit) .closed F (toPrfShared F c expandA A)| +
        |Channels.prfMany (O := Empty) (RO := fun _ => Unit) .closed F (toPrfPair F c expandA A)| + slack G n d q

/-! ## Completion -/

/-- Answers the calls of party `i` when all three parties follow the protocol: the oracles as calls, ML-KEM on the coins, and
`F`. -/
def honestAnswer (coins : Party → Party → κ.Coins) (i : Party) : (x : PCall G κ) → Prog (Call G κ) Call.Reply x.Reply
  | .oracle x => call (R := Call.Reply) x
  | .derive _ ss s => pure (F ss (.inr s)).2.pair
  | .seed _ k s => pure (F k (.inr s)).2
  | .keypair j => pure (κ.keygen (coins i j)).1
  | .encaps j ek => pure (κ.encaps ek (coins i j))
  | .decaps j ct => pure (κ.decaps (κ.keygen (coins i j)).2 ct)
/-- One step of each of the three parties, all following the protocol: each takes the messages that the others sent it in
the step before. A party that stops sends nothing in that step; the run of `Completes` asks that no party stops. -/
def honestRound (coins : Party → Party → κ.Coins) (sts : Party → PState G κ) (sent : Party → Party → Option (Msg G κ)) :
    Prog (Call G κ) Call.Reply ((Party → PState G κ) × (Party → Party → Option (Msg G κ))) := do
  let step (i : Party) : Prog (Call G κ) Call.Reply (PState G κ × (Party → Option (Msg G κ))) := do
    match ← ((sts i).step (fun _ => none) expandA (fun j => sent j i)).run.via (honestAnswer F coins i) with
    | some (out, st) => pure (st, out)
    | none => pure ((sts i).stop, fun _ => none)
  let r₀ ← step 0
  let r₁ ← step 1
  let r₂ ← step 2
  pure (![r₀.1, r₁.1, r₂.1], ![r₀.2, r₁.2, r₂.2])
/-- A run of key generation in which all three parties follow the protocol and every message is delivered whole: ten steps of
each party from fresh strings and coins. -/
def honestExec (roles : Roles) : Prog (Call G κ) Call.Reply (Party → PState G κ) := do
  let fresh ← sample (unif (Party → Str32))
  let coins ← sample (unif (Party → Party → κ.Coins))
  let start : (Party → PState G κ) × (Party → Party → Option (Msg G κ)) :=
    (fun i => .init i roles (fresh i), fun _ _ => none)
  let fin ← (List.range 10).foldlM (fun s _ => honestRound F expandA coins s.1 s.2) start
  pure fin.1
/-- The three parties' shares agree on a key: each party kept a share; the shares hold one public key, whose matrix is that
of its `ρ`; each piece is the same at its two holders; the sum of the pieces has its coefficients in `[-4, 4]`, as a key of
ML-DSA-65; and `t` is `A s₁ + s₂` for that sum. -/
def AgreeShares (sh : Party → Option Share) : Prop :=
  ∃ (key : Nunatak.Key) (pieces : Party → ModPair),
    (∀ i, sh i = some ⟨fun p => if p = i then 0 else pieces p, key⟩) ∧ key.1.2 = expandA key.1.1 ∧
    size (centred (∑ p, pieces p).1) ≤ 4 ∧ size (centred (∑ p, pieces p).2) ≤ 4 ∧ key.2 = tOf key.1.2 (∑ p, pieces p)
/-- The three parties' states agree on a key. -/
def Agree (sts : Party → PState G κ) : Prop := AgreeShares expandA fun i => (sts i).kept

/-- The corrupt party's calls when the adversary plays it as the protocol says: the oracles as calls, ML-KEM on its own coins,
and `F`. -/
def ownAnswer (coins : Party → κ.Coins) : (x : PCall G κ) → Prog (Call G κ ⊕ Ask G κ Yb) (Two Call.Reply Ask.Reply) x.Reply
  | .oracle x => call (R := Two Call.Reply Ask.Reply) (.inl x)
  | .derive _ ss s => pure (F ss (.inr s)).2.pair
  | .seed _ k s => pure (F k (.inr s)).2
  | .keypair j => pure (κ.keygen (coins j)).1
  | .encaps j ek => pure (κ.encaps ek (coins j))
  | .decaps j ct => pure (κ.decaps (κ.keygen (coins j)).2 ct)
/-- The message that an honest party's answer shows for the corrupt party. -/
def toCorrupt (o : Option (Party → Option (Shown G κ))) : Option (Msg G κ) :=
  match o.bind (· c) with
  | some (.msg m) => some m
  | _ => none
/-- One round of the control: each honest party of run 0 takes the corrupt party's message of the round before and the other
honest party's; then the corrupt party takes the honest parties' messages of the round before. The state is the corrupt
party's state, its last messages, and the honest parties' last messages to it. -/
def controlRound (coins : Party → κ.Coins) (s : PState G κ × Outbox G κ × Outbox G κ) :
    Prog (Call G κ ⊕ Ask G κ Yb) (Two Call.Reply Ask.Reply) (PState G κ × Outbox G κ × Outbox G κ) := do
  let (st, mine, theirs) := s
  let o₁ ← call (R := Two Call.Reply Ask.Reply) (.inr (.deliver 0 (c + 1) (mine (c + 1)) true))
  let o₂ ← call (R := Two Call.Reply Ask.Reply) (.inr (.deliver 0 (c + 2) (mine (c + 2)) true))
  let new : Outbox G κ := fun j => if j = c + 1 then toCorrupt c o₁ else if j = c + 2 then toCorrupt c o₂ else none
  if st.done then return (st, fun _ => none, new)
  match ← (st.step (fun _ => none) expandA theirs).run.via (ownAnswer F coins) with
  | some (out, st') => pure (st', out, new)
  | none => pure (st.stop, fun _ => none, new)
/-- **A control**: the adversary that plays the corrupt party `c` as the protocol says, with a fresh string and coins of its
own, starts one run in the roles `roles`, gives each honest party every message in order, reads the two honest shares, and
guesses that the three shares agree. -/
def control (roles : Roles) : Prog (Call G κ ⊕ Ask G κ Yb) (Two Call.Reply Ask.Reply) Prop := do
  let fresh ← sample (unif Str32)
  let coins ← sample (unif (Party → κ.Coins))
  let _ ← call (R := Two Call.Reply Ask.Reply) (.inr (.start roles))
  let fin ← (List.range 10).foldlM (fun s _ => controlRound F c expandA coins s)
    ((PState.init c roles fresh : PState G κ), fun _ => none, fun _ => none)
  let s₁ ← call (R := Two Call.Reply Ask.Reply) (.inr (.share 0 (c + 1)))
  let s₂ ← call (R := Two Call.Reply Ask.Reply) (.inr (.share 0 (c + 2)))
  pure (AgreeShares expandA fun i => if i = c then fin.1.kept else if i = c + 1 then s₁ else s₂)
/-- **Completion**: when all three parties follow the protocol and every message arrives, they agree on a key of ML-DSA-65,
but for the failures of ML-KEM on the three links. -/
def Completes : Prop :=
  ∀ (G : FieldQ) (κ : Kem) (Yb : Type) [Fintype Yb] [Nonempty Yb] (F : Str32 → Name → Yb × KRec G)
    (expandA : Rho → Mat) (roles : Roles),
    1 - 3 * κ.fails ≤ (Env.random Call.law).Pr (Agree expandA <$> honestExec (κ := κ) F expandA roles)
/-- **Completion in the real game**: the control wins but for the failures of ML-KEM on the three links, so that the real
game's host carries the honest run of `Completes`. -/
def ControlWins : Prop :=
  ∀ (G : FieldQ) (κ : Kem) (Yb : Type) [Fintype Yb] [Nonempty Yb] (F : Str32 → Name → Yb × KRec G)
    (expandA : Rho → Mat) (c : Party) (roles : Roles),
    1 - 3 * κ.fails ≤ realPr F c expandA (control (κ := κ) F c expandA roles)

end Nunatak.Engine.Keygen
