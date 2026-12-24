import Nunatak.Engine.Statement.Sim
/-! # The chance of a slip

`Statement.Sim` pays for the runs of the real game with random seeds in which the engine notes a slip (`badGame`). This
file bounds that chance by the counts of the forger's asks and calls along every path (`Budget`). The bound is a sum with
one term for each kind of slip that the engine of `Statement.Real` notes:

1. **Fresh bytes.** Two honest runs draw the same 32 fresh bytes. With `R` runs the chance is at most `R² / 2^257`.
2. **Names.** The name oracle gives a request a name that another request has, or a name that a plan read before any request
   had it. This can happen only at the first call on a request, whose name is then a fresh uniform value. Before the
   `i`-th call at most `i` names were given, and at most 64 names were read by each run that a signer started and by each
   call (a well-formed plan names at most 64 old nonces, and the engine reads no other), so with `N` calls and `S` started
   runs the chance is at most `N (65 N + 64 S) / 2^512`.
3. **Keys.** A key of a hidden seed that the honest parties use (the MAC keys of the dealer's parts, the salt of the
   digests, the MAC key of the ends) is one under which the forger called the digest or the MAC, or a key of a seed that the
   forger holds, or two such keys are equal. The seeds of a request are first read at its own name in a join, an adoption
   or the dealer's answer (which reads them before it tests the tags), and each later ask reads those of a run's request
   again. A request has four such keys, and the proof counts five, with the salt of seed `A`, which no party uses. So with
   `n` asks to join, adopt or deal, answered or not, and `K` calls of the digest and the MAC, the chance is at most
   `5 n (5 n + K) / 2^256` (`keyTerm`): the forger does not see the hidden keys, so they may be drawn at the end of the run.
4. **Parts.** A signer takes, under a valid MAC, a part of the honest dealer that the dealer did not give. Until a key
   meets another, the game is the one in which the honest parties' MACs under hidden keys go to private tables, one for
   each seed (a step that costs `keyTerm`). There the MAC of a part is drawn at a point that only the dealer of that name
   and the run itself reach, so each part has one chance in `2^256`.
5. **Coins.** A signer takes, with a valid tag, a coin of its own proof that is not its seed's. The keys of the tags are
   hidden from the corrupt signer, which sees five tags, each under its own uniform mask, and a false tag ends the run. So
   each body from a corrupt signer has one chance in `|E|`, for `E` the field of the check.
6. **A signer's relations.** A run is delivered with a false relation of a corrupt signer's proof. Its coins are hidden:
   each run has the chance of `Check.Sound` (Lemma 6 of proofs/nunatak.md) on the slots of its lanes, and each call of the
   weights oracle, by the forger or an honest party, may hit the hidden seed of a run's prover's weights before the
   prover's halves are fixed.
7. **The dealer's relations.** A run is delivered with a false relation of a corrupt dealer's proof, whose coins come from
   the oracle `H'` under Fiat-Shamir (`dealerTerm`). `Check.FiatShamir` covers one batch and has no names in its calls, so a
   sum of its worst cases over the names would lose a factor of the count of names; the claim is proved on the engine's own
   table instead, with the events of `Check.FiatShamir` for every batch at once and one more: a name given to a request
   after a call of the coin or digest oracle already read that name. With `q` calls of these oracles and the name oracle,
   that event has chance at most `q² / 2^512`, within the term's `q² · 2 / 2^512`.

Each kind has its own claim, on the chance that the *first* slip of a run is of that kind (`slipGame`): a slip of one kind
can open the way to another (a forger that knows a hidden MAC key forges parts), so each kind's chance is taken while no
slip has come yet. `BadBound` is their sum, since a run with a slip has a first one.

**Where each claim is proved.** Kinds 1 and 2 are fresh draws at one step of the run (`Bound.firstFresh`,
`Bound.firstClash`). Kind 3 draws every key at the end of the run (`Slips.firstSlip_key`), kind 5 shifts the keys of the tags
(`Coin.firstCoin`) and kind 7 runs on the engine's table (`Slips.Dealer.firstSlip_dealerRel`). Kind 4 runs under private
tables, where the dealer's MAC of a part and a signer's check meet at one point (`Bound.firstPart`), and kind 6 takes Lemma 6 of proofs/nunatak.md on each run
(`Slips.Signer.firstSlip`). Their sum is `Bound.badBound`.

**Sizes.** At `2^58` runs, `2^59` asks to join, adopt or deal, `2^64` asks that read seeds and `2^128` calls in each
class of calls that the budget counts, the terms that do not read the field of the check are: fresh bytes `2^-141`, names about `2^-250`, keys and parts
about `2^-66.7` each; the terms that read the field, over `GF(2^256)`, are the signers' relations about `2^-70` and the
dealer's about `2^-118`. Here `2^58` runs prepare at most `2^63` attempts, or `2^64` beside a corrupt signer, where a batch takes
one run. The key term appears twice in `slipBound` (in keys and in parts): the sum passes 1 at about `2^193.6` calls at `2^59` requests, and at `2^192` calls, level 3's, at `2^61`.

**Modelling choices, the model's and not the design's.** The budget counts the forger's asks and calls in classes, each class
on every path, as `Prog.Calls` does; the engine's own calls of the oracles are counted by the proof, from the asks. The
constants are those of the plan's limits (64 old names, fresh nonces and attempts).

**What is not covered.** The bound is on the game with random seeds; the step from the PRF is `Statement.Sim`'s. -/
noncomputable section
namespace Nunatak.Engine
open Classical Finset Function Common Nunatak.Protocol

variable {F : Field₂} {M : EtaMac} {W : World}

/-! ## The classes of asks and calls -/
/-- An ask or a call of the forger of the real game. -/
abbrev FAsk (F : Field₂) (M : EtaMac) (W : World) := (W.Q ⊕ Call F M) ⊕ RAsk F M
/-- A run that a signer starts or joins. -/
def FAsk.isRun : FAsk F M W → Bool | .inr (.start _) | .inr (.join ..) => true | _ => false
/-- A run that the signer in role `E₁` starts. -/
def FAsk.isStart : FAsk F M W → Bool | .inr (.start _) => true | _ => false
/-- A call of the name oracle, by the forger, or by an honest party in a join, an adoption or the dealer's answer. -/
def FAsk.isName : FAsk F M W → Bool
  | .inl (.inr (.sid _)) | .inr (.join ..) | .inr (.adopt ..) | .inr (.deal ..) => true | _ => false
/-- A call of the digest or the MAC by the forger. -/
def FAsk.isKey : FAsk F M W → Bool | .inl (.inr (.digest ..)) | .inl (.inr (.mac ..)) => true | _ => false
/-- An ask that reads seeds: a join, an adoption, the dealer's answer, a part, a body, a relayed body or a link key. -/
def FAsk.isRead : FAsk F M W → Bool
  | .inr (.join ..) | .inr (.adopt ..) | .inr (.deal ..) | .inr (.part ..) | .inr (.body ..) | .inr (.relay _)
  | .inr (.onlineKey _) => true | _ => false
/-- An ask at which an honest party names a request and reads its seeds: a join, an adoption or the dealer's answer. -/
def FAsk.isRequest : FAsk F M W → Bool | .inr (.join ..) | .inr (.adopt ..) | .inr (.deal ..) => true | _ => false
/-- A part of the dealer's message. -/
def FAsk.isPart : FAsk F M W → Bool | .inr (.part ..) => true | _ => false
/-- A body from a corrupt signer. -/
def FAsk.isBody : FAsk F M W → Bool | .inr (.body ..) => true | _ => false
/-- A call of the weights oracle by the forger. -/
def FAsk.isWeights : FAsk F M W → Bool | .inl (.inr (.weights _)) => true | _ => false
/-- A call of the coin oracle `H'` or of the digest by the forger. -/
def FAsk.isChain : FAsk F M W → Bool | .inl (.inr (.coin ..)) | .inl (.inr (.digest ..)) => true | _ => false

/-- **The budget**: a bound on each class of the forger's asks and calls. An ask counts whether it is answered, refused or repeated. -/
structure Budget where
  /-- Runs started or joined. -/
  runs : ℕ
  /-- Runs started. -/
  starts : ℕ
  /-- Calls of the name oracle, with the joins, adoptions and dealer's answers that call it. -/
  names : ℕ
  /-- Calls of the digest and the MAC. -/
  keys : ℕ
  /-- Asks that read seeds: joins, adoptions, dealer's answers, parts, bodies, relayed bodies and link keys. -/
  reads : ℕ
  /-- Parts. -/
  parts : ℕ
  /-- Bodies from a corrupt signer. -/
  bodies : ℕ
  /-- Calls of the weights oracle. -/
  weights : ℕ
  /-- Calls of the coin oracle and the digest. -/
  chain : ℕ
  /-- Asks to join, adopt or deal, answered or not (`Asks.refused_counts`). -/
  requests : ℕ
/-- The forger keeps to the budget on every path of its second stage, whatever its first stage gave. -/
def Forger.Within (B : Forger F M W) (b : Budget) : Prop :=
  ∀ x, (B.rest x).Calls FAsk.isRun b.runs ∧ (B.rest x).Calls FAsk.isStart b.starts ∧
    (B.rest x).Calls FAsk.isName b.names ∧ (B.rest x).Calls FAsk.isKey b.keys ∧
    (B.rest x).Calls FAsk.isRead b.reads ∧ (B.rest x).Calls FAsk.isPart b.parts ∧
    (B.rest x).Calls FAsk.isBody b.bodies ∧ (B.rest x).Calls FAsk.isWeights b.weights ∧
    (B.rest x).Calls FAsk.isChain b.chain ∧ (B.rest x).Calls FAsk.isRequest b.requests

/-! ## The bound -/
/-- The chance that a key of a hidden seed meets another key: at most five keys for each ask to join, adopt or deal,
each of which may meet another of these or one under which the forger calls the digest or the MAC. -/
def keyTerm (b : Budget) : ℝ := 5 * b.requests * (5 * b.requests + b.keys) / 2 ^ 256
/-- A bound on the slots of a lane in any proof of a batch: a lane holds 80 coordinates of each of at most 64 fresh nonces
and 96 of each of at most 64 attempts; a coordinate has at most 70 products in the dealer's proof on the nonce side and 64
on the commitment side (at most 40 and 39 in a signer's), so `80 · 64 · 70 + 96 · 64 · 64 = 751,616`. -/
abbrev slotCap : ℕ := 80 * 64 * 70 + 96 * 64 * 64
/-- The chance of Lemma 6 for one proof with hidden coins, at the worst count of slots. -/
def hiddenSound (F : Field₂) : ENNReal := (range (slotCap + 1)).sup (Check.soundBound F.E)
/-- The chance that one call of `H'` takes a doomed state of the dealer's proof out of doom, at the worst count of slots:
Lemma 6's chance for one level. -/
def roundSound (F : Field₂) : ℝ :=
  1 / Fintype.card F.E + (range (slotCap + 1)).sup (fun ns => (range 5).sup (Check.deg ns)) /
    ((Fintype.card F.E - 2 ^ 16 : ℕ) : ℝ)
/-- The dealer's proofs under Fiat-Shamir, on the engine's table of all batches (`Slips.Dealer`): `q` calls of `H'` and the digest by the forger and by
the honest parties (at most 36 for each ask that reads seeds), and 18 for each call of the name oracle, where the proof counts one (the verifiers' calls are among the 36). Each call
may take a doomed proof out of doom or meet a coin, and two calls may collide on a digest. -/
def dealerTerm (F : Field₂) (b : Budget) : ℝ :=
  let q : ℝ := b.chain + 36 * b.reads + 18 * b.names
  q * (roundSound F + 1 / Fintype.card F.E + 1 / ((Fintype.card F.E - 2 ^ 16 : ℕ) : ℝ)) + q ^ 2 * (2 / 2 ^ 512)
/-- The signer's proofs: Lemma 6's chance for each run, and for each run a call of the weights oracle (the forger's, or one
of at most two by the honest parties for each ask that reads seeds) at the hidden seed of its prover's weights, before the
prover's halves are fixed. -/
def signerTerm (F : Field₂) (b : Budget) : ℝ :=
  b.runs * (hiddenSound F).toReal + b.runs * (b.weights + 2 * b.reads) / Fintype.card F.E
/-- **The bound** for each kind of slip. -/
def kindBound (F : Field₂) (b : Budget) : SlipKind → ℝ
  | .fresh => b.runs ^ 2 / 2 ^ 257
  | .clash => b.names * (65 * b.names + 64 * b.starts) / 2 ^ 512
  | .key => keyTerm b
  | .part => b.parts / 2 ^ 256 + keyTerm b
  | .coin => b.bodies / Fintype.card F.E
  | .dealerRel => dealerTerm F b
  | .signerRel => signerTerm F b
/-- **The bound** on the chance of a slip: the sum over the kinds. -/
def slipBound (F : Field₂) (b : Budget) : ℝ :=
  kindBound F b .fresh + kindBound F b .clash + kindBound F b .key + kindBound F b .part + kindBound F b .coin +
    kindBound F b .dealerRel + kindBound F b .signerRel

/-! ## The claims -/
section Claims
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable [EarlyRule] (W : World) (c : Corruption)
/-- The real game with the seeds of the hidden keys random, as `badGame`, which answers whether the first slip of the run
is of kind `k`. -/
def slipGame (Fpr : PairKey → Sid → Seed F M) (B : Forger F M W) (k : SlipKind) : W.Prog Prop := aside (ν F M) do
  let a ← (W.matrix).via fun y => call (Sum.inl y); let s ← sample Stock.key
  let (named, keys, x) ← (B.first (a, image a.2 s)).via fun y => call (Sum.inl y)
  let piece := update named c.party ((modq s.1, modq s.2) - ∑ p ∈ univ.erase c.party, named p)
  let (_, (z, _)) ← (B.rest x).serve (engine (Hook.random W c a s piece Fpr keys) a.2 c piece)
    (RState.init F M, RandState.init)
  pure (z.slips.head? = some k)
end Claims
/-- **The first slip is of kind `k`**, with chance at most `kindBound F b k`, for every fixed function in place of FIPS
204's hash and ExpandA, every `Fpr`, every corruption and every forger of the real game within the budget `b`. -/
def FirstSlip (k : SlipKind) : Prop := ∀ [EarlyRule] (H : Bytes → Out) (expandA : Rho → Mat) (F : Field₂) (M : EtaMac)
    (Fpr : PairKey → Sid → Seed F M) (c : Corruption) (B : Forger F M (.plain H expandA)) (b : Budget), B.Within b →
  let W : World := .plain H expandA
  W.Pr (slipGame W c Fpr B k) ≤ kindBound F b k
/-- **The chance of a slip.** For every fixed function in place of FIPS 204's hash and ExpandA, every `Fpr`, every
corruption, ordinary or strong game, and every forger of the real game within the budget `b`, a slip comes with chance at
most `slipBound`. -/
def BadBound : Prop := ∀ [EarlyRule] (H : Bytes → Out) (expandA : Rho → Mat) (F : Field₂) (M : EtaMac)
    (Fpr : PairKey → Sid → Seed F M) (strong : Bool) (c : Corruption) (B : Forger F M (.plain H expandA)) (b : Budget),
  B.Within b →
  let W : World := .plain H expandA
  W.Pr (badGame W c Fpr strong B) ≤ slipBound F b
end Nunatak.Engine
