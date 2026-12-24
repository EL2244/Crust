import GyreHelped.Engine.Witness.Relay.RateDefs
import GyreHelped.Engine.Witness.RunSigns
/-! # What the relay's witnesses claim

The adversaries are written in `Relay.Program`, the paths of a program in `Relay.Must` and `Relay.Never`, the end of a key generation
in `Relay.Defs` and the rate of an attempt in `Relay.RateDefs`. This file gathers the claims about them, with no proofs. In all of
them the corrupt parties are any that the rules allow (`Setup.Ok`) and follow the protocol on coins of their own (`Own`). The theorems
also ask for room for all processes (`M + N ≤ procs`) and a lock field of degree `d ≤ 32`; those on the bare layer ask for
`ℓ · d ≤ 3124`, as `Realizes` does; those on signing ask for a batch of one group, `T` signers, a level that helpers hold and senders
that meet both rules of a request; those on a win in the engine's game ask that one run may count (`1 ≤ count`); and those on the forger
that relays an attempt ask for two different messages (`out ≠ msg`) and room for the group's lanes (`κ ≤ n`). Some setups meet `Setup.Ok`
and have no such senders, and there the claims on signing are void. The controls ask for less, as their theorems show. -/
noncomputable section
namespace GyreHelped.Engine.Witness
open Classical Function Common Polynomial
open Finset hiding image
open Gyre.Circuit (KeyDraw)
open Gyre.Online (muOf wide)
open GyreHelped.Witness.Rate (worstRate meanLoad matrixTerm Regular)
open scoped BigOperators

variable {p : Setup} {L : Layer.LockField}

/-- The verdict of the stock verifier under a fixed hash. -/
def Accepted (H : Bytes → Out) (pk : PK) (m : Bytes) (σ : Sig) : Prop := accepts (LowerBounds.Exact.fixedHash H) 55 pk m σ = pure True

variable (H : Bytes → Out) (E : Rho → Mat) (sl : Key.Slots L) (w : Own p L)

/-! ## Key generation -/

/-- On every table whose batch 1 gives a draw, and all answers of the private oracles with coins off the nodes, every path of the
relay of key generation ends with that draw's key made. -/
def KeyRelays (r : Run p) : Prop := ∀ (ω : Table p L) (k : KeyDraw) (O : Fix p L), DrawsKey (w.lanes ω 1 r (.inr ()) 1) k → O.Ok →
  (∀ z, Off (O (.coin z))) → Must O H E sl ω (relayKey E sl w r) State.empty (KeyDone E sl w ω r k)
/-- The forger that relays one key generation makes at most 21 calls of the coin hash, none of `G`, no batch and one key generation; it wins
with chance at least `99/100` (which needs `1 ≤ count`); and the term for luck at these counts is at most `2^-300`. -/
def WinsRelayed (r : Run p) (count n : ℕ) : Prop :=
  Bounded (relayForger H E sl w r) 21 0 0 1 ∧ (99 / 100 : ℝ) ≤ (Layer.W H E).Pr (game H E sl count n (relayForger H E sl w r)) ∧
    luck p 21 0 1 ≤ 1 / 2 ^ 300
/-- Against the forger that relays one key generation, the simulator of `Realizes` for the first run wins the bare layer with chance
at least `98/100`. That forger asks for no batch, hand-off, take, round or value of `G`, so this tests the planting of the key alone, and
only at a hash under which the verdict reads the key (`UnplantedLoses`). -/
def WinsBare (r : Run p) (n : ℕ) : Prop :=
  (98 / 100 : ℝ) ≤ (Layer.W H E).Pr (Bare.game H E p.T p.Cs p.Cs' n (toBare H E sl 0 n (relayForger H E sl w r)))

/-! ## Tables -/

/-- The count of members of `Fin m` outside `X` and below `n`: the number that an honest party's process or nonce gets when the honest
parties start in order. -/
def rank {m : ℕ} (X : Finset (Fin m)) (n : ℕ) : ℕ := #{i : Fin m | i ∉ X ∧ i.val < n}
/-- The name of the batch that the relay starts: an honest helper's nonce is the count of honest helpers before it. -/
def relayRid (r : Run p) (t : TaskNo p) : Rid p := ⟨r, t, fun j => w.nonce (if j ∈ p.Ch then none else some (rank p.Ch j.val))⟩
/-- The outputs of group 0 of the relay's batch, in the clear, under the matrix `A`. -/
def clearOut (ω : Table p L) (r : Run p) (t : TaskNo p) (h0 : 0 < t.val) (A : Mat) : Circuit.Out p.κ (Fin p.κ → Fq) :=
  (Circuit.groups LinearMap.id t.val A (w.lanes ω p.κ r (ridDealing (relayRid w r t)) 0)).run.2 ⟨0, h0⟩
/-- In the clear on the table, batch 1 of key generation gives the draw `k`, and lane `l` of the batch is live and holds the draw `δ`. -/
def Drawn (ω : Table p L) (r : Run p) (t : TaskNo p) (h0 : 0 < t.val) (l : Fin p.κ) (k : KeyDraw) (δ : Circuit.Draw) : Prop :=
  DrawsKey (w.lanes ω 1 r (.inr ()) 1) k ∧ DrawsLane (E k.2.2) (clearOut w ω r t h0 (E k.2.2)) l δ
/-- The signature, if any, of the attempt on these draws and the message, after the lane's `D`. -/
def clearSig (ω : Table p L) (r : Run p) (t : TaskNo p) (h0 : 0 < t.val) (l : Fin p.κ) (msg : Bytes) (k : KeyDraw)
    (δ : Circuit.Draw) : Option Sig :=
  (tryOut H (E k.2.2) k.key (fun c => (clearOut w ω r t h0 (E k.2.2)).d c l)
    (muOf H (.of (k.2.2, E k.2.2) (image (E k.2.2) k.key)) msg) δ.hid.2.1 δ.hid.1 δ.hid.2.2).2
/-- In the clear on the table, the draws are `k` and `δ`, and the attempt on them passes with the signature `σ`. -/
def Passing (ω : Table p L) (r : Run p) (t : TaskNo p) (h0 : 0 < t.val) (l : Fin p.κ) (msg : Bytes) (k : KeyDraw) (δ : Circuit.Draw)
    (σ : Sig) : Prop := Drawn E w ω r t h0 l k δ ∧ clearSig H E w ω r t h0 l msg k δ = some σ
/-- The table `ω` keeps of `ω₁` every key `Kᵢ` and blind and every stream, but those between helpers outside `C'` at two takes: the
tape of batch 1 of the run's key generation and the tape of the signing batch `rid`. At these too it keeps every place from which a
cover is read, so every dealer's covers, and the `h` helpers of `C'` keep their points of each random sharing, so the sharings' upper
coefficients are as free as in `ω₁`. -/
structure Keeps (ω₁ ω : Table p L) (rid : Rid p) : Prop where
  coins : ω.2 = ω₁.2
  streams : ∀ r d k a b, ω.streams r d k a b ≠ ω₁.streams r d k a b →
    r = rid.run ∧ ((d = .inr () ∧ k = 1) ∨ (d = ridDealing rid ∧ k = 0)) ∧ ∃ i j, a = .inl i ∧ b = .inl j ∧ i ∉ p.C' ∧ j ∉ p.C'
  covers : ∀ r d k a b u, ω.streams r d k a b (Deal.place .cover u) = ω₁.streams r d k a b (Deal.place .cover u)
  keyPoints : ∀ j ∈ p.C', ∀ x < Key.tapeLen,
    (w.tape ω 1 rid.run (.inr ()) 1 x).eval (helperPt j) = (w.tape ω₁ 1 rid.run (.inr ()) 1 x).eval (helperPt j)
  signPoints : ∀ j ∈ p.C', ∀ x < rid.task.val * Circuit.size p.κ,
    (w.tape ω p.κ rid.run (ridDealing rid) 0 x).eval (helperPt j) = (w.tape ω₁ p.κ rid.run (ridDealing rid) 0 x).eval (helperPt j)
/-- The draw with the masks `m` and `m'` (as indices), the dither `u` and `y = m`. -/
def maskDraw (m : Vec 5 (Fin 576)) (m' : Vec 6 (Fin 18)) (u : Vec 6 (ZMod 16)) : Circuit.Draw :=
  (wide fun i => -292 + ((m i : ℕ) : ℤ), m, m', u)

/-! ## Signing -/

section Signing
variable (r : Run p) (t : TaskNo p) (h0 : 0 < t.val) (S : Finset (Fin p.N)) (level : ℕ) (senders : Finset (Fin p.M)) (l : Fin p.κ)
  (msg : Bytes)
/-- On every table on which the attempt passes in the clear, its signature is accepted, and on any answers of the private oracles
with coins off the nodes every path of the relay ends in it, in a state where the run alone counts, its key is the draw's, the
message is signed and every honest signer's view passes the test of round 3; and no start, hand-off, take or round is refused. -/
def SignsRelayed : Prop :=
  ∀ ω k δ σ, Passing H E w ω r t h0 l msg k δ σ →
    accepts (LowerBounds.Exact.fixedHash H) 55 (.of (k.2.2, E k.2.2) (image (E k.2.2) k.key)) msg σ = pure True ∧
    ∀ O : Fix p L, O.Ok → (∀ z, Off (O (.coin z))) →
      (Must O H E sl ω (relaySigner H E sl w r t S level senders l msg) State.empty fun y s =>
        y = (r, msg, σ) ∧ s.born = [r] ∧ keyOf E ω s r = ((k.2.2, E k.2.2), image (E k.2.2) k.key) ∧ s.Signed r msg ∧
        ∃ lab : Label p, lab.rid = relayRid w r t ∧ lab.req.signers = S ∧ lab.req.senders = senders ∧
          ∀ j ∈ S \ p.Cs, Answered H s (k.2.2, E k.2.2) (image (E k.2.2) k.key) (lab, 0, l) j) ∧
      Never O H E sl ω refused (relaySigner H E sl w r t S level senders l msg) State.empty
/-- On every table on which the attempt fails in the clear, every path of the relay ends in a state where each honest signer was
asked round 3, and no move of round 3 is answered on it. -/
def RefusesRelayed : Prop :=
  ∀ ω k δ, Drawn E w ω r t h0 l k δ → clearSig H E w ω r t h0 l msg k δ = none → ∀ O : Fix p L, O.Ok → (∀ z, Off (O (.coin z))) →
    (Must O H E sl ω (relaySigner H E sl w r t S level senders l msg) State.empty fun _ s =>
      ∃ lab : Label p, lab.rid = relayRid w r t ∧ lab.req.signers = S ∧ ∀ j ∈ S \ p.Cs, (s.v3 (lab, 0, l) j).isSome) ∧
    Never O H E sl ω answered3 (relaySigner H E sl w r t S level senders l msg) State.empty
/-- The play ends in a signature on the message that the stock verifier accepts under the key of run `r`, which counts; the message
is signed, and the view of every honest signer of `S` passes the test of round 3 on lane `l` of a label for `S`. -/
def SignedEnd (y : Run p × Bytes × Sig) (s : State p L) (ω : Table p L) : Prop :=
  y.1 = r ∧ y.2.1 = msg ∧ Accepted H (PK.of (keyOf E ω s r).1 (keyOf E ω s r).2) msg y.2.2 ∧ r ∈ s.born ∧ s.Signed r msg ∧
    ∃ lab : Label p, lab.rid.run = r ∧ lab.req.signers = S ∧ ∀ j ∈ S \ p.Cs, Answered H s (keyOf E ω s r).1 (keyOf E ω s r).2 (lab, 0, l) j
/-- The chance that the relay's play ends signed. -/
def signChance : ℝ := (Layer.W H E).Pr do
  let (y, s, ω) ← play H E sl (relaySigner H E sl w r t S level senders l msg); pure (SignedEnd H E r S l msg y s ω)
/-- The chance, over the uniform table, that the attempt passes in the clear. -/
def passChance : ℝ := Env.closed.Pr ((fun ω => ∃ k δ σ, Passing H E w ω r t h0 l msg k δ σ) <$> sample (unif (Table p L)))

/-- What the witness says of the relay that signs `msg` on lane `l` with the signers `S`, the level and the senders.
(1) A table on which batch 1 of key generation is not void gives a key, and with a live lane the values of an attempt.
(2) If the attempt passes, every path ends in its accepted signature (`SignsRelayed`). (3) If it fails, each honest signer is asked
round 3 and none answers (`RefusesRelayed`). (4) Beside any table (`Keeps`), for each key and all masks and dithers, there is one on
which the attempt passes (with `y = m`) and one on which it fails (with `ξ = 0`). (5) The play ends signed with a positive chance. (6) The relay calls the coin hash at most 31
times and `G` at most `2T - 1` times, and starts one batch and one key generation, so it lies within the counts of `Realizes`. -/
def RelaySigns : Prop :=
  (∀ ω, (Key.circuit LinearMap.id (w.lanes ω 1 r (.inr ()) 1)).run.2 ≠ none → ∃ k, DrawsKey (w.lanes ω 1 r (.inr ()) 1) k ∧
    ((clearOut w ω r t h0 (E k.2.2)).void l = false → ∃ δ, Drawn E w ω r t h0 l k δ)) ∧
  SignsRelayed H E sl w r t h0 S level senders l msg ∧ RefusesRelayed H E sl w r t h0 S level senders l msg ∧
  (∀ ω₁ k m m' u, (∃ ω σ, Keeps w ω₁ ω (relayRid w r t) ∧ Passing H E w ω r t h0 l msg k (maskDraw m m' u) σ) ∧
    ∃ ω, Keeps w ω₁ ω (relayRid w r t) ∧ Drawn E w ω r t h0 l k (0, m, m', u) ∧ clearSig H E w ω r t h0 l msg k (0, m, m', u) = none) ∧
  0 < signChance H E sl w r t S level senders l msg ∧
  Bounded (relaySigner H E sl w r t S level senders l msg) 31 (2 * p.T - 1) 1 1
variable (p) in
/-- The chance that a coin falls on one of the 33 nodes of the folds, in `31 (M + 1)` reads: the coordinator and each helper read each
of at most 31 coins. It is below `2^-347` for `M ≤ 1024`. -/
def nodeTerm : ℝ := 33 * (31 * (p.M + 1)) / (q : ℝ) ^ 16
/-- The relay signs with at least the chance that the attempt passes in the clear, less the chance of a coin on a node. -/
def SignsAsOften : Prop := passChance H E w r t h0 l msg - nodeTerm p ≤ signChance H E sl w r t S level senders l msg
/-- The chance that the attempt passes in the clear is the rate of one attempt on a live lane under a fresh key (`keyLive`, `laneRate`), at
least `97/100` of its rate after the worst `D`. So the relay signs with chance at least `97/100` of an eighth of one less the mean load of
hints, less twice the term for the matrix, both premises on a fixed ExpandA, less the term for nodes; and at least `1/21` if the mean load is at
most `3/5` and the term for the matrix at most `2^-100` (`Regular`). -/
def SignsAtRate : Prop :=
  passChance H E w r t h0 l msg = keyLive * laneRate H E msg p.κ l ∧ 97 / 100 * worstRate H E msg ≤ passChance H E w r t h0 l msg ∧
    97 / 100 * ((1 - meanLoad H E msg) / 8 - 2 * matrixTerm E) - nodeTerm p ≤ signChance H E sl w r t S level senders l msg ∧
    (Regular H E msg → 1 / 21 ≤ signChance H E sl w r t S level senders l msg)
/-- Over a uniform table in place of ExpandA, drawn apart from the hash and the message, the relay signs with chance at least `1/20` in
the mean. -/
def SignsOverTable : Prop := 1 / 20 ≤ 𝔼 E, signChance H E sl w r t S level senders l msg

/-! ## Relay, then forge -/

variable (out : Bytes)
/-- The forger that relays one attempt on `msg` and then forges on `out` makes at most 31 calls of the coin hash and at most `2T - 1` of `G`,
one batch and one key generation; it wins with at least the chance that the attempt passes in the clear, less `2^-340`, so with
chance at least `1/21` under `Regular` (which needs `1 ≤ count`, `out ≠ msg` and `κ ≤ n`); and the term for luck at these counts is at
most `2^-300`. -/
def ForgesRelayed (count n : ℕ) : Prop :=
  Bounded (relayThenForge H E sl w r t S level senders l msg out) 31 (2 * p.T - 1) 1 1 ∧
    passChance H E w r t h0 l msg - 1 / 2 ^ 340 ≤
      (Layer.W H E).Pr (game H E sl count n (relayThenForge H E sl w r t S level senders l msg out)) ∧
    (Regular H E msg → 1 / 21 ≤ (Layer.W H E).Pr (game H E sl count n (relayThenForge H E sl w r t S level senders l msg out))) ∧
    luck p 31 1 1 ≤ 1 / 2 ^ 300
/-- Against the forger that relays one attempt and then forges, the simulator of `Realizes` for the first run wins the bare layer with
at least the chance that the attempt passes in the clear, less `2^-299`, so with chance at least `1/21` under `Regular`. So with that chance
the simulator answers each start, hand-off, take and round, and its replies give a mask in its range and a signature that the stock
verifier accepts under the key that opened in its key generation. -/
def ForgesBare (n : ℕ) : Prop :=
  let win := (Layer.W H E).Pr (Bare.game H E p.T p.Cs p.Cs' n (toBare H E sl 0 n (relayThenForge H E sl w r t S level senders l msg out)))
  passChance H E w r t h0 l msg - 1 / 2 ^ 299 ≤ win ∧ (Regular H E msg → 1 / 21 ≤ win)
end Signing

/-! ## Controls: other simulators -/

/-- What answers the adversary's moves inside a simulator, from the bare layer's key, a table and a state. -/
abbrev SimHost (p : Setup) (L : Layer.LockField) (σ : Type) := (Rho × Mat) × Vec 6 Fq → Table p L → (mv : Move p L) → σ →
  Act p L (BareQ H E p L) (BareR H E p L) (mv.Reply × σ)
/-- The chance that a simulator in the form of `toBare`, with the host `host` in place of `simAnswer`, wins the bare layer with `n`
hand-offs against the adversary. -/
def bareChance {σ : Type} (𝒜 : Adversary p L) (n : ℕ) (host : SimHost H E p L σ) (z : σ) : ℝ :=
  (Layer.W H E).Pr (Bare.game H E p.T p.Cs p.Cs' n fun pk => do
    let ω ← sample (unif (Table p L))
    let (y, _) ← aside Oracle.law (𝒜.serve (host pk ω) z)
    pure y.2)
/-- The first state of the simulator of `Realizes`. -/
def simStart : SimState p L := ⟨State.empty, false, 0, fun _ => none⟩
/-- The reply that says nothing: no value, an empty list, `false` or zero. -/
def silence : (mv : Move p L) → mv.Reply
  | .coin _ => 0 | .oracle _ => 0 | .start .. => none | .keygen .. => none | .nonce _ => none | .handoff .. => []
  | .accept .. => false | .receive .. => false | .round1 .. => none | .round2 .. => none | .round3 .. => none | .join .. => []
  | .deal .. => [] | .take .. => [] | .send _ => [] | .shown .. => [] | .echo _ => [] | .pass _ => [] | .lists .. => []
  | .sealed .. => [] | .toss _ => []
/-- The simulator's host, deaf to one kind of move: it answers each move of that kind with nothing, and the others as `simAnswer` does. -/
def deafTo (κ : Kind) (g n : ℕ) : SimHost H E p L (SimState p L) := fun pk ω mv z =>
  if kindOf mv = some κ then pure (silence mv, z) else simAnswer H E sl g n pk ω mv z
/-- Control: `toBare` is the simulator of `bareChance` with the host `simAnswer`. The same simulator, deaf to any one kind of move (start,
hand-off, take, round 1, 2 or 3, or `G`), never wins against the adversary, nor does any host that gives nothing to each move of one
kind. -/
def DeafLoses (𝒜 : Adversary p L) (n : ℕ) : Prop :=
  bareChance H E 𝒜 n (simAnswer H E sl 0 n) simStart = (Layer.W H E).Pr (Bare.game H E p.T p.Cs p.Cs' n (toBare H E sl 0 n 𝒜)) ∧
  (∀ κ, bareChance H E 𝒜 n (deafTo H E sl κ 0 n) simStart = 0) ∧
  ∀ (κ : Kind) (σ : Type) (host : SimHost H E p L σ) (z : σ),
    (∀ pk ω mv z, kindOf mv = some κ → Leaves (fun y => unheard mv y.1 = true) (host pk ω mv z)) → bareChance H E 𝒜 n host z = 0
/-- A host that answers each call of `G` from a function `Γ` of the signer and the seed, and the other moves as `host` does. -/
def withG {Q σ : Type} {R : Q → Type} (Γ : Fin p.N → L.F → Fin 640 → Fq) (host : (mv : Move p L) → σ → Prog Q R (mv.Reply × σ)) :
    (mv : Move p L) → σ → Prog Q R (mv.Reply × σ)
  | .oracle y, z => pure (Γ y.2.1 y.2.2, z)
  | mv, z => host mv z
/-- Control: a simulator that answers the adversary's calls of `G` from a uniform function that no other answer reads, and so does not pass
them to the bare layer, wins with chance at most `2^-1920`, however it answers the other moves (as `simAnswer` does, for one). -/
def OwnGLoses (𝒜 : Adversary p L) (n : ℕ) : Prop := ∀ (σ : Type) (host : SimHost H E p L σ) (z : σ),
  𝔼 Γ, bareChance H E 𝒜 n (fun pk ω => withG Γ (host pk ω)) z ≤ 1 / 2 ^ 1920
/-- The hash that copies its input: byte `i` of the answer is byte `i` of the input, or zero. Under it the commitment hash of an accepted
signature begins with the seed of the key. -/
def copyHash : Bytes → Out := fun x i => x.getD i 0
/-- The simulator's host with no planting: it answers the moves outside signing as the game does on its own table, and the moves of
signing as `simAnswer` does. -/
def unplanted (g n : ℕ) : SimHost H E p L (SimState p L) := fun pk ω mv z =>
  if kindOf mv = none then (fun y => (y.1, { z with s := y.2 })) <$> answer H E sl ω mv z.s else simAnswer H E sl g n pk ω mv z
/-- Control, under the hash that copies its input: the simulator with no planting, the game's own host (which ignores the bare layer), and
any simulator whose answers outside signing neither read the bare layer's key nor call that layer, win with chance at most `2^-256`.
At a hash under which the verdict does not read the key, such as a constant one, these simulators are not shown to lose. -/
def UnplantedLoses (𝒜 : Adversary p L) (n : ℕ) : Prop :=
  bareChance copyHash E 𝒜 n (unplanted copyHash E sl 0 n) simStart ≤ 1 / 2 ^ 256 ∧
  bareChance copyHash E 𝒜 n (fun _ ω => answer copyHash E sl ω) State.empty ≤ 1 / 2 ^ 256 ∧
  ∀ (σ : Type) (host : SimHost copyHash E p L σ) (z : σ), (∀ pk pk' ω mv z, kindOf mv = none →
    host pk ω mv z = host pk' ω mv z ∧ (host pk ω mv z).Calls Sum.isLeft 0) → bareChance copyHash E 𝒜 n host z ≤ 1 / 2 ^ 256
end GyreHelped.Engine.Witness
