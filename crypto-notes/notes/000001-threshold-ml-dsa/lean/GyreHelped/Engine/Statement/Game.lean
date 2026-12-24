import GyreHelped.Engine.Statement.Check
import GyreHelped.Engine.Statement.Bare
import GyreHelped.Engine.Statement.KeyCircuit
import GyreHelped.Engine.Statement.Circuit
import GyreHelped.Engine.Statement.Deal
/-! # Helped Gyre's engine: the parties, the adversary and the game

This file states the engine of helped Gyre as one game. `M` helpers, at most `h` of them corrupt, run *batches* that
prepare attempts on packed shares (`Shares`, `Check`), hand them off to signers, and run key generation. `N` holders, at
most `T - 1` of them corrupt, hold the keys and sign. The adversary is the coordinator and the network: it starts every
process, drives each step of each, and chooses every message that a corrupt party sends or that the coordinator relays.

**What is ideal.** Streams between two honest parties are entries of a table `ω`, drawn at the start, that nobody else
reads; the values of a stream with a corrupt end are named by the adversary when the honest end first reads it: at its dealing
for a stream from it (a helper's streams to the holders, for its masks, at its first dealing of key generation), at its take
for a stream to it. A MAC is
an entry in the log `said`: a test of MACs passes exactly when every honest author has made that entry. Digests, names and
labels are the values that they hash, and an honest helper's nonce is the number of its process. The coin hash and `G` are
random oracles, and the hand-off's streams between honest parties and the pads of signing are drawn when first read. So
this game leaves out the terms of the design for links, MACs, pair keys and collisions of hashes. Corruption is static, one
committee with one set of corrupt parties serves every run, and no party is copied or restarted. One corrupt helper can halt key
generation and the preparation of a batch without being named, and at 3 of 5 in setting A a hand-off needs all five senders. Key generation's two batches
have no list of nonces of their own, and their echoes and coins read the whole view of key generation.

**The state holds no secret.** It lists the processes, their views of the common data, what was named or delivered to them at
each take, the log `said`, the runs that count, the spent groups, the holders' nonces and the takes. What a party holds is a
function of the table and the state: a helper's plans (`Proc.signPlan`, `Proc.keyPlan`), its key (`helperKey`), a holder's key
(`holderKey`).

**Key generation** runs once for each party and run: each holder deals its key `Kᵢ` and each helper a blind, batch 1 makes
the key, the test of form checks the dealings, `ρ` and `t` open as sealed lists, batch 2 makes each `σᵢ`, and the last echo
stores the key. A run *counts* once an
honest helper has sent its points of `ρ`; its key is `(ρ, A s₁ + s₂)` at 0 through the points of `h + 1` honest helpers.

**Signing.** A helper starts a batch under the key of a run; after it passes, a request names groups, signers with a nonce
of each, a level and senders, and each sender sends its points less its streams and says the request's label. A signer takes
a label once every honest sender has said it and the label's run counts, striking its nonce at the first take that names it and
meets the rules (a request that breaks them strikes none), and then runs the three rounds of `GyreHelped.Layer` on each
attempt of the label, named by label, group and lane.

**The adversary wins** with a signature that the stock verifier accepts under the key of a run that counts, on a message
that is not signed under that run, in a play with at most `count` runs that count and at most `n` lanes taken under each. -/
noncomputable section
namespace GyreHelped.Engine
open Classical Finset Function Common Polynomial
open scoped BigOperators

/-! ## The setup -/

/-- `N` holders with threshold `T` and `M` helpers, at most `h` of them corrupt, with `κ` lanes (`Geometry`); the levels `κ'`
at which helpers hold each holder's key; setting A (helpers are the holders) or B; the corrupt helpers `Ch` and holders `Cs`;
and caps on the runs of key generation, on processes and nonces, on the groups of a batch and on the places of a stream. -/
structure Setup extends Geometry where
  (N T : ℕ) (levels : List ℕ) (settingA : Bool) (Ch : Finset (Fin M)) (Cs : Finset (Fin N))
  (runs procs groups len : ℕ)

/-- The design's rules, with wider bounds on levels, on `M` and on `T` (the design asks `2 ≤ M ≤ 128`, and `T ≥ 2` in setting A): the geometry's, `T ≤ N ≤
1024`, at most `h` corrupt helpers and `T - 1` corrupt holders,
`κ ≤ κ'` and `κ' + 2h ≤ M` at each level, no level twice, and in setting A, `M = N` and `h = T - 1` with one set of corrupt
parties. The cap on the places of a stream lies above every place that a dealing reads, for a lock field with `ℓ · d ≤ 3124`.
A take needs more than `D₀ + h + κ' - 1` senders, so a level `κ'` is of use only when `κ' + κ + 2h - 1 ≤ M`; `Ok` does not ask
it, and with no such level every take is refused. The design refuses a level above `M - 2h - κ + 1`. -/
def Setup.Ok (p : Setup) : Prop :=
  p.toGeometry.Ok ∧ 1 ≤ p.T ∧ p.T ≤ p.N ∧ p.N ≤ 1024 ∧ #p.Ch ≤ p.h ∧ #p.Cs < p.T ∧
    (∀ l ∈ p.levels, p.κ ≤ l ∧ l + 2 * p.h ≤ p.M) ∧ p.levels.Nodup ∧
    (p.settingA = true → p.M = p.N ∧ p.h = p.T - 1 ∧
      ∀ (j : Fin p.M) (i : Fin p.N), j.val = i.val → (j ∈ p.Ch ↔ i ∈ p.Cs)) ∧ 2 ^ 60 ≤ p.len

/-- The first `n` members of `Fin m` outside `X`, in order. -/
def firstOut {m : ℕ} (X : Finset (Fin m)) (n : ℕ) : Finset (Fin m) := {j | j ∉ X ∧ #{i | i ∉ X ∧ i < j} < n}
namespace Setup
variable (p : Setup)
/-- `C'`: the corrupt helpers, with the first honest ones added up to `h`. -/
def C' : Finset (Fin p.M) := p.Ch ∪ firstOut p.Ch (p.h - #p.Ch)
/-- `Cs'`: the corrupt holders, with the first honest ones added up to `T - 1`. -/
def Cs' : Finset (Fin p.N) := p.Cs ∪ firstOut p.Cs (p.T - 1 - #p.Cs)
/-- `n` helpers outside `C'`, so honest: `D₀ + 1` of them fix a sharing of a batch, and `h + 1` one of key generation. -/
def J (n : ℕ) : Finset (Fin p.M) := firstOut p.C' n
/-- The least honest helper. -/
def first : Finset (Fin p.M) := firstOut p.Ch 1
end Setup

/-! ## Names -/

variable {p : Setup} {L : Layer.LockField}
/-- A run of key generation. -/
abbrev Run (p : Setup) := Fin p.runs
/-- A nonce. An honest helper's nonce is the number of its process, and an honest holder's the number of its nonce; a
listed nonce may be any. -/
abbrev Nonce (p : Setup) := Fin p.procs
/-- The task of a signing batch: its number of groups. -/
abbrev TaskNo (p : Setup) := Fin (p.groups + 1)
/-- A party: a helper or a holder. In setting A helper `j` and holder `j` are one party, which has no process of key
generation as a holder. -/
abbrev Role (p : Setup) := Fin p.M ⊕ Fin p.N
/-- A party is corrupt. -/
def Role.Bad : Role p → Prop | .inl j => j ∈ p.Ch | .inr i => i ∈ p.Cs
/-- The name of a signing batch: the run of its key, its task, and the nonces of all `M` helpers in order. -/
structure Rid (p : Setup) where (run : Run p) (task : TaskNo p) (nonces : Fin p.M → Nonce p)
/-- The public part of one group, lane by lane: whether the lane is void, and `D` read modulo 1024. -/
abbrev Pub (p : Setup) := Fin p.κ → Bool × Vec 6 Fq
/-- A request for a hand-off: groups of the batch, `T` signers with a nonce of each, a level and the senders. -/
structure Request (p : Setup) where
  (groups : List ℕ) (signers : Finset (Fin p.N)) (nonces : Fin p.N → Nonce p) (level : ℕ) (senders : Finset (Fin p.M))
/-- The rules that a sender and a signer test: some groups, none twice; `T` signers; a level that helpers hold; and
senders with `|H'| > D₀ + h + κ' - 1` and `2|H'| > M + h`. -/
def Request.Rules (rq : Request p) : Prop :=
  rq.groups ≠ [] ∧ rq.groups.Nodup ∧ #rq.signers = p.T ∧ rq.level ∈ p.levels ∧
    p.D₀ + p.h + rq.level - 1 < #rq.senders ∧ p.M + p.h < 2 * #rq.senders
/-- A label: the batch, the request and the public part of its groups, in the order of the request. -/
structure Label (p : Setup) where (rid : Rid p) (req : Request p) (pub : List (Pub p))
/-- An attempt: a label, a group and a lane. -/
abbrev Name (p : Setup) := Label p × ℕ × Fin p.κ
/-- The public part of the attempt's lane, if the label names its group. -/
def Name.pub (a : Name p) : Option (Bool × Vec 6 Fq) :=
  (a.1.req.groups.idxOf? a.2.1).bind fun i => (a.1.pub[i]?).map fun P => P a.2.2

/-! ## The table of coins -/

/-- What a dealing belongs to: a signing batch (its task and nonces), or key generation. -/
abbrev Dealing (p : Setup) := (TaskNo p × (Fin p.M → Nonce p)) ⊕ Unit
/-- A place in the table of streams: the run, the dealing, the take (up to eight), the party that deals, the party that takes, and
the place. -/
abbrev Slot (p : Setup) := Run p × Dealing p × Fin 8 × Role p × Role p × Fin p.len
/-- The table, drawn at the start: every stream between two parties, and in each run the key `Kᵢ` of each holder and the blind
of each helper (sixteen values). -/
abbrev Table (p : Setup) (L : Layer.LockField) :=
  (Slot p → Fq) × (Run p × Fin p.N × Fin L.ℓ → L.F) × (Run p × Fin p.M × Fin 16 → Fq)
instance : Fintype (Table p L) := instFintypeProd _ _
/-- The stream of take `k` of a dealing, from party `a` to party `b`. -/
def Table.streams (ω : Table p L) (r : Run p) (d : Dealing p) (k : ℕ) (a b : Role p) (x : ℕ) : Fq :=
  if h : k < 8 ∧ x < p.len then ω.1 (r, d, ⟨k, h.1⟩, a, b, ⟨x, h.2⟩) else 0
/-- The key `Kᵢ` of holder `i` in run `r`. -/
def Table.key (ω : Table p L) (r : Run p) (i : Fin p.N) : Fin L.ℓ → L.F := fun x => ω.2.1 (r, i, x)
/-- The blind of helper `a` in run `r`. -/
def Table.blind (ω : Table p L) (r : Run p) (a : Fin p.M) : Ext Fq := fun e => ω.2.2 (r, a, e)

/-! ## Processes, the log and the state -/

/-- A party's process: its party and run; its task (read in a signing batch); the nonces that it joined and the public key of its
run (a signing batch); for each dealing, what the adversary named of the streams from its party to corrupt parties and the
dealing's counts; for each take, what the adversary named of the streams from corrupt parties to it and what was delivered to it
from each party; its view of the common data; and whether it has stopped. `κ` is the batch's lanes, or 1 in key generation. -/
structure Proc (p : Setup) (κ : ℕ) where
  (party : Role p) (run : Run p) (task : TaskNo p) (nonces : Option (Fin p.M → Nonce p)) (pk : Rho × Vec 6 Fq)
  (dealNamed : List (Role p → ℕ → Fq)) (counts : List Deal.Count)
  (takeNamed : List (Role p → ℕ → Fq)) (got : List (Role p → List Fq))
  (view : List (Input κ)) (halted : Bool)
/-- A new process, which has done nothing. -/
def Proc.start {κ : ℕ} (x : Role p) (r : Run p) (t : TaskNo p) (pk : Rho × Vec 6 Fq) : Proc p κ :=
  ⟨x, r, t, none, pk, [], [], [], [], [], false⟩
/-- An entry in the log of MACs, made by an honest helper. -/
inductive Said (p : Setup)
  /-- An echo in a signing batch, on the helper's view. -/
  | echo (rid : Rid p) (V : List (Input p.κ))
  /-- An echo in key generation. -/
  | keyEcho (r : Run p) (V : List (Input 1))
  /-- A sealed list of key generation, on the view: the helper's points. -/
  | sealed (r : Run p) (V : List (Input 1)) (v : List Fq)
  /-- A sender's MACs on a label. -/
  | label (lab : Label p)
  /-- Setting B: the last message of key generation to holder `i`, on the view. -/
  | toHolder (r : Run p) (V : List (Input 1)) (i : Fin p.N)
/-- What a holder of setting B reads when it stores a key: the view of the helpers' last messages, and for each corrupt helper what
it sent every holder, what it sent this holder and its stream to this holder, as the adversary named them. -/
structure Received (p : Setup) where
  (view : List (Input 1)) (y : Fin p.M → ℕ → Fq) (got : Fin p.M → List Fq) (named : Fin p.M → ℕ → Fq)
/-- The state. `born` lists the runs that count, in order. `accepted` holds, for each holder of setting B that stored a key, its
run and what it read. `spent` holds pairs of a sender's process and a group. `nonces` lists the holders' nonces with whether each is
live. `takes` holds each honest take: the signer, the label, and the streams from corrupt senders that the adversary named, by
group. `msg1`, `e2` and `v3` record, for each attempt and honest signer, the message of its round 1, the reply of its round 2 and
the replies of its round 3. -/
structure State (p : Setup) (L : Layer.LockField) where
  (batches : List (Proc p p.κ)) (keys : List (Proc p 1)) (said : List (Fin p.M × Said p)) (born : List (Run p))
  (accepted : List (Fin p.N × Run p × Received p)) (spent : List (ℕ × ℕ))
  (nonces : List (Fin p.N × Bool)) (takes : List (Fin p.N × Label p × (ℕ → Fin p.M → Layer.Share L p.N)))
  (msg1 : Name p → Fin p.N → Option Bytes) (e2 : Name p → Fin p.N → Option (Fin 308 → Fq))
  (v3 : Name p → Fin p.N → Option (Vec 5 Fq × Vec 6 Fq))
/-- The empty state. -/
def State.empty : State p L := ⟨[], [], [], [], [], [], [], [], fun _ _ => none, fun _ _ => none, fun _ _ => none⟩

/-! ## What a party holds -/

/-- The number of takes in a view. -/
def takesIn {κ : ℕ} (V : List (Input κ)) : ℕ := (V.filter fun i => i matches .taken).length
/-- The stream of take `k` from party `a` to party `b`, as process `x` reads it: as the adversary named it, at `x`'s take, if `a` is
corrupt and `b` is `x`'s party, or at `x`'s dealing if `a` is `x`'s party and `b` is corrupt; from the table otherwise. -/
def Proc.stream {κ : ℕ} (ω : Table p L) (x : Proc p κ) (d : Dealing p) (k : ℕ) (a b : Role p) : ℕ → Fq :=
  if b = x.party ∧ a.Bad then (x.takeNamed.getD k fun _ _ => 0) a
  else if a = x.party ∧ b.Bad then (x.dealNamed.getD k fun _ _ => 0) b
  else ω.streams x.run d k a b
/-- The streams among helpers of take `k`, as process `x` reads them. -/
def Proc.streams {κ : ℕ} (ω : Table p L) (x : Proc p κ) (d : Dealing p) (k : ℕ) : Deal.Streams p.M :=
  fun i j => x.stream ω d k (.inl i) (.inl j)
/-- What helper process `x` holds from its take `k`, once it has made that take in the view `V`: the random sharings and the covers
that it extracts (`Deal.tape`, `Deal.covers`), from the take's streams, the values delivered to it and the dealing's counts.
Before the take it holds nothing, and a plan reads no place of a take that it has not made. -/
def Proc.held {κ : ℕ} (ω : Table p L) (x : Proc p κ) (d : Dealing p) (V : List (Input κ)) (k : ℕ) : (ℕ → Fq) × (ℕ → Fq) :=
  match x.party with
  | .inl j => if k < takesIn V then
      let got : Fin p.M → List Fq := fun i => (x.got.getD k fun _ => []) (.inl i)
      (Deal.tape ⟨p.M, p.h, κ⟩ (x.streams ω d k) got j,
        Deal.covers ⟨p.M, p.h, κ⟩ (x.counts.getD k ⟨0, 0⟩) (x.streams ω d k) got j)
    else (0, 0)
  | .inr _ => (0, 0)
/-- What a helper holds of public lane values: their value at its point. -/
def pubAt {κ : ℕ} (j : Fin p.M) : (Fin κ → Fq) →ₗ[Fq] Fq := At κ (helperPt j)

/-! ## Key generation's dealing -/

/-- Holder `i`'s key `Kᵢ` by coordinates in the basis of the slots: element `e` and coordinate `c` at place `e · d + c`. -/
def keyValues (sl : Key.Slots L) (K : Fin L.ℓ → L.F) : ℕ → Fq := Key.flat (N := 1) fun _ e c => sl.coords (K e) c
/-- The party that deals holder `i`'s key: in setting A, the party of helper `i`. -/
def keyDealer (i : Fin p.N) : Role p := if h : p.settingA = true ∧ i.val < p.M then .inl ⟨i.val, h.2⟩ else .inr i
/-- The values that a party deals in run `r`'s key generation, by coordinates: its key as a holder, then, as a helper, its blind
(in setting A the party of helper `a` is holder `a` too). -/
def dealtValues (sl : Key.Slots L) (ω : Table p L) (r : Run p) : Role p → ℕ → Fq
  | .inr i => keyValues sl (ω.key r i)
  | .inl a => fun c =>
    let off := if p.settingA then L.ℓ * sl.d else 0
    if c < off then (if h : a.val < p.N then keyValues sl (ω.key r ⟨a.val, h⟩) c else 0)
    else if h : c - off < 16 then ω.blind r a ⟨c - off, h⟩ else 0
/-- The count of values that a party deals. -/
def dealtCount (sl : Key.Slots L) : Role p → ℕ
  | .inr _ => L.ℓ * sl.d
  | .inl _ => (if p.settingA then L.ℓ * sl.d else 0) + 16
/-- The helpers that take a party's points of its forms from streams: from helper `a + 1` on for helper `a`, and from helper
`i mod M` on for holder `i` of setting B. -/
def formSeedsOf : Role p → Finset (Fin p.M)
  | .inl a => Deal.formSeeds p.M p.h (a.val + 1)
  | .inr i => Deal.formSeeds p.M p.h i.val
/-- The dealer as a helper, if it is one. -/
def Role.helper : Role p → Option (Fin p.M) | .inl a => some a | .inr _ => none
/-- What process `x`'s party sends helper `b` when it deals the forms of its values, with its streams as `x` reads them. -/
def formsSent (sl : Key.Slots L) (ω : Table p L) (x : Proc p 1) (b : Fin p.M) : List Fq :=
  Deal.formSent p.levels (formSeedsOf x.party) x.party.helper (dealtCount sl x.party) (dealtValues sl ω x.run x.party)
    (fun b' => x.stream ω (.inr ()) 0 x.party (.inl b')) b
/-- A helper's points of key generation's dealings (its take 0) at the view `V`: each holder's key and each helper's blind, in the
share and in each level. -/
def Proc.forms (sl : Key.Slots L) (ω : Table p L) (x : Proc p 1) (V : List (Input 1)) : Key.Forms Fq p.N p.M L.ℓ sl.d :=
  match x.party with
  | .inl b =>
    if 0 < takesIn V then
      let form (a : Role p) (c : ℕ) (k : Deal.Form) : Fq :=
        Deal.formTaken p.levels (formSeedsOf a) a.helper (dealtValues sl ω x.run a)
          (fun b' => x.stream ω (.inr ()) 0 a (.inl b')) b ((x.got.getD 0 fun _ => []) a) c k
      let off := if p.settingA then L.ℓ * sl.d else 0
      ⟨fun i e c => form (keyDealer i) (e.val * sl.d + c.val) .share,
        fun κ' i e c => form (keyDealer i) (e.val * sl.d + c.val) (.level κ'),
        fun a e => form (.inl a) (off + e.val) .share, fun κ' a e => form (.inl a) (off + e.val) (.level κ')⟩
    else ⟨0, 0, 0, 0⟩
  | .inr _ => ⟨0, 0, 0, 0⟩
/-- The values that a helper keeps and hands to the holders in setting B, by coordinates: its points of `s₁`, then of each `σᵢ`. -/
def heldValues {N ℓ d : ℕ} (o : Key.Held Fq N ℓ d) : ℕ → Fq := fun v =>
  if h : v < 5 * 256 then o.s1 ⟨v, h⟩ else Key.flat o.sigma (v - 5 * 256)
/-- The count of those values. -/
def heldCount (N d : ℕ) : ℕ := 5 * 256 + N * 256 * d
/-- Setting B: the streams from process `x`'s party to the holders (for its masks), as `x` reads them. -/
def Proc.maskStreams (ω : Table p L) (x : Proc p 1) : Fin p.N → ℕ → Fq := fun j => x.stream ω (.inr ()) 0 x.party (.inr j)
/-- Setting B: what helper process `x` sends the holders at its last echo, with what it keeps `o`: its values less its masks at
0 (to every holder), then for each holder its points of the masks. -/
def Proc.toHolders (sl : Key.Slots L) (ω : Table p L) (x : Proc p 1) (o : Key.Held Fq p.N L.ℓ sl.d) : List (List Fq) :=
  match x.party with
  | .inl a =>
    let S := Deal.maskSeeds p.N p.T a.val
    ((List.range (heldCount p.N sl.d)).map (Deal.masked S (x.maskStreams ω) (heldValues o))) ::
      (List.finRange p.N).map (Deal.maskSent S (x.maskStreams ω) (heldCount p.N sl.d))
  | .inr _ => []

/-! ## Plans and keys -/

/-- The plan of a helper in a signing batch at the view `V`, with `A` from its run's key: the circuit of the task's groups on
its first take, the check on its second, and a pass with the groups' outputs. -/
def Proc.signPlan (expandA : Rho → Mat) (ω : Table p L) (x : Proc p p.κ) (V : List (Input p.κ)) :
    Plan p.κ Fq (Fin x.task.val → Circuit.Out p.κ Fq) :=
  match x.party, x.nonces with
  | .inl j, some ns =>
    let τ := (x.held ω (.inl (x.task, ns)) V 0).1
    batch p.toGeometry (pubAt j) (x.task.val * Circuit.size p.κ) (x.task.val * Circuit.shows p.κ) τ
      (x.held ω (.inl (x.task, ns)) V 1).1 (Circuit.groups (pubAt j) x.task.val (expandA x.pk.1) τ)
  | _, _ => .stop
/-- Where a helper's signing batch stands at the view `V`. -/
def Proc.signAt (expandA : Rho → Mat) (ω : Table p L) (x : Proc p p.κ) (V : List (Input p.κ)) :
    Plan p.κ Fq (Fin x.task.val → Circuit.Out p.κ Fq) := (x.signPlan expandA ω V).run V
/-- Batch 1 of key generation at helper `j` at the view `V` (takes 1 and 2). -/
def keyBatch1 (ω : Table p L) (x : Proc p 1) (j : Fin p.M) (V : List (Input 1)) : Plan 1 Fq (Option (Key.Out1 Fq)) :=
  let τ := (x.held ω (.inr ()) V 1).1
  batch (Key.geo p.M p.h) (pubAt j) Key.tapeLen Key.showLen τ (x.held ω (.inr ()) V 2).1 (Key.circuit (pubAt j) τ)
/-- What a helper keeps of a key generation: `Key.Held` at its point. -/
abbrev KeyOut (p : Setup) (L : Layer.LockField) (sl : Key.Slots L) := Key.Held Fq p.N L.ℓ sl.d
/-- The plan of a helper in key generation at the view `V`: it deals and takes the forms (take 0), runs batch 1 (takes 1 and 2)
and then the rest (the test of form, `ρ` and `t` sealed, batch 2 on takes 3 and 4, and the last echo), which ends with what it
keeps. -/
def Proc.keyPlan (expandA : Rho → Mat) (sl : Key.Slots L) (ω : Table p L) (x : Proc p 1) (V : List (Input 1)) :
    Plan 1 Fq (KeyOut p L sl) :=
  match x.party with
  | .inl j => .deal 0 0 <| Key.plan sl p.N p.M p.h p.levels expandA (pubAt j) (x.forms sl ω V)
      (x.held ω (.inr ()) V 1).1 (x.held ω (.inr ()) V 2).1 (x.held ω (.inr ()) V 3).1 (x.held ω (.inr ()) V 4).1
  | .inr _ => .stop
/-- Where a helper's key generation stands at the view `V`. -/
def Proc.keyAt (expandA : Rho → Mat) (sl : Key.Slots L) (ω : Table p L) (x : Proc p 1) (V : List (Input 1)) :
    Plan 1 Fq (KeyOut p L sl) := (x.keyPlan expandA sl ω V).run V
/-- The value of the first prefix of the view at which a plan has passed. -/
def firstPass {κ : ℕ} {α : Type} (f : List (Input κ) → Plan κ Fq α) (V : List (Input κ)) : Option α :=
  V.inits.findSome? fun W => match f W with | .pass o => some o | _ => none
/-- The value that a plan will pass with, at the first prefix of the view at which it stands at its last echo (or has passed):
what a helper keeps is fixed once it has made its last echo, before it has seen the others' echoes. -/
def lastOut {κ : ℕ} {α : Type} (f : List (Input κ) → Plan κ Fq α) (V : List (Input κ)) : Option α :=
  V.inits.findSome? fun W => match f W with | .echo (.pass o) => some o | .pass o => some o | _ => none

/-- The process of a party in a run's key generation. -/
def State.keyProc (s : State p L) (x : Role p) (r : Run p) : Option (Proc p 1) := s.keys.find? fun y => y.party = x ∧ y.run = r
/-- What helper `j` keeps of run `r`, once its key generation has passed. -/
def helperKey (expandA : Rho → Mat) (sl : Key.Slots L) (ω : Table p L) (s : State p L) (j : Fin p.M) (r : Run p) :
    Option (KeyOut p L sl) :=
  (s.keyProc (.inl j) r).bind fun x => firstPass (x.keyAt expandA sl ω) x.view
/-- What helper `j` will keep of run `r`, once it stands at its last echo of key generation. -/
def helperHeld (expandA : Rho → Mat) (sl : Key.Slots L) (ω : Table p L) (s : State p L) (j : Fin p.M) (r : Run p) :
    Option (KeyOut p L sl) :=
  (s.keyProc (.inl j) r).bind fun x => lastOut (x.keyAt expandA sl ω) x.view
/-- Batch 1's outputs at helper `j` in run `r`, once it stands at batch 1's last echo (after the take of the forms). -/
def batch1Out (ω : Table p L) (s : State p L) (j : Fin p.M) (r : Run p) : Option (Key.Out1 Fq) :=
  (s.keyProc (.inl j) r).bind fun x => (lastOut (fun W => (keyBatch1 ω x j W).run (W.drop 2)) x.view).join
/-- What a holder keeps of run `r`: its shares of `s₁` and of each `σᵢ`, and the opened `ρ` and `t`. In setting A these are the
points of helper `i`. In setting B they come from the last messages of all helpers, on the view on which the holder stored: each
honest helper's values are those that it kept at that view, and each corrupt helper's are as the adversary named them. -/
def holderKey (expandA : Rho → Mat) (sl : Key.Slots L) (ω : Table p L) (s : State p L) (i : Fin p.N) (r : Run p) :
    Option (Layer.KeyShare L p.N × Rho × Vec 6 Fq) :=
  let share (w : ℕ → Fq) : Vec 5 Fq × (Fin p.N → Fin 256 → L.F) :=
    (fun v => w v.val, fun i' k => sl.elt fun c => w (5 * 256 + (i'.val * 256 + k.val) * sl.d + c.val))
  if p.settingA then
    if h : i.val < p.M then (helperKey expandA sl ω s ⟨i.val, h⟩ r).map fun o => (share (heldValues o), o.rho, o.t) else none
  else (s.accepted.find? fun y => y.1 = i ∧ y.2.1 = r).bind fun y =>
    let kept (a : Fin p.M) : Option (Proc p 1 × KeyOut p L sl) := (s.keyProc (.inl a) r).bind fun x =>
      match x.keyAt expandA sl ω y.2.2.view with | .echo (.pass o) => some (x, o) | _ => none
    let S (a : Fin p.M) := Deal.maskSeeds p.N p.T a.val
    let n := heldCount p.N sl.d
    let yv (a : Fin p.M) : ℕ → Fq := if a ∈ p.Ch then y.2.2.y a else
      ((kept a).map fun z => Deal.masked (S a) (z.1.maskStreams ω) (heldValues z.2)).getD 0
    let mv (a : Fin p.M) : ℕ → Fq := if a ∈ p.Ch then Deal.maskTaken (S a) (fun _ => y.2.2.named a) i (y.2.2.got a) else
      ((kept a).map fun z => Deal.maskTaken (S a) (z.1.maskStreams ω) i (Deal.maskSent (S a) (z.1.maskStreams ω) n i)).getD 0
    ((p.J 1).toList.head?.bind kept).map fun z => (share (Deal.holderShare yv mv), z.2.rho, z.2.t)
/-- The key of run `r`: `ρ` and `t = A s₁ + s₂`, with `ρ`, `s₁` and `s₂` read at 0 through the points of the `h + 1` honest helpers
`J (h + 1)` at batch 1's last echo. -/
def keyOf (expandA : Rho → Mat) (ω : Table p L) (s : State p L) (r : Run p) : (Rho × Mat) × Vec 6 Fq :=
  let at0 (f : Key.Out1 Fq → Fq) : Fq :=
    ∑ j ∈ p.J (p.h + 1), helperWeight (p.J (p.h + 1)) j 0 * ((batch1Out ω s j r).elim 0 f)
  let rho := Key.rhoOf fun i => at0 (·.rho i)
  ((rho, expandA rho), (expandA rho).app (fun i => at0 (·.s1 i)) + fun i => at0 (·.s2 i))

/-! ## The oracles -/

/-- An input of the coin hash: a batch (a signing batch, or a run's key generation), the helper's inputs with the coins struck out
(`Input.hashed`), and the tag. -/
abbrev CoinIn (p : Setup) := ((Rid p × List (Input p.κ)) ⊕ (Run p × List (Input 1))) × Tag
/-- An input of `G`: the digest of round 3 of an attempt, a signer and a seed. -/
abbrev GIn (p : Setup) (L : Layer.LockField) := Bare.D3 (Name p) × Fin p.N × L.F
/-- The private oracles: the coin hash, `G`, the hand-off's stream from a sender to a signer for one group of a label, and the
pads of the three rounds of an attempt. -/
inductive Oracle (p : Setup) (L : Layer.LockField)
  | coin (x : CoinIn p) | g (x : GIn p L) | stream (lab : Label p) (g : ℕ) (a : Fin p.M) (j : Fin p.N)
  | pad1 (d : Bare.D1 (Name p)) | pad2 (d : Bare.D2 (Name p)) | pad3 (d : Bare.D3 (Name p))
abbrev Oracle.Reply : Oracle p L → Type
  | .coin _ => Ext Fq
  | .g _ => Fin 640 → Fq
  | .stream .. => Layer.Share L p.N
  | .pad1 _ => Fin p.N → Fin 308 → Fq
  | .pad2 _ => Fin p.N → Vec 5 Fq × Vec 6 Fq
  | .pad3 _ => Fin p.N → Layer.Third L p.N
/-- Each oracle is uniform, but the pads of one digest, which are uniform but for their sum over the honest signers, zero. -/
def Oracle.law : (x : Oracle p L) → PMF x.Reply
  | .coin _ => unif _
  | .g _ => unif _
  | .stream .. => unif _
  | .pad1 d => Layer.fill (d.1.1.req.signers \ p.Cs) 0
  | .pad2 d => Layer.fill (d.1.1.req.signers \ p.Cs) 0
  | .pad3 d => Layer.fill (d.1.1.req.signers \ p.Cs) 0

/-! ## The moves -/

/-- A process: a batch process by its number, or a key generation's. -/
abbrev PId := ℕ ⊕ ℕ
/-- What the adversary asks. -/
inductive Move (p : Setup) (L : Layer.LockField)
  /-- A call of the coin hash, or of `G`. -/
  | coin (x : CoinIn p) | oracle (x : GIn p L)
  /-- Helper `j` starts a signing batch of task `t` under the key of run `r`; its nonce is the number of the process. -/
  | start (j : Fin p.M) (r : Run p) (t : TaskNo p)
  /-- A party starts its key generation in run `r`. -/
  | keygen (x : Role p) (r : Run p)
  /-- Batch process `n` joins the list of nonces. -/
  | join (n : ℕ) (ns : Fin p.M → Nonce p)
  /-- The process deals: the adversary names the streams from its party to corrupt parties. -/
  | deal (n : PId) (named : Role p → ℕ → Fq)
  /-- The process takes a dealing: the adversary names the streams from corrupt parties to it, and delivers values from each
  party. -/
  | take (n : PId) (named : Role p → ℕ → Fq) (got : Role p → List Fq)
  /-- The process sends what its node asks: its shows less covers, or its points of a list or a sealed list. -/
  | send (n : PId)
  /-- The lanes of a round of shows reach the process. -/
  | shown (n : PId) (o : List (List Fq))
  /-- The process makes its echo, or tests the echoes of the others. -/
  | echo (n : PId) | pass (n : PId)
  /-- The lists of all helpers reach the process, or their sealed lists. -/
  | lists (n : PId) (Ls : Fin p.M → List Fq) | sealed (n : PId) (Ls : Fin p.M → List Fq)
  /-- The process reads a coin. -/
  | toss (n : PId)
  /-- A sender hands off: the request, and the streams with corrupt signers that it reads, by group and signer. -/
  | handoff (n : ℕ) (rq : Request p) (named : ℕ → Fin p.N → Layer.Share L p.N)
  /-- Holder `i` makes a fresh nonce. -/
  | nonce (i : Fin p.N)
  /-- Holder `i` takes a label, with the streams from corrupt senders that it reads, by group and sender. -/
  | accept (i : Fin p.N) (lab : Label p) (named : ℕ → Fin p.M → Layer.Share L p.N)
  /-- Setting B: holder `i` reads the last messages of run `r` (the view, and what the corrupt helpers sent and their streams). -/
  | receive (i : Fin p.N) (r : Run p) (rc : Received p)
  /-- The three rounds of signing, by attempt and signer. -/
  | round1 (a : Name p) (j : Fin p.N) (msg : Bytes)
  | round2 (a : Name p) (j : Fin p.N) (e : Fin 308 → Fq)
  | round3 (a : Name p) (j : Fin p.N) (psi : Vec 5 Fq) (psi' : Vec 6 Fq)
/-- The answers. A step of a process answers with what it sends, list by list (to each party, at a dealing), or nothing. -/
abbrev Move.Reply : Move p L → Type
  | .coin _ => Ext Fq
  | .oracle _ => Fin 640 → Fq
  | .start .. => Option ℕ
  | .keygen .. => Option ℕ
  | .nonce _ => Option ℕ
  | .handoff .. => List (Layer.Share L p.N)
  | .accept .. => Bool
  | .receive .. => Bool
  | .round1 .. => Option (Fin 308 → Fq)
  | .round2 .. => Option (Vec 5 Fq × Vec 6 Fq)
  | .round3 .. => Option (Layer.Third L p.N)
  | .join .. | .deal .. | .take .. | .send _ | .shown .. | .echo _ | .pass _ | .lists .. | .sealed .. | .toss _ =>
    List (List Fq)
/-- The adversary: it names a run and outputs a message and a signature. -/
abbrev Adversary (p : Setup) (L : Layer.LockField) := Prog (Move p L) Move.Reply (Run p × Bytes × Sig)

/-! ## The host -/
section Host
variable {Q : Type} {R : Q → Type}
/-- Programs of the host: calls of the outer world and of the private oracles. -/
abbrev Act (p : Setup) (L : Layer.LockField) (Q : Type) (R : Q → Type) := Prog (Q ⊕ Oracle p L) (Two R Oracle.Reply)
/-- A call of a private oracle. -/
def ask (x : Oracle p L) : Act p L Q R x.Reply := call (R := Two R Oracle.Reply) (.inr x)
/-- The log of MACs. -/
abbrev Log (p : Setup) := List (Fin p.M × Said p)

/-- The number of covers that a view has used since its last take. -/
def coversUsed {κ : ℕ} (V : List (Input κ)) : ℕ :=
  ((V.reverse.takeWhile fun i => !(i matches .taken)).map fun | .shown o => o.length | _ => 0).sum
/-- Lanes from a list of values. -/
def lanesOf {κ : ℕ} (l : List Fq) : Fin κ → Fq := fun s => l.getD s.val 0
/-- The polynomial of degree below `M` through the points `v` of all helpers. -/
def throughPts {M : ℕ} (v : Fin M → Fq) : Fq[X] :=
  ∑ a, C (v a * ∏ b ∈ univ.erase a, (helperPt a - helperPt b)⁻¹) * ∏ b ∈ univ.erase a, (X - C (helperPt b))
/-- The polynomials through the columns of all helpers' lists. -/
def polysOf (M n : ℕ) (Ls : Fin M → List Fq) : List Fq[X] := (List.range n).map fun i => throughPts fun a => (Ls a).getD i 0
/-- An opening that helper `j` accepts: `M` lists of the right length, its own as it sent it, and each column fitting its
degree. -/
def Opens (j : Fin p.M) (v : List (Fq × ℕ)) (Ls : Fin p.M → List Fq) : Prop :=
  (∀ a, (Ls a).length = v.length) ∧ Ls j = v.map (·.1) ∧
    ∀ i < v.length, FitsOn univ (v.getD i (0, 0)).2 fun a => (Ls a).getD i 0

/-- How a helper's process marks its echoes and sealed lists in the log, what its coins hash, and what it sends of a sealed list
(its own points, but in the simulator). -/
structure Marks (p : Setup) (κ : ℕ) where
  (echo : List (Input κ) → Said p) (sealOf : Option (List (Input κ) → List Fq → Said p)) (coin : List (Input κ) → Tag → CoinIn p)
  (ownSend : List (Input κ) → List Fq → List Fq := fun _ v => v)

/-- One step of helper `j`'s process `x`, whose plan stands at `c`, with the log `said`, the covers `cv` by take and place, and
`sent k named count` what it sends each helper when it makes its dealing `k`. At a dealing it sends and goes on; at a take it reads
what the adversary names and delivers. At a round of shows it sends each value less the next cover of its take and reads lanes of
the right count. At an echo it makes its entry, and goes on once every honest helper has made the same entry on the same view
(until then a test of the echoes changes nothing). At a list it sends its points and accepts `Opens`; at a sealed list it makes an
entry with them too and accepts only on each honest helper's entry, its own included, on its own view. At a coin it hashes its inputs with the coins
struck out. A list of the wrong count, a list that fails `Opens` and a sealed list without the honest entries stop the process; a
move that does not fit the node changes nothing. Lanes and lists may reach a process before it has sent. -/
def stepPlan {κ : ℕ} {α : Type} (mk : Marks p κ) (j : Fin p.M) (cv : ℕ → ℕ → Fq)
    (sent : ℕ → (Role p → ℕ → Fq) → Deal.Count → List (List Fq)) (c : Plan κ Fq α) (mv : Move p L) (x : Proc p κ)
    (said : Log p) : Act p L Q R (List (List Fq) × Proc p κ × Log p) :=
  let V := x.view
  let next (i : Input κ) : Proc p κ := { x with view := V ++ [i] }
  let halt : Proc p κ := { x with halted := true }
  if x.halted then pure ([], x, said) else
  match mv, c with
  | .deal _ named, .deal r k _ => pure (sent x.dealNamed.length named ⟨r, k⟩,
      { next .dealt with dealNamed := x.dealNamed ++ [named], counts := x.counts ++ [⟨r, k⟩] }, said)
  | .take _ named got, .take _ =>
    pure ([], { next .taken with takeNamed := x.takeNamed ++ [named], got := x.got ++ [got] }, said)
  | .send _, .show v _ => pure ([v.mapIdx fun i y => y.value - cv (takesIn V - 1) (coversUsed V + i)], x, said)
  | .shown _ o, .show v _ => pure ([], if o.length = v.length then next (.shown (o.map lanesOf)) else halt, said)
  | .echo _, .echo _ => pure ([], x, (j, mk.echo V) :: said)
  | .pass _, .echo _ => pure ([], if ∀ a, a ∉ p.Ch → (a, mk.echo V) ∈ said then next .echoed else x, said)
  | .send _, .list v _ => pure ([v.map (·.1)], x, said)
  | .lists _ Ls, .list v _ => pure ([], if Opens j v Ls then next (.listed (polysOf p.M v.length Ls)) else halt, said)
  | .toss _, .coin t _ => (fun r => ([], next (.coin r), said)) <$> ask (.coin (mk.coin (Input.hashed V) t))
  | .send _, .sealed v _ => pure <| match mk.sealOf with
    | some f => ([mk.ownSend V (v.map (·.1))], x, (j, f V (mk.ownSend V (v.map (·.1)))) :: said)
    | none => ([], halt, said)
  | .sealed _ Ls, .sealed v _ => pure ([], match mk.sealOf with
    | some f => if Opens j ((mk.ownSend V (v.map (·.1))).zip (v.map (·.2))) Ls ∧
        ∀ a, a ∉ p.Ch → (a, f V (Ls a)) ∈ said then next (.sealed (polysOf p.M v.length Ls)) else halt
    | none => halt, said)
  | _, _ => pure ([], x, said)

variable (H : Bytes → Out) (expandA : Rho → Mat) (sl : Key.Slots L)
/-- What a helper sends of a sealed list of key generation, from the state, the run, its view, the helper and its own points:
its own points in the game, and planted ones in the simulator. -/
abbrev Plant (p : Setup) (L : Layer.LockField) := State p L → Run p → List (Input 1) → Fin p.M → List Fq → List Fq
variable (plant : Plant p L)
/-- A move on a process. A batch process steps its signing plan; at a dealing it sends each helper `Deal.sent`. A helper's key
generation steps its plan: its dealing 0 sends the forms of its values (`formsSent`), its later dealings `Deal.sent`; it adds its
run to `born` when it first sends a sealed list (`ρ`'s); and in setting B its last echo makes its entry to each holder and sends the
holders its values less masks and its masks' points (`Proc.toHolders`). A holder's key generation (setting B) deals its forms
once. -/
def procStep (ω : Table p L) (mv : Move p L) (n : PId) (s : State p L) : Act p L Q R (List (List Fq) × State p L) :=
  match n with
  | .inl n => match s.batches[n]? with
    | some x => match x.party, x.nonces with
      | .inl j, some ns =>
        let rid : Rid p := ⟨x.run, x.task, ns⟩
        let d : Dealing p := .inl (x.task, ns)
        let sent (k : ℕ) (nm : Role p → ℕ → Fq) (cnt : Deal.Count) : List (List Fq) :=
          (List.finRange p.M).map (Deal.sent p.toGeometry cnt (Proc.streams ω { x with dealNamed := x.dealNamed ++ [nm] } d k) j)
        (fun y => (y.1, { s with batches := s.batches.set n y.2.1, said := y.2.2 })) <$>
          stepPlan { echo := .echo rid, sealOf := none, coin := fun V t => (.inl (rid, V), t) } j
            (fun k => (x.held ω d x.view k).2) sent (x.signAt expandA ω x.view) mv x s.said
      | _, _ => pure ([], s)
    | none => pure ([], s)
  | .inr n => match s.keys[n]? with
    | some x => match x.party with
      | .inl j =>
        let c := x.keyAt expandA sl ω x.view
        let s := match mv, c with
          | .send _, .sealed .. => if x.halted ∨ x.run ∈ s.born then s else { s with born := s.born ++ [x.run] }
          | .echo _, .echo (.pass _) => if x.halted ∨ p.settingA then s else
              { s with said := (List.finRange p.N).map (fun i => (j, .toHolder x.run x.view i)) ++ s.said }
          | _, _ => s
        let last : Option (List (List Fq)) := match mv, c with
          | .echo _, .echo (.pass o) => if x.halted ∨ p.settingA then none else some (x.toHolders sl ω o)
          | _, _ => none
        let sent (k : ℕ) (nm : Role p → ℕ → Fq) (cnt : Deal.Count) : List (List Fq) :=
          let x' := { x with dealNamed := x.dealNamed ++ [nm] }
          if k = 0 then (List.finRange p.M).map (formsSent sl ω x')
          else (List.finRange p.M).map (Deal.sent (Key.geo p.M p.h) cnt (Proc.streams ω x' (.inr ()) k) j)
        (fun y => (last.getD y.1, { s with keys := s.keys.set n y.2.1, said := y.2.2 })) <$>
          stepPlan { echo := .keyEcho x.run, sealOf := some (.sealed x.run), coin := (fun V t => (.inr (x.run, V), t)),
                     ownSend := (fun V v => plant s x.run V j v) } j (fun k => (x.held ω (.inr ()) x.view k).2) sent c mv x s.said
      | .inr _ => match mv with
        | .deal _ named => pure <| if x.dealNamed = [] ∧ x.halted = false then
            let x' := { x with dealNamed := [named] }
            ((List.finRange p.M).map (formsSent sl ω x'), { s with keys := s.keys.set n x' })
          else ([], s)
        | _ => pure ([], s)
    | none => pure ([], s)

/-- Signer `j`'s take of the attempt's label, with the streams that the adversary named. -/
def State.took (s : State p L) (a : Name p) (j : Fin p.N) : Option (ℕ → Fin p.M → Layer.Share L p.N) :=
  (s.takes.find? fun y => y.1 = j ∧ y.2.1 = a.1).map (·.2.2)
/-- Signer `j`'s share of attempt `a = (lab, g, s)`: its streams from the senders, weighted as their points are at lane `s`
(`Deal.handoffHeld`). -/
def shareOf (a : Name p) (j : Fin p.N) (named : ℕ → Fin p.M → Layer.Share L p.N) : Act p L Q R (Layer.Share L p.N) := do
  let rs ← each p.M fun b => if b ∈ a.1.req.senders then
    (if b ∈ p.Ch then pure (named a.2.1 b) else ask (.stream a.1 a.2.1 b j)) else pure 0
  pure (Deal.handoffHeld a.1.req.senders rs a.2.2)
/-- The public part of a group's lanes: void, and `D` modulo 1024. -/
def pubOf (o : Circuit.Out p.κ Fq) : Pub p := fun l => (o.void l, Bare.lowD fun k => o.d k l)

/-- The answer to every move, with the hook `plant`. The coin hash and `G` answer from the private oracles. `start` makes a batch
process for an honest helper that has kept the run's key, with that key; `keygen` makes one process of key generation for an
honest party and run (a helper's in setting A). `join` sets a process's nonces once, if its own is its number. Process moves step
its plan (`procStep`). `handoff` needs a passed batch, a request that meets the rules with the helper among its senders, and
unspent groups of the batch; it spends them, says the label and sends the coordinator, for each group, its points less its streams with the signers. `nonce` makes a
live nonce; `accept` strikes the named nonce when the take meets the rules, and takes the label if every honest sender said it,
its run counts and the holder has a key. `receive` (setting B) stores once, on every honest helper's last message. Each round
answers once for an honest signer that took the label, on an attempt with a live lane. A refused hand-off, take or receive
changes nothing else. -/
def answerWith (ω : Table p L) : (mv : Move p L) → State p L → Act p L Q R (mv.Reply × State p L)
  | .coin x, s => (·, s) <$> ask (.coin x)
  | .oracle x, s => (·, s) <$> ask (.g x)
  | .start j r t, s => pure <| match helperKey expandA sl ω s j r with
    | some o => if j ∉ p.Ch ∧ s.batches.length < p.procs then
        (some s.batches.length, { s with batches := s.batches ++ [Proc.start (.inl j) r t (o.rho, o.t)] }) else (none, s)
    | none => (none, s)
  | .keygen x r, s => pure <| if ¬ x.Bad ∧ (p.settingA = true → x.isLeft) ∧ (s.keyProc x r).isNone ∧ s.keys.length < p.procs
      then (some s.keys.length, { s with keys := s.keys ++ [Proc.start x r 0 (fun _ => 0, 0)] }) else (none, s)
  | .join n ns, s => pure ([], match s.batches[n]? with
      | some x => if x.nonces = none ∧ ∃ j, x.party = .inl j ∧ (ns j).val = n then
          { s with batches := s.batches.set n { x with nonces := some ns } } else s
      | none => s)
  | .deal n nm, s => procStep expandA sl plant ω (.deal n nm) n s
  | .take n nm got, s => procStep expandA sl plant ω (.take n nm got) n s
  | .send n, s => procStep expandA sl plant ω (.send n) n s
  | .shown n o, s => procStep expandA sl plant ω (.shown n o) n s
  | .echo n, s => procStep expandA sl plant ω (.echo n) n s
  | .pass n, s => procStep expandA sl plant ω (.pass n) n s
  | .lists n Ls, s => procStep expandA sl plant ω (.lists n Ls) n s
  | .sealed n Ls, s => procStep expandA sl plant ω (.sealed n Ls) n s
  | .toss n, s => procStep expandA sl plant ω (.toss n) n s
  | .handoff n rq named, s => match s.batches[n]? with
    | some x => match x.party, x.nonces with
      | .inl a, some ns => match x.signAt expandA ω x.view, helperKey expandA sl ω s a x.run with
        | .pass outs, some key =>
          if rq.Rules ∧ a ∈ rq.senders ∧ ∀ g ∈ rq.groups, g < x.task.val ∧ (n, g) ∉ s.spent then do
            let out (g : ℕ) : Option (Circuit.Out p.κ Fq) := if h : g < x.task.val then some (outs ⟨g, h⟩) else none
            let lab : Label p := ⟨⟨x.run, x.task, ns⟩, rq, rq.groups.map fun g => ((out g).map pubOf).getD fun _ => (true, 0)⟩
            let msgs ← rq.groups.mapM fun g => do
              let v : Layer.Share L p.N := match out g with
                | some o => (o.xi, o.x, Layer.packE o.e, Layer.packMask (fun i => (o.m i).value), fun i =>
                    if i ∈ rq.signers then Layer.dot L (fun e => sl.elt (key.levels rq.level i e)) (L.pack (Layer.packE o.e, o.xi, o.x))
                    else 0)
                | none => 0
              let rs ← each p.N fun j => if j ∈ rq.signers then
                (if j ∈ p.Cs then pure (named g j) else ask (.stream lab g a j)) else pure 0
              pure (Deal.handoffSent rq.signers v rs)
            pure (msgs, { s with spent := s.spent ++ rq.groups.map (n, ·), said := (a, .label lab) :: s.said })
          else pure ([], s)
        | _, _ => pure ([], s)
      | _, _ => pure ([], s)
    | none => pure ([], s)
  | .nonce i, s => pure <| if i ∉ p.Cs ∧ s.nonces.length < p.procs then
      (some s.nonces.length, { s with nonces := s.nonces ++ [(i, true)] }) else (none, s)
  | .accept i lab named, s => match s.nonces[(lab.req.nonces i).val]? with
    | some (i', true) => pure <| if i ∉ p.Cs ∧ i' = i ∧ lab.req.Rules ∧ i ∈ lab.req.signers then
        let s := { s with nonces := s.nonces.set (lab.req.nonces i).val (i, false) }
        if (∀ a ∈ lab.req.senders, a ∉ p.Ch → (a, .label lab) ∈ s.said) ∧ lab.rid.run ∈ s.born ∧
            (holderKey expandA sl ω s i lab.rid.run).isSome then
          (true, { s with takes := s.takes ++ [(i, lab, named)] }) else (false, s)
      else (false, s)
    | _ => pure (false, s)
  | .receive i r rc, s => pure <| if i ∉ p.Cs ∧ p.settingA = false ∧
        ((s.keyProc (.inr i) r).map (·.dealNamed ≠ [])) = some true ∧
        (s.accepted.find? fun y => y.1 = i ∧ y.2.1 = r).isNone ∧ ∀ a, a ∉ p.Ch → (a, .toHolder r rc.view i) ∈ s.said then
      (true, { s with accepted := s.accepted ++ [(i, r, rc)] }) else (false, s)
  | .round1 a j msg, s => match s.took a j, a.pub with
    | some named, some (false, _) => if j ∉ p.Cs ∧ s.msg1 a j = none then do
        let sh ← shareOf a j named
        let pads ← ask (.pad1 (a, msg))
        pure (some (sh.2.2.1 + pads j), { s with msg1 := update s.msg1 a (update (s.msg1 a) j (some msg)) })
      else pure (none, s)
    | _, _ => pure (none, s)
  | .round2 a j e, s => match s.took a j, a.pub, s.msg1 a j, holderKey expandA sl ω s j a.1.rid.run with
    | some named, some (false, d), some msg, some (key, rho, t) => if s.e2 a j = none then do
        let mu ← digest (fun x => (pure (H x) : Act p L Q R Out)) (PK.of (rho, expandA rho) t) msg
        let c := Wrapped.chal H mu (Layer.highOfPacked d e)
        let w := Layer.weight a.1.req.signers j • key.1
        let sh ← shareOf a j named
        let pads ← ask (.pad2 (a, msg, e))
        pure (some ((sh.1 + 8 • scale c w, sh.2.1 + 16 • (expandA rho).app (scale c w)) + pads j),
          { s with e2 := update s.e2 a (update (s.e2 a) j (some e)) })
      else pure (none, s)
    | _, _, _, _ => pure (none, s)
  | .round3 a j psi psi', s => match s.took a j, a.pub, s.msg1 a j, s.e2 a j, holderKey expandA sl ω s j a.1.rid.run with
    | some named, some (false, d), some msg, some e, some (key, rho, t) => if s.v3 a j = none then do
        let mu ← digest (fun x => (pure (H x) : Act p L Q R Out)) (PK.of (rho, expandA rho) t) msg
        let w1 := Layer.highOfPacked d e
        let c := Wrapped.chal H mu w1
        let s := { s with v3 := update s.v3 a (update (s.v3 a) j (some (psi, psi'))) }
        if Passes d t c (w1, psi, psi') then do
          let g ← sample (unif L.F)
          let mask ← ask (.g ((a, msg, e, psi, psi'), j, g))
          let pads ← ask (.pad3 (a, msg, e, psi, psi'))
          let sh ← shareOf a j named
          let lock := Layer.lockOf L a.1.req.signers j sh key (ω.key a.1.rid.run j) g c t (L.pack (e, psi, psi'))
          pure (some ((sh.2.2.2.1 + mask, lock) + pads j), s)
        else pure (none, s)
      else pure (none, s)
    | _, _, _, _, _ => pure (none, s)

/-- The answer to every move. -/
abbrev answer (ω : Table p L) := answerWith (Q := Q) (R := R) H expandA sl (fun _ _ _ _ v => v) ω
/-- Runs the adversary on a fresh table, with the coin hash, `G`, the hand-off's streams and the pads as private oracles. -/
def play (𝒜 : Adversary p L) : Prog Q R ((Run p × Bytes × Sig) × State p L × Table p L) := do
  let ω ← sample (unif (Table p L))
  let (y, s) ← aside Oracle.law (𝒜.serve (answer H expandA sl ω) State.empty)
  pure (y, s, ω)
end Host

/-! ## The game -/

/-- The message is signed under run `r`: every honest signer of some attempt under that run, and there is one, has sent
round 1 for it. -/
def State.Signed (s : State p L) (r : Run p) (m : Bytes) : Prop :=
  ∃ a : Name p, a.1.rid.run = r ∧ (a.1.req.signers \ p.Cs).Nonempty ∧ ∀ j ∈ a.1.req.signers \ p.Cs, s.msg1 a j = some m
/-- The lanes taken under run `r`: the live attempts of the labels that an honest signer took, in the order of their first takes. -/
def State.lanes (s : State p L) (r : Run p) : List (Name p) :=
  ((s.takes.map (·.2.1)).reverse.dedup.reverse.filter (·.rid.run = r)).flatMap fun lab => lab.req.groups.flatMap fun g =>
    ((List.finRange p.κ).filter fun l => (Name.pub (lab, g, l)).map (·.1) = some false).map fun l => (lab, g, l)

section Game
variable (H : Bytes → Out) (expandA : Rho → Mat) (sl : Key.Slots L)
/-- The game. The adversary wins with a signature that the stock verifier accepts under the key of a run that counts, on a
message that is not signed under that run, in a play with at most `count` runs that count and at most `n` lanes taken under each. -/
def game (count n : ℕ) (𝒜 : Adversary p L) : (Layer.W H expandA).Prog Prop := do
  let ((r, m, σ), s, ω) ← play H expandA sl 𝒜
  let pk := keyOf expandA ω s r
  pure ((← accepts (Layer.W H expandA).hash 55 (PK.of pk.1 pk.2) m σ) ∧ r ∈ s.born ∧ ¬ s.Signed r m ∧
    s.born.length ≤ count ∧ ∀ r' ∈ s.born, (s.lanes r').length ≤ n)
/-- The adversary calls the coin hash at most `Qc` times and `G` at most `QG` times, and starts at most `Qb` signing batches and
`Rk` key generations of the least honest helper. -/
def Bounded (𝒜 : Adversary p L) (Qc QG Qb Rk : ℕ) : Prop :=
  𝒜.Calls (fun mv => mv matches .coin _) Qc ∧ 𝒜.Calls (fun mv => mv matches .oracle _) QG ∧
    𝒜.Calls (fun | .start j .. => decide (j ∈ p.first) | _ => false) Qb ∧
    𝒜.Calls (fun | .keygen (.inl j) _ => decide (j ∈ p.first) | _ => false) Rk
end Game
end GyreHelped.Engine
