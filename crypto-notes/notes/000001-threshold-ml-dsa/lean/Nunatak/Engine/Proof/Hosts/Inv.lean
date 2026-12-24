import Nunatak.Engine.Proof.Hosts.Defs
/-! # What holds on live states of the engine

Each host of the proof keeps these properties of the engine's state on live runs: once a property would fail, the step that
breaks it notes a slip, and the state is dead. The properties read the engine's own state, and some of them the seeds, which are a parameter, since each host keeps them in its own way.

* `RState.Names`: each name has one request; each old name of a well-formed request was read, and was given to a request
  before the request's own name was first given, if it was given at all; each run with a name has its request under it.
* `RState.Runs`: the honest runs have distinct fresh bytes, each is the run of the honest party in its role, and a name has
  at most one run for each role.
* `RState.Parts`: under an honest dealer, the part that a run holds is the plain part of the dealer's answer to its request.
* `RState.Bodies`: when both signers are honest, the bodies that a run took are the first bodies that the other run sent.
* `RState.Kept` and `RState.KeptTrue`: each kept nonce comes from a done run of its party, under the roles of its batch and
  below its count of fresh nonces; and its rounding is the true rounding of the seeds' pieces.
* `RState.History`: each half that a run sent is its half on its present state; it sent at most the count of openings and at
  most one more than it received; coins, levels and ends come in their order; and it sent one level for each coin
  that it took.

`RState.OldJoined` says of one request that its old nonces have joined signing. `Settles` is a premise on a way of joining signing: at a live state where a batch is ready,
it gives one index in signing for each fresh nonce. -/
noncomputable section
namespace Nunatak.Engine
open Classical Finset Function Common Nunatak.Protocol

section Inv
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F : Field₂} {M : EtaMac}

/-- A state of the engine is *live* if it has noted no slip. -/
def RState.Live (z : RState F M) : Prop := z.slips = []

/-- The seed of the key that a party lacks, at each name: the seeds that a host holds or would draw. -/
abbrev SeedView (F : Field₂) (M : EtaMac) := Party → Sid → Seed F M
/-- The seeds of each piece under the given roles, from a view of the seeds. -/
def SeedView.of (v : SeedView F M) (roles : Roles) : Piece → Sid → Seed F M := fun K => v (roles (lacking K))
/-- The seeds of each piece for the request `rq` with name `sd`, as the engine reads them: at the name and at each old name the
seed of the view there, and at any other name the seed at the name. -/
def SeedView.at (v : SeedView F M) (rq : Request) (sd : Sid) : Piece → Sid → Seed F M := fun K s' =>
  v (rq.plan.roles (lacking K)) (if s' ∈ rq.plan.old.map (·.1) ∧ s' ≠ sd then s' else sd)

/-- The names in the order of their first entries. -/
def RState.firstAt (z : RState F M) (sd : Sid) : ℕ := (z.names.map (·.2)).idxOf sd

/-- **The names.** Each name has one request. Each old name of a well-formed request was read, and if the oracle gave it to a
request at all, it gave it before it first gave the request's own name. Each run with a name has its request under that name. -/
structure RState.Names (z : RState F M) : Prop where
  one : ∀ x ∈ z.names, ∀ y ∈ z.names, x.2 = y.2 → x.1 = y.1
  old : ∀ x ∈ z.names, x.1.plan.Ok → ∀ o ∈ x.1.plan.old, o.1 ∈ z.read ∧
    (o.1 ∈ z.names.map (·.2) → z.firstAt o.1 < z.firstAt x.2)
  runs : ∀ r ∈ z.runs, ∀ sd, r.sid = some sd → ∃ rq, r.request = some rq ∧ (rq, sd) ∈ z.names

/-- **The runs.** The honest runs have distinct fresh bytes; each is the run of the honest party in its role, with a plan
that it took; and a name has at most one run for each role. -/
structure RState.Runs (c : Corruption) (z : RState F M) : Prop where
  own : (z.runs.map (·.own)).Nodup
  honest : ∀ r ∈ z.runs, r.party = r.plan.roles (roleOf r.me) ∧ ¬ c.At r.plan.roles (roleOf r.me) ∧ r.plan.Ok
  one : ∀ i j (hi : i < z.runs.length) (hj : j < z.runs.length) (sd : Sid), z.runs[i].sid = some sd →
    z.runs[j].sid = some sd → z.runs[i].me = z.runs[j].me → i = j

/-- The plain part, for signer `me` of the request `rq` with name `sd`, of an answer of the dealer: its padded part for that
signer, restricted to the plan as the signer reads it, less the pad of the seed that the signer shares with the dealer. -/
def plainPart (v : SeedView F M) (rq : Request) (sd : Sid) (me : Signer)
    (d : (PartOne F M × B32) × (PartTwo F M × B32)) : Part F M :=
  if me = 0 then .inl ((d.1.1 - (v.of rq.plan.roles 0 sd).padOne).restrict rq)
  else .inr ((d.2.1 - (v.of rq.plan.roles 1 sd).padTwo (toCount rq.plan.fresh) (toCount rq.plan.attempts.length)).restrict rq)

/-- **The parts.** Under an honest dealer, the part that a run holds is the plain part of an answer that the dealer gave to
its request under its name. -/
def RState.Parts (c : Corruption) (v : SeedView F M) (z : RState F M) : Prop :=
  ∀ r ∈ z.runs, ∀ rq sd P, r.request = some rq → r.sid = some sd → r.st.part = some P → ¬ c.At rq.plan.roles 0 →
    ∃ d ∈ z.dealt, d.1 = rq ∧ d.2.1 = sd ∧ P = plainPart v rq sd r.me d.2.2

/-- **The bodies.** When both signers of a request are honest, the bodies that a run took are the first bodies that the other
signer's run of that name sent. -/
def RState.Bodies (c : Corruption) (z : RState F M) : Prop :=
  ∀ r ∈ z.runs, ∀ r' ∈ z.runs, ∀ rq sd, r.request = some rq → r.sid = some sd → r'.sid = some sd → r'.me ≠ r.me →
    ¬ c.At rq.plan.roles 1 → ¬ c.At rq.plan.roles 2 → r.st.theirs <+: r'.st.mine

/-- **The kept nonces.** Each nonce that a party kept comes from a done run of that party under the batch's name, lies below
the count of fresh nonces of the batch's request, and carries its roles. -/
def RState.Kept (z : RState F M) : Prop :=
  ∀ e ∈ z.kept, ∃ rq, (rq, e.2.1) ∈ z.names ∧ e.2.2.2.1 = rq.plan.roles ∧ e.2.2.1 < rq.plan.fresh ∧
    ∃ r ∈ z.runs, r.party = e.1 ∧ r.sid = some e.2.1 ∧ r.done

/-- **The kept roundings are true.** The rounding of each kept nonce is the rounding of the three seeds' pieces of it. -/
def RState.KeptTrue (v : SeedView F M) (z : RState F M) : Prop :=
  ∀ e ∈ z.kept, e.2.2.2.2 = Nunatak.gOf fun K => (v.of e.2.2.2.1 K e.2.1).nonce (toCap e.2.2.1)

/-- The old nonces of a request have joined signing: each is in signing's index, under a name whose request has the same
roles and has the nonce among its fresh nonces. -/
def RState.OldJoined (z : RState F M) (rq : Request) : Prop :=
  ∀ o ∈ rq.plan.old, (∃ i, ((o.1, o.2.val), i) ∈ z.index) ∧
    ∃ rq', (rq', o.1) ∈ z.names ∧ rq'.plan.roles = rq.plan.roles ∧ o.2.val < rq'.plan.fresh

/-- **A run's history.** For a run with a name and a part, on the seeds of the view: each half that it sent is its half at
that opening on its present state; it sent at most the count of openings, and at most one more than it received; once it
took a coin, or sent one, both lists of halves are full; once it sent its end, it took five levels of the other's proof
and sent five of its own; and it sent as many levels of its own proof as it took coins of it. -/
def RState.History (A : Mat) (v : SeedView F M) (z : RState F M) : Prop :=
  ∀ r ∈ z.runs, ∀ rq sd P, r.request = some rq → r.sid = some sd → r.st.part = some P →
    let I := Run.inputs F M A r rq sd (v.at rq sd)
    (∀ o (ho : o < (Inputs.halvesOf r.st true).length), (Inputs.halvesOf r.st true)[o] = I.myHalf P r.st o) ∧
    (Inputs.halvesOf r.st true).length ≤ I.total ∧ (Inputs.halvesOf r.st true).length ≤ (Inputs.halvesOf r.st false).length + 1 ∧
    ((Inputs.coinsIn r.st ≠ [] ∨ 0 < Inputs.coinsOut r.st) →
      (Inputs.halvesOf r.st true).length = I.total ∧ (Inputs.halvesOf r.st false).length = I.total) ∧
    ((r.st.mine.filterMap (·.fin)) ≠ [] → (Inputs.levelsIn r.st).length = 5 ∧ Inputs.levelsOut r.st = 5) ∧
    Inputs.levelsOut r.st = (Inputs.coinsIn r.st).length

/-- A way of joining signing gives, at a live state whose names and runs hold and where a named batch is ready, one index in
signing for each fresh nonce of the batch, on every path. -/
def Settles {W : World} {Q : Type} {R : Q → Type} {σ : Type} (c : Corruption)
    (settle : (Piece → Sid → Seed F M) → Request → Sid → RState F M → σ → Prog Q R (σ × List ℕ)) : Prop :=
  ∀ seed rq sd (z : RState F M) s, z.Names → z.Runs c → (rq, sd) ∈ z.names → z.Live → z.ready c rq sd →
    Leaves (fun r => r.2.length = rq.plan.fresh) (settle seed rq sd z s)
end Inv

/-! ## The seeds of the hosts -/
section Seeds
variable {F : Field₂} {M : EtaMac}
/-- The seeds of the real engine with random seeds: for a hidden pair, the seed drawn so far (any seed, where none is), and
for another, the PRF under the named key. -/
def RandState.view (c : Corruption) (Fpr : PairKey → Sid → Seed F M) (keys : Party → PairKey) (st : RandState F M) :
    SeedView F M := fun p sd => if hiddenKey c p then (st.seeds (p, sd)).getD (Classical.arbitrary _) else Fpr (keys p) sd
/-- The seeds of the engine over the planted hook, in the same way. -/
def SimState.view (c : Corruption) (Fpr : PairKey → Sid → Seed F M) (keys : Party → PairKey) (st : SimState F M) :
    SeedView F M := fun p sd => if hiddenKey c p then (st.seeds (p, sd)).getD (Classical.arbitrary _) else Fpr (keys p) sd
end Seeds
end Nunatak.Engine
