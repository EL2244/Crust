import Nunatak.Engine.Proof.Hosts.Inv
/-! # The hidden seeds drawn at the start

The pairs of a party and a name form a finite type, and so do the seeds. So the table of hidden seeds that the real engine
with random seeds draws as it reads them has the law of one table drawn uniformly before the run. This file states that form
of the engine (`Hook.eager`, `hostEager`), in which a read of a seed draws nothing and only notes the keys of a hidden seed at
its first read under its own name. Later hosts are families over the table, and two families agree on live runs when their means over a uniform
table agree (`SameMix`). The claim `EagerAgree` says that the engine with seeds drawn as they are read agrees with the mean
of the engine over a uniform table. -/
noncomputable section
namespace Nunatak.Engine
open Classical Finset Function Common Nunatak.Protocol
open scoped ENNReal

section Eager
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F : Field₂} {M : EtaMac}

/-- A table of seeds, one for each party and name: the seed of the key that the party lacks. Only the entries of hidden
keys are read. -/
abbrev SeedTable (F : Field₂) (M : EtaMac) := Party × Sid → Seed F M
instance : Fintype (SeedTable F M) := inferInstance
instance : Nonempty (SeedTable F M) := inferInstance

/-- The state of the hook over a table of seeds: signing's state, the hidden seeds read so far at their own names, and the keys
that the honest parties use of these. -/
structure EagerState (F : Field₂) (M : EtaMac) where
  (proto : Protocol.State M) (readSeeds : List (Party × Sid)) (hiddenKeys : List B32)
/-- The empty state. -/
def EagerState.init : EagerState F M := ⟨⟨[], [], [], []⟩, [], []⟩
/-- Notes a read of the hidden seed `v` of party `p` at the name `sd` of its own request: at the first such read, the keys that
the honest parties use of it join the hidden keys. -/
def EagerState.note (st : EagerState F M) (p : Party) (rq : Request) (sd : Sid) (v : Seed F M) : EagerState F M :=
  if (p, sd) ∈ st.readSeeds then st else
    { st with readSeeds := st.readSeeds ++ [(p, sd)], hiddenKeys := st.hiddenKeys ++ keysOf (pieceLackedBy rq.plan.roles p) v }

variable (c : Corruption) (Fpr : PairKey → Sid → Seed F M) (key : Party → PairKey) (Θ : SeedTable F M)
/-- The seeds over a table: the table's entry for a hidden key, and the PRF under the named key for another. -/
def tableView : SeedView F M := fun p sd => if hiddenKey c p then Θ (p, sd) else Fpr (key p) sd
/-- The notes of a read of party `p`'s seed at the name `sd`, which is that of the request `o` or an old name (`none`). -/
def EagerState.noteAt (p : Party) (o : Option Request) (sd : Sid) (st : EagerState F M) : EagerState F M :=
  if hiddenKey c p then (match o with | some rq => st.note p rq sd (Θ (p, sd)) | none => st) else st
/-- The names whose seeds a request reads: its own and those of its old nonces. -/
def namesOf (rq : Request) (sd : Sid) : List Sid := sd :: rq.plan.old.map (·.1)
/-- What a read of the seeds of a request gives of the seeds `v` of one key: `v` at the request's name and at the names of its
old nonces, and the request's own seed at any other name. -/
def cutAt (rq : Request) (sd : Sid) (v : Sid → Seed F M) : Sid → Seed F M :=
  fun s' => if s' ∈ namesOf rq sd then v s' else v sd
/-- The seeds of each piece that a read for a request gives over a table. -/
def fetched (rq : Request) (sd : Sid) : Piece → Sid → Seed F M :=
  fun K => cutAt rq sd ((tableView c Fpr key Θ).of rq.plan.roles K)
/-- The notes of a read of the seeds of each piece for a request. -/
def EagerState.fetch (rq : Request) (sd : Sid) (st : EagerState F M) : EagerState F M :=
  ((st.noteAt c Θ (rq.plan.roles (lacking 0)) (some rq) sd).noteAt c Θ (rq.plan.roles (lacking 1)) (some rq) sd).noteAt c Θ
    (rq.plan.roles (lacking 2)) (some rq) sd

variable [EarlyRule] (W : World) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair)
/-- **The hook over a table of seeds**: as the hook with random seeds and a framed kernel of `κ`, with each hidden seed read
from the table `Θ`. -/
def Hook.eager (κ : FieldKernel F M) : Hook F M W (W.Q ⊕ Call F M) (Two W.R (Call.Reply F M)) (EagerState F M) where
  ora y st := (·, st) <$> call y
  hiddenKeys st := st.hiddenKeys
  src p o sd st := pure (tableView c Fpr key Θ p sd, st.noteAt c Θ p o sd)
  sign x st := (fun r => (r.1, { st with proto := r.2 })) <$>
    (Protocol.parties W c a s piece (.inr x) st.proto).via fun y => call (Sum.inl y)
  settle seedP rq sd z st := do
    let ω ← sample (κ seedP rq sd z st.proto)
    pure (let r := ideal c a.2 piece (seedsWith c rq.plan.roles sd seedP ω) rq sd z st.proto; ({ st with proto := r.1 }, r.2))
end Eager

section Hosts
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable [EarlyRule] (H : Bytes → Out) (E : Rho → Mat) {F : Field₂} {M : EtaMac}
  (Fpr : PairKey → Sid → Seed F M) (c : Corruption) (a : Rho × Mat) (s : Pair) (named : Party → ModPair)
  (keys : Party → PairKey)
/-- The hook over a table of seeds in the world with a fixed hash and a fixed ExpandA, with the true pieces for signing. -/
abbrev hookEager (κ : FieldKernel F M) (Θ : SeedTable F M) :
    Hook F M (EW H E) ((EW H E).Q ⊕ Call F M) (Two (EW H E).R (Call.Reply F M)) (EagerState F M) :=
  Hook.eager c Fpr keys Θ (EW H E) a s (truePiece c s named) κ
/-- **The real engine over a table of seeds**: as `hostKernel` with the framed kernel of `κ`, with the hidden seeds read from
the table `Θ`. -/
def hostEager (pc : Party → ModPair) (κ : FieldKernel F M) (Θ : SeedTable F M) : (x : FCall (EW H E) F M) →
    (RState F M × EagerState F M) × Table F M → PMF (FReply (EW H E) F M x × (RState F M × EagerState F M) × Table F M) :=
  under (oracles H E) (engineWith c (Ops.ofHook (hookEager H E Fpr c a s named keys κ Θ) a.2 c pc))
/-- The first state of the engine over a table of seeds. -/
def startEager : (RState F M × EagerState F M) × Table F M := ((RState.init F M, EagerState.init), fun _ => none)
/-- What the tests read of a state of the engine over a table of seeds: the log of signing and the count of slips. -/
def seenEager (u : (RState F M × EagerState F M) × Table F M) : Log × ℕ := (u.1.2.proto.log, u.1.1.slips.length)
end Hosts

/-- **Two families of hosts agree on live runs in the mean over a uniform table**: for every program and every test of its
result, the log and the count of slips that is zero once the count is positive, the mean of the test over a uniform index and
a run of that index's host is the same for both families. A host that reads no table is a constant family. -/
def SameMix {Q : Type} {R : Q → Type} {σ τ ι : Type} [Fintype ι] [Nonempty ι]
    (h : ι → (x : Q) → σ → PMF (R x × σ)) (s : σ) (o : σ → Log × ℕ)
    (h' : ι → (x : Q) → τ → PMF (R x × τ)) (t : τ) (o' : τ → Log × ℕ) : Prop :=
  ∀ (α : Type) (p : Prog Q R α) (f : α × Log × ℕ → ℝ≥0∞), (∀ a l n, 0 < n → f (a, l, n) = 0) →
    (mean (unif ι) fun Θ => mean (lawWith (h Θ) p s) fun r => f (r.1, o r.2)) =
      mean (unif ι) fun Θ => mean (lawWith (h' Θ) p t) fun r => f (r.1, o' r.2)

/-- **Seeds drawn as they are read are a table drawn at the start.** For every framed kernel and all pieces of the honest
dealer, the real engine with random seeds agrees with the engine over a uniform table of seeds. It holds on dead runs too,
which the claim does not use. -/
def EagerAgree : Prop := ∀ [EarlyRule] (H : Bytes → Out) (E : Rho → Mat) (F : Field₂) (M : EtaMac)
    (Fpr : PairKey → Sid → Seed F M) (c : Corruption) (a : Rho × Mat) (s : Pair) (named : Party → ModPair)
    (keys : Party → PairKey) (pc : Party → ModPair) (κ : FieldKernel F M),
  SameMix (fun _ : SeedTable F M => hostKernel H E Fpr c a s named keys pc (framed c a.2 (truePiece c s named) (EW H E) κ))
    startRandom seenRandom (hostEager H E Fpr c a s named keys pc κ) startEager seenEager

/-- **A table whose entries are read once.** Let `h T` be a host for each table `T` of values by name, and let `read u` be the
names whose entries the steps so far have read. Suppose that a step reads no entry that was read before, that a read name
stays read, and that for each test which reads the table only at the names unread after the step, a uniform table followed by
a step of `h T` gives the mean that a step of `h'` followed by a uniform table gives. Then a run under `h T` for a uniform
table has the law of a run under `h'`. -/
def ReadOnce : Prop :=
  ∀ {Q U N V : Type} {R : Q → Type} [Fintype N] [DecidableEq N] [Fintype V] [Nonempty V]
    (h : (N → V) → (x : Q) → U → PMF (R x × U)) (h' : (x : Q) → U → PMF (R x × U)) (read : U → N → Prop),
    (∀ T T' x u, (∀ n, ¬ read u n → T n = T' n) → h T x u = h T' x u) →
    (∀ T x u, ∀ r ∈ (h T x u).support, ∀ n, read u n → read r.2 n) →
    (∀ x u (G : R x × U → (N → V) → ℝ≥0∞), (∀ r T T', (∀ n, ¬ read r.2 n → T n = T' n) → G r T = G r T') →
      (mean (unif (N → V)) fun T => mean (h T x u) fun r => G r T) = mean (h' x u) fun r => mean (unif (N → V)) (G r)) →
    ∀ {α : Type} (p : Prog Q R α) (u : U) (f : α × U → ℝ≥0∞),
      (mean (unif (N → V)) fun T => mean (lawWith (h T) p u) f) = mean (lawWith h' p u) f
end Nunatak.Engine
