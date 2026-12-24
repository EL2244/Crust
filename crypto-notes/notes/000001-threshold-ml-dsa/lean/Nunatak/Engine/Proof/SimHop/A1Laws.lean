import Nunatak.Engine.Proof.SimHop.A1Rec
/-! # The laws of the simulator's asks of the ideal preprocessing: statements

The simulator asks the ideal preprocessing for a batch's records at two points: when it plants a hidden seed (`plant`) and when
a batch that it did not plant joins signing (`late`). Each is a sequence of asks, answered on the ideal state of signing, and
draws. These claims give the law of each as the image of one draw.

* `PlantLaw`: planting has the law of the compact simulator's planting (`plantLaw`, the law of `plantP`); the ideal state grows
  by the records of the batch, its fresh nonces and its attempts that have a record, from the waiting values.
* `LateLaw`: the late asks append the records that `ideal` makes from uniform hidden signing fields. -/
noncomputable section
namespace Nunatak.Engine.SimHop
open Classical Function Common Nunatak.Protocol

variable {F : Field₂} {M : EtaMac}

/-- The law of the compact simulator's planting (`plantP`), which calls nothing. -/
def plantLaw (c : Corruption) (A : Mat) (piece : Party → ModPair) (rq : Request) (sd : Sid)
    (known : Piece → Sid → Seed F M) (hidden : Sid → Seed F M) (planted : Sid → Option Request)
    (oldX : Sid → Fin cap → NoncePiece) : PMF (Seed F M × Laws.Fields M) :=
  let Sw := plantSetting c A piece rq sd known hidden oldX
  let Sh := plantSetting c A piece rq sd known hidden fun s' => (hidden s').nonce
  (unif (Laws.Fields M)).bind fun ω =>
    (Sh.kernel (fieldView Sw ω).1 (fieldView Sw ω).2.1 (fieldView Sw ω).2.2).bind fun θf =>
      (unif (Seed F M)).map fun base => (base.withFields θf, trim planted rq ω)

/-- The signing fields of each piece at a batch: `ω` for the hidden piece, and the seeds' own for the others. -/
def fieldsAt (c : Corruption) (roles : Roles) (seed : Piece → Seed F M) (ω : Laws.Fields M) : Piece → Laws.Fields M :=
  fun K => if K = hiddenPiece c roles then ω else (seed K).fields

/-- The number in the ideal state of the nonce at place `j` of a plan, as `plant` finds it: a fresh nonce from the count of
nonces on, and an old one by the numbers of its planted batch. -/
def plantNo (zs : SimState F M) (plan : Plan) (j : ℕ) : Option ℕ :=
  if j < plan.fresh then some (zs.counts.2.1 + j) else
    (plan.oldAt j).bind fun x => (zs.plantOf x.1).bind fun p => p.2.1[x.2.val]?

/-- The attempts of a plan below `n` whose nonce has a record. -/
def recorded (planted : Sid → Option Request) (rq : Request) (n : ℕ) : List ℕ :=
  (List.range n).filter fun t => HasRecord planted rq (rq.plan.placeOf t)

/-- The ideal numbers that `plant` notes for the attempts of a plan: from `na` on, in order, for the attempts whose nonce has a
record, and zero for the others. -/
def plantAttempts (planted : Sid → Option Request) (rq : Request) (na : ℕ) : List ℕ :=
  (List.range rq.plan.attempts.length).map fun t =>
    if HasRecord planted rq (rq.plan.placeOf t) then na + (recorded planted rq t).length else 0

/-- The simulator's state after it planted the seed `θ` for the request `rq` with name `sd`. -/
def plantedSim (c : Corruption) (planted : Sid → Option Request) (rq : Request) (sd : Sid) (zs : SimState F M) (θ : Seed F M) :
    SimState F M :=
  { zs with
    seeds := update zs.seeds (c.party, sd) (some θ)
    planted := zs.planted ++ [(sd, zs.counts.1, (List.range rq.plan.fresh).map (zs.counts.2.1 + ·),
      plantAttempts planted rq zs.counts.2.2)]
    counts := (zs.counts.1 + 1, zs.counts.2.1 + rq.plan.fresh,
      zs.counts.2.2 + (recorded planted rq rq.plan.attempts.length).length) }

/-- The ideal state after planting, from the signing fields `f` of each piece: the batch, its fresh nonces, and its attempts
whose nonce has a record. -/
def plantedIdeal (c : Corruption) (A : Mat) (piece : Party → ModPair) (planted : Sid → Option Request) (rq : Request)
    (zs : SimState F M) (st : Protocol.State M) (f : Piece → Laws.Fields M) : Protocol.State M :=
  let b := batchRec c piece rq.plan.roles f 0
  let nonces := st.nonces ++ (List.range rq.plan.fresh).map (nonceRec rq.plan.roles f)
  ⟨st.batches ++ [b], nonces, st.attempts ++ (recorded planted rq rq.plan.attempts.length).map fun t =>
      attemptRec c A b ((plantNo zs rq.plan (rq.plan.placeOf t)).getD 0)
        (nonces.getD ((plantNo zs rq.plan (rq.plan.placeOf t)).getD 0) (noNonce rq.plan.roles)) f t 0, st.log⟩

/-- What planting needs of the old nonces of a plan. An old nonce that has a record has an ideal number and a record there with
the plan's roles, whose pieces are those of the known seeds and, for the hidden piece, `oldX`. An old nonce that has no
record has no ideal number, or a record there with other roles. -/
def OldRecords (c : Corruption) (planted : Sid → Option Request) (rq : Request) (known : Piece → Sid → Seed F M)
    (oldX : Sid → Fin cap → NoncePiece) (zs : SimState F M) (st : Protocol.State M) : Prop :=
  ∀ j x, rq.plan.oldAt j = some x →
    (HasRecord planted rq j → ∃ idx n, plantNo zs rq.plan j = some idx ∧ st.nonces[idx]? = some n ∧ n.roles = rq.plan.roles ∧
      ∀ L, n.X L = if L = hiddenPiece c rq.plan.roles then oldX x.1 x.2 else (known L x.1).nonce x.2) ∧
    (¬ HasRecord planted rq j → ∀ idx, plantNo zs rq.plan j = some idx →
      ∃ n, st.nonces[idx]? = some n ∧ n.roles ≠ rq.plan.roles)

/-- **The law of planting.** For a request that the simulator plants, whose old nonces lie at other names and meet
`OldRecords`, from a simulator's state whose counts are the lengths of the ideal state's lists: `plant`, with its asks answered
by the ideal preprocessing, has the law of `plantLaw`, read as the planted seed, the simulator's state `plantedSim` and the ideal
state `plantedIdeal` from the waiting values. -/
def PlantLaw : Prop := ∀ [EarlyRule] (H : Bytes → Out) (E : Rho → Mat) (F : Field₂) (M : EtaMac) (c : Corruption)
    (a : Rho × Mat) (s : Pair) (named : Party → ModPair) (rq : Request) (sd : Sid) (known : Piece → Sid → Seed F M)
    (hidden : Sid → Seed F M) (planted : Sid → Option Request) (oldX : Sid → Fin cap → NoncePiece) (zs : SimState F M)
    (st : Protocol.State M),
  Plants c rq → (∀ o ∈ rq.plan.old, o.1 ≠ sd) → zs.counts = (st.batches.length, st.nonces.length, st.attempts.length) →
  OldRecords c planted rq known oldX zs st →
  lawWith (idealParties H E c a s named) (plant (EW H E) c a rq sd known hidden named zs) st =
    (plantLaw c a.2 named rq sd known hidden planted oldX).map fun x =>
      ((x.1, plantedSim c planted rq sd zs x.1),
        plantedIdeal c a.2 (truePiece c s named) planted rq zs st (fieldsAt c rq.plan.roles (fun K => known K sd) x.2))

/-- **The law of the late asks.** For a well-formed request each of whose old nonces has, at the number that the engine's index
gives it, a record with the plan's roles, from a simulator's state whose counts are the lengths of the ideal state's lists:
`late`, with its asks answered by the ideal preprocessing, appends the records that `ideal` makes from the seeds with uniform
signing fields for the hidden piece. -/
def LateLaw : Prop := ∀ [EarlyRule] (H : Bytes → Out) (E : Rho → Mat) (F : Field₂) (M : EtaMac) (c : Corruption)
    (a : Rho × Mat) (s : Pair) (named : Party → ModPair) (seedP : Piece → Sid → Seed F M) (rq : Request) (sd : Sid)
    (zr : RState F M) (zs : SimState F M) (st : Protocol.State M),
  rq.plan.Ok → zs.counts = (st.batches.length, st.nonces.length, st.attempts.length) →
  (∀ j x, rq.plan.oldAt j = some x → ∃ idx n, zr.indexOf (x.1, x.2.val) = some idx ∧ st.nonces[idx]? = some n ∧
    n.roles = rq.plan.roles) →
  lawWith (idealParties H E c a s named) (late (EW H E) c seedP rq sd zr zs) st =
    (unif (Laws.Fields M)).map fun ω =>
      let r := ideal c a.2 (truePiece c s named) (seedsWith c rq.plan.roles sd seedP ω) rq sd zr st
      (({ zs with counts := (zs.counts.1 + 1, zs.counts.2.1 + rq.plan.fresh, zs.counts.2.2 + rq.plan.attempts.length) },
        r.2, (List.range rq.plan.attempts.length).map (zs.counts.2.2 + ·)), r.1)
end Nunatak.Engine.SimHop
