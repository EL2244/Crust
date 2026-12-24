import Nunatak.Engine.Proof.Hosts.Keep
/-! # The invariant of the real engine under which the records agree

The real engine with random seeds keeps, on live states, the structural invariant (`RState.Good`) and these facts on the
seeds that its state holds (`RandState.view`):

* `RState.Held`: the seeds of each name that a run, a kept nonce or signing's index refers to have been drawn, so that later
  draws leave them as they are;
* `RState.GOldTrue`: a run's roundings of its plan's old nonces are the roundings of their pieces;
* `RState.KeptTrue` (`Inv`): a kept rounding is the rounding of the nonce's pieces;
* `RState.DoneTrue`: a done run's openings give the true rounding of each fresh nonce and the true masked high bits of each
  attempt;
* `RState.Parts` (`Inv`): under an honest dealer, a run's part is the plain part of the dealer's answer;
* `RState.History` (`Inv`): a run's history of halves, coins, levels and ends;
* `RState.ProtoTrue`: each nonce that joined signing has, at its index, a record of its roles, the seeds' pieces and their
  rounding;
* `RState.DealtTrue`: each answer of the honest dealer has the dealer's form on the seeds.

`KeepJ` gathers them. `keepAgree` reduces the real engine's agreement with the engine that joins with the seeds' own values
to two claims on `KeepJ`: the real engine keeps it along live steps (`KeepJKept`), and under it the records agree where a
batch joins (`KeepJSettles`). -/
noncomputable section
namespace Nunatak.Engine
open Classical Function Common Nunatak.Protocol Nunatak.Engine.Hosts

section KeepJ
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F : Field₂} {M : EtaMac}

/-- The hidden seeds of the roles at a name have been drawn. -/
def RandState.Held (c : Corruption) (st : RandState F M) (roles : Roles) (sd : Sid) : Prop :=
  ∀ K : Piece, hiddenKey c (roles (lacking K)) → (st.seeds (roles (lacking K), sd)).isSome

/-- **The form of the honest dealer's answer** to the request `rq` with name `sd`, from the seeds `sA` and `sB` and the pieces
`keyA` and `keyB` of the key, whatever the oracles answered: each part is padded by its seed and restricted to the plan; the
part for `E₂` holds the dealer's halves, and each part holds the words of its signer's tags for signing. The digests, levels,
pairs and tags on coins are left open. -/
def DealerForm (A : Mat) (rq : Request) (sd : Sid) (sA sB : Sid → Seed F M) (keyA keyB : ModPair)
    (out : (PartOne F M × B32) × (PartTwo F M × B32)) : Prop :=
  (∃ x : (Fin 6 → B64) × FinalPair F × (Fin 5 → F.E),
    out.1.1 = PartOne.restrict rq ((x.1, x.2.1, x.2.2, fun k => encodeTag ((signingTags A rq sd sA sB 0 keyA).1 k),
      fun t => encodeAttempt ((signingTags A rq sd sA sB 0 keyA).2 t)) + (sA sd).padOne)) ∧
  (∃ x : (Fin 5 → LevelVals F) × FinalPair F × (Fin 5 → F.E),
    out.2.1 = PartTwo.restrict rq (((dealtHalves A rq sd sA sB .nonce, dealtHalves A rq sd sA sB .commit), x.1, x.2.1, x.2.2,
      fun k => encodeTag ((signingTags A rq sd sB sA 1 keyB).1 k),
      fun t => encodeAttempt ((signingTags A rq sd sB sA 1 keyB).2 t)) +
        (sB sd).padTwo (toCount rq.plan.fresh) (toCount rq.plan.attempts.length)))

/-- **The honest dealer's answers are true**: for each answer that the honest dealer gave, the hidden seeds at the request's
name and at its old names have been drawn, and the answer has the dealer's form on the seeds of the view `v` and the pieces
`piece` of the key. -/
def RState.DealtTrue (c : Corruption) (A : Mat) (piece : Party → ModPair) (v : SeedView F M) (z : RState F M)
    (st : RandState F M) : Prop :=
  ∀ d ∈ z.dealt, st.Held c d.1.plan.roles d.2.1 ∧ (∀ o ∈ d.1.plan.old, st.Held c d.1.plan.roles o.1) ∧
    DealerForm A d.1 d.2.1 (v.at d.1 d.2.1 0) (v.at d.1 d.2.1 1) (keyPieceAt piece d.1.plan.roles 0)
      (keyPieceAt piece d.1.plan.roles 1) d.2.2

/-- **The seeds that the state refers to are drawn**: at the name and the old names of each run with a name, at the name of each
kept nonce, and at the name of each nonce in signing's index. -/
def RState.Held (c : Corruption) (z : RState F M) (st : RandState F M) : Prop :=
  (∀ r ∈ z.runs, ∀ sd, r.sid = some sd → st.Held c r.plan.roles sd ∧ ∀ o ∈ r.plan.old, st.Held c r.plan.roles o.1) ∧
  (∀ e ∈ z.kept, st.Held c e.2.2.2.1 e.2.1) ∧
  (∀ x ∈ z.index, ∃ rq, (rq, x.1.1) ∈ z.names ∧ st.Held c rq.plan.roles x.1.1)

/-- **A run's roundings of its old nonces are true**, and zero past its plan's nonces. -/
def RState.GOldTrue (v : SeedView F M) (z : RState F M) : Prop :=
  ∀ r ∈ z.runs, (∀ j, r.plan.fresh ≤ j → j < r.plan.nonces →
    r.gOld j = Nunatak.gOf fun K => noncePiece (v.of r.plan.roles K) 0 r.plan j) ∧
    ∀ j, r.plan.nonces ≤ j → r.gOld j = 0

/-- **A done run's openings are true**: the rounding of each fresh nonce and the masked high bits of each attempt of its
batch, as its openings give them, are those of the seeds' pieces. -/
def RState.DoneTrue (A : Mat) (v : SeedView F M) (z : RState F M) : Prop :=
  ∀ r ∈ z.runs, r.done → ∀ rq sd, r.request = some rq → r.sid = some sd →
    let seed := v.at rq sd
    let I := Run.inputs F M A r rq sd seed
    (∀ k : Fin cap, k.val < rq.plan.fresh → I.gFresh r.st k = Nunatak.gOf fun K => (seed K sd).nonce k) ∧
    (∀ t : Fin cap, t.val < rq.plan.attempts.length →
      I.w1Hat r.st t = w1Of (x's A (fun K => noncePiece (seed K) sd rq.plan (rq.plan.placeOf t))
          (fun K => maskImage A ((seed K sd).attempt t)) (fun K => dither'Of ((seed K sd).attempt t))) +
        (seed 0 sd).eta t + (seed 1 sd).eta t)

/-- **Signing holds the true records of the nonces that joined**: at the index of each nonce that joined, a record with the
roles of its batch, the seeds' pieces and their rounding. -/
def RState.ProtoTrue (v : SeedView F M) (z : RState F M) (proto : Protocol.State M) : Prop :=
  ∀ x ∈ z.index, ∃ rq, (rq, x.1.1) ∈ z.names ∧ x.1.2 < rq.plan.fresh ∧ ∃ n, proto.nonces[x.2]? = some n ∧
    n.roles = rq.plan.roles ∧ n.X = (fun K => (v.of rq.plan.roles K x.1.1).nonce (toCap x.1.2)) ∧
    n.g = Nunatak.gOf n.X

variable [EarlyRule] (W : World) (c : Corruption) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair)
  (Fpr : PairKey → Sid → Seed F M) (keys : Party → PairKey)
/-- **The invariant of the real engine's live states**, at the state `z` of the engine and `st` of the hook with random
seeds. -/
def KeepJ (z : RState F M) (st : RandState F M) : Prop :=
  let v := st.view c Fpr keys
  z.Good c ∧ z.Held c st ∧ z.GOldTrue v ∧ z.KeptTrue v ∧ z.DoneTrue a.2 v ∧ z.Parts c v ∧ z.History a.2 v ∧
    z.ProtoTrue v st.proto ∧ z.DealtTrue c a.2 piece v st

/-- **The real engine keeps the invariant** along live steps. -/
def KeepJKept : Prop :=
  ∀ x z st, KeepJ c a piece Fpr keys z st → z.Live →
    Leaves (fun r => r.2.1.Live → KeepJ c a piece Fpr keys r.2.1 r.2.2)
      (engineWith c (Ops.ofHook (Hook.random W c a s piece Fpr keys) a.2 c piece) x (z, st))

/-- **Under the invariant, the records agree where a batch joins.** -/
def KeepJSettles : Prop :=
  ∀ z st, KeepJ c a piece Fpr keys z st → z.Live → SettleTrue W c a s piece Fpr keys z st
omit [EarlyRule] in
/-- The first state keeps the invariant. -/
theorem keepJ_init : KeepJ c a piece Fpr keys (RState.init F M) RandState.init := by
  refine ⟨RState.good_init c, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [RState.init, RState.GOldTrue, RState.KeptTrue, RState.DoneTrue, RState.Parts, RState.History, RState.ProtoTrue,
      RState.DealtTrue]
end KeepJ

section Agree
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable [EarlyRule] (H : Bytes → Out) (E : Rho → Mat) {F : Field₂} {M : EtaMac} (Fpr : PairKey → Sid → Seed F M)
  (c : Corruption) (a : Rho × Mat) (s : Pair) (named : Party → ModPair) (keys : Party → PairKey)

/-- **The records that the signers computed are those of the seeds' own values, on live runs**, from the two claims on the
invariant. -/
theorem keepAgree (hK : KeepJKept (EW H E) c a s (truePiece c s named) Fpr keys)
    (hS : KeepJSettles (EW H E) c a s (truePiece c s named) Fpr keys) :
    SameLive (hostRandom H E Fpr c a s named keys) startRandom seenRandom
      (hostKernel H E Fpr c a s named keys (truePiece c s named) (keep c a.2 (truePiece c s named) (EW H E)))
      startRandom seenRandom :=
  keepAgree_of H E Fpr c a s named keys (fun u => KeepJ c a (truePiece c s named) Fpr keys u.1.1 u.1.2)
    (keepJ_init c a (truePiece c s named) Fpr keys)
    (fun x u hu hl r hr hrl => mem_under_of_leaves (P := fun x r => r.2.1.Live → KeepJ c a (truePiece c s named) Fpr keys r.2.1 r.2.2)
      (oracles H E) _ x u (hK x u.1.1 u.1.2 hu hl) r hr hrl)
    (fun u hu hl => hS u.1.1 u.1.2 hu hl)
end Agree
end Nunatak.Engine
