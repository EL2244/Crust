import Nunatak.Engine.Proof.SimHop.Statement
import Nunatak.Engine.Proof.Hosts.Defs
import Common.Tools.Same
/-! # The compact simulator, between the simulator and the engine with redrawn records

The simulator's game with ideal preprocessing keeps the ideal state of signing, in which nonces and attempts are numbered as
the simulator asked for them, and it plants the hidden seed of a batch whose signer is corrupt when the batch is first named.
The engine with redrawn records (`hostKernel` with the kernel `redraw`) keeps a compact state of signing, numbered in the order of
joining, draws the hidden seed when it is first read, and draws the hidden values of a batch's records when the batch joins
signing, given what the seed shows.

**The compact simulator** (`hostCompact`) stands between them. It is the engine with random oracles and a compact state of signing,
like the engine with redrawn records, and it plants like the simulator: when the oracle first names a well-formed request in
whose roles the corrupt party is a signer, it draws what the ideal preprocessing would draw for the batch's records (the
*waiting* hidden values, `Laws.Fields`) and fits the hidden seed to them, as `plant` does. When the batch joins signing, its
records come from the waiting values; a batch that was not planted draws them uniformly, as `late`'s asks do.

* `CompactAgree`: the simulator's game and the compact simulator agree on live runs. The step from one to the other renames
  nonces and attempts (`SimHop.Rename`) and keeps the ideal hidden values as waiting values.
* `RedrawAgree`: the compact simulator and the engine with redrawn records agree on live runs. A hidden seed and its batch's
  hidden values may be drawn in either order (`SimHop.SwapGiven` and the fits of keys).
-/
noncomputable section
namespace Nunatak.Engine.SimHop
open Classical Finset Function Common Nunatak.Protocol
open scoped ENNReal

variable {F : Field₂} {M : EtaMac}

/-- The state of the compact simulator's hook: the compact state of signing, the seeds of the hidden pairs (planted or drawn),
those read at their own name, the keys that the honest parties use of these, for each planted name its request and, until
it joins signing, the hidden values of its records, and the indices in the compact state of the fresh nonces of the batches
that joined, as the engine notes them. -/
structure PState (F : Field₂) (M : EtaMac) where
  (proto : Protocol.State M) (seeds : Party × Sid → Option (Seed F M)) (readSeeds : List (Party × Sid))
  (hiddenKeys : List B32) (planted : Sid → Option Request) (waiting : Sid → Option (Laws.Fields M))
  (index : List ((Sid × ℕ) × ℕ))

/-- The empty state. -/
def PState.init : PState F M := ⟨⟨[], [], [], []⟩, fun _ => none, [], [], fun _ => none, fun _ => none, []⟩

/-- The index in the compact state of signing of a nonce, by its batch and place. -/
def PState.indexOf (ps : PState F M) (x : Sid × ℕ) : Option ℕ := (ps.index.find? (·.1 = x)).map (·.2)

/-- The hidden piece `J` of an old nonce in the ideal preprocessing: its record's, if its batch joined signing, and else its
batch's waiting value. -/
def PState.heldX (ps : PState F M) (J : Piece) (s' : Sid) (n : Fin cap) : NoncePiece :=
  match ps.indexOf (s', n.val) with
  | some k => (ps.proto.nonces.getD k ⟨1, 0, 0, fun _ => none, fun _ => false⟩).X J
  | none => ((ps.waiting s').map fun w => w.nonce n).getD 0

/-- The nonce at place `j` of a plan has a record in the ideal preprocessing when the batch is planted: it is a fresh nonce,
or an old nonce of a planted batch with the same roles, at a place below its count of fresh nonces. -/
def HasRecord (planted : Sid → Option Request) (rq : Request) (j : ℕ) : Prop :=
  j < rq.plan.fresh ∨ ∃ x, rq.plan.oldAt j = some x ∧ ∃ rq', planted x.1 = some rq' ∧ x.2.val < rq'.plan.fresh ∧
    rq'.plan.roles = rq.plan.roles

/-- What the signing fields `f` of the hidden seed show the corrupt signer of a batch, in a setting: the rounding of each fresh
nonce, the dealer's tags on the corrupt signer's values under `f`'s keys, and the masked high bits of each attempt of the
plan; zero past the plan. -/
def fieldView (S : Laws.Setting F M) (f : Laws.Fields M) : (Fin cap → Vec 5 (ZMod 8)) × Laws.Tags M × (Fin cap → Eta) :=
  let ω : Laws.Hidden M := (f, 0)
  (fun k => if k.val < S.rq.plan.fresh then Nunatak.gOf (fun L => (S.seeds ω L S.sid).nonce k) else 0, S.tags ω,
    fun a => if a.val < S.rq.plan.attempts.length then
      S.w1At ω a + (S.seeds ω 0 S.sid).eta a + (S.seeds ω 1 S.sid).eta a else 0)


/-- The seeds of each piece at a planted batch with name `sd`, whose signer `i` is the corrupt party: `hidden` for the piece
that `i` lacks, and `known` for the others. -/
def plantSeeds (i : Signer) (known : Piece → Sid → Seed F M) (hidden : Sid → Seed F M) : Piece → Sid → Seed F M :=
  fun L s' => if L = pieceOf (1 - i) then hidden s' else known L s'

/-- The setting of a planted batch as its corrupt signer `i` sees it, with the hidden pieces of old nonces `oldX`: the seed's
own (`hidden`) for the seed's values, the waiting ones for the ideal preprocessing's. -/
def plantSetting (c : Corruption) (A : Mat) (piece : Party → ModPair) (rq : Request) (sd : Sid)
    (known : Piece → Sid → Seed F M) (hidden : Sid → Seed F M) (oldX : Sid → Fin cap → NoncePiece) : Laws.Setting F M :=
  let i := (signerOf c rq.plan.roles).getD 0
  postSetting A piece i (plantSeeds i known hidden) rq sd oldX

/-- The waiting values with every slot that no record reads set to zero: the slots past the plan's fresh nonces and
attempts, and the attempts whose nonce has no record. -/
def trim (planted : Sid → Option Request) (rq : Request) (ω : Laws.Fields M) : Laws.Fields M :=
  let kept (t : Fin cap) : Prop := t.val < rq.plan.attempts.length ∧ HasRecord planted rq (rq.plan.placeOf t.val)
  ⟨fun k => if k.val < rq.plan.fresh then ω.nonce k else 0, fun t => if kept t then ω.attempt t else 0,
    fun t => if kept t then ω.eta t else 0, ω.batchKey, fun t => if kept t then ω.attemptKey t else 0⟩

section Plant
variable {Q : Type} {R : Q → Type}
/-- **Planting in the compact simulator**, for a request `rq` with name `sd` whose signer is the corrupt party: the ideal
preprocessing's hidden values of the batch are uniform, and the planted seed's signing fields are drawn by
`Laws.Setting.kernel` at what the ideal values show the corrupt signer, as `plant` fits them; the seed's other fields are
uniform. It gives the planted seed and the waiting values, which keep the ideal values that a record reads (`trim`).
`known K` is the seed of piece `K` at a name, for the pieces that the corrupt signer holds, `hidden` that of the hidden
piece at other names, `planted` the requests of the planted batches, and `oldX` the hidden pieces of old nonces in the ideal
preprocessing. -/
def plantP (c : Corruption) (A : Mat) (piece : Party → ModPair) (rq : Request) (sd : Sid)
    (known : Piece → Sid → Seed F M) (hidden : Sid → Seed F M) (planted : Sid → Option Request)
    (oldX : Sid → Fin cap → NoncePiece) : Prog Q R (Seed F M × Laws.Fields M) := do
  let Sw := plantSetting c A piece rq sd known hidden oldX
  let Sh := plantSetting c A piece rq sd known hidden fun s' => (hidden s').nonce
  let ω ← sample (unif (Laws.Fields M))
  let v := fieldView Sw ω
  let θf ← sample (Sh.kernel v.1 v.2.1 v.2.2)
  let base ← sample (unif (Seed F M))
  pure (base.withFields θf, trim planted rq ω)
end Plant

/-- **The law of the waiting values given the planted seed.** For a batch whose signer is the corrupt party, with the hidden
seed `θ`: `Laws.Setting.kernel` at what `θ`'s signing fields show, in the setting whose hidden pieces of old nonces are
`oldX` (those of the ideal preprocessing), with the slots that no record reads set to zero. It is the kernel `redrawFields`
when `oldX` is the pieces that signing holds. -/
def plantKernel (c : Corruption) (A : Mat) (piece : Party → ModPair) (rq : Request) (sd : Sid)
    (known : Piece → Sid → Seed F M) (hidden : Sid → Seed F M) (planted : Sid → Option Request)
    (oldX : Sid → Fin cap → NoncePiece) (θ : Seed F M) : PMF (Laws.Fields M) :=
  let Sw := plantSetting c A piece rq sd known hidden oldX
  let Sh := plantSetting c A piece rq sd known hidden fun s' => (hidden s').nonce
  let v := fieldView Sh θ.fields
  (Sw.kernel v.1 v.2.1 v.2.2).map (trim planted rq)

/-- **Planting may draw the seed first** (the step of hop A2 at a first naming). For a well-formed request whose signer is the
corrupt party, planting (`plantP`) gives the planted seed and the waiting values the
law of a uniform seed followed by `plantKernel`, under every host. It puts together the three swaps: of each fresh nonce's
hidden piece, of the keys, and of each attempt's `η`, through `SwapGiven` and `Laws.Setting.KernelGiven`. -/
def PlantSwap : Prop := ∀ {Q : Type} {R : Q → Type} (F : Field₂) (M : EtaMac) (c : Corruption) (A : Mat)
    (piece : Party → ModPair) (rq : Request) (sd : Sid) (known : Piece → Sid → Seed F M) (hidden : Sid → Seed F M)
    (planted : Sid → Option Request) (oldX : Sid → Fin cap → NoncePiece),
  (plantP (Q := Q) (R := R) c A piece rq sd known hidden planted oldX).Same
    (do let θ ← sample (unif (Seed F M)); let ω ← sample (plantKernel c A piece rq sd known hidden planted oldX θ)
        pure (θ, ω))

section Hook
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable [EarlyRule] (H : Bytes → Out) (E : Rho → Mat) (Fpr : PairKey → Sid → Seed F M) (c : Corruption) (a : Rho × Mat)
  (s : Pair) (named : Party → ModPair) (keys : Party → PairKey)

/-- **The hook of the compact simulator.** Oracles go to the world and the engine's random oracles; when the oracle first
names a well-formed request in whose roles the corrupt party is a signer, and no seed of the hidden pair is held at that
name, the hook plants it (`plantP`, with the named pieces), and notes its request and waiting values. The seeds of the hidden pairs are read as `Hook.random` reads
them, planted or drawn at the first read. Signing is `Statement.Protocol`'s on the compact state, with the true pieces. A
batch joins signing with the records from its waiting values if it was planted, and from uniform hidden values if not; its
waiting values are then dropped, and the hook notes the indices of its fresh nonces as the engine does. -/
def hookCompact : Hook F M (EW H E) ((EW H E).Q ⊕ Call F M) (Two (EW H E).R (Call.Reply F M)) (PState F M) where
  ora y st := do
    let v ← call (R := Two (EW H E).R (Call.Reply F M)) y
    match y, v with
    | .inr (.sid rq), sd =>
      if c.active ∧ (signerOf c rq.plan.roles).isSome ∧ rq.plan.Ok ∧ st.seeds (c.party, sd) = none then do
        let (θ, ω) ← plantP c a.2 named rq sd (fun L s' => Fpr (keys (rq.plan.roles (lacking L))) s')
          (fun s' => (st.seeds (c.party, s')).getD (Classical.arbitrary _)) st.planted
          (st.heldX (hiddenPiece c rq.plan.roles))
        pure (v, { st with
          seeds := update st.seeds (c.party, sd) (some θ)
          planted := update st.planted sd (some rq)
          waiting := update st.waiting sd (some ω) })
      else pure (v, st)
    | _, _ => pure (v, st)
  hiddenKeys st := st.hiddenKeys
  src p rq sd st := if hiddenKey c p then do
      let (v, st) ← match st.seeds (p, sd) with
        | some v => pure (v, st)
        | none => (fun v => (v, { st with seeds := update st.seeds (p, sd) (some v) })) <$> sample (unif (Seed F M))
      match rq with
      | some rq => pure (v, if (p, sd) ∈ st.readSeeds then st else
          { st with readSeeds := st.readSeeds ++ [(p, sd)], hiddenKeys := st.hiddenKeys ++ keysOf (pieceLackedBy rq.plan.roles p) v })
      | none => pure (v, st)
    else pure (Fpr (keys p) sd, st)
  sign x st := (fun r => (r.1, { st with proto := r.2 })) <$>
    (Protocol.parties (EW H E) c a s (truePiece c s named) (.inr x) st.proto).via fun y => call (Sum.inl y)
  settle seedP rq sd z st := do
    let ω ← match st.waiting sd with
      | some ω => pure ω
      | none => sample (unif (Laws.Fields M))
    pure (let r := ideal c a.2 (truePiece c s named) (seedsWith c rq.plan.roles sd seedP ω) rq sd z st.proto
      ({ st with
          proto := r.1
          waiting := update st.waiting sd none
          index := st.index ++ (List.range rq.plan.fresh).zipWith (fun k i => ((sd, k), i)) r.2 }, r.2))

/-- **The compact simulator**, as one step of the second stage: the engine over the compact simulator's hook with the named
pieces for the honest dealer, with the engine's oracles drawn as they are read. -/
def hostCompact : (x : FCall (EW H E) F M) → (RState F M × PState F M) × Table F M →
    PMF (FReply (EW H E) F M x × (RState F M × PState F M) × Table F M) :=
  under (oracles H E) (engineWith c (Ops.ofHook (hookCompact H E Fpr c a s named keys) a.2 c named))
/-- The first state of the compact simulator. -/
def startCompact : (RState F M × PState F M) × Table F M := ((RState.init F M, PState.init), fun _ => none)
/-- What the tests read of a state of the compact simulator: the log of signing and the count of slips. -/
def seenCompact (u : (RState F M × PState F M) × Table F M) : Log × ℕ := (u.1.2.proto.log, u.1.1.slips.length)
end Hook

/-- **The simulator and the compact simulator agree on live runs** (hop A1), for every hash, ExpandA, field of the checks,
field of the tag on `η`, function in place of the PRF, corruption, matrix, stock key, named pieces and named pair keys. The
claim renames nonces and attempts and keeps the ideal hidden values; it says nothing of runs with a slip. -/
def CompactAgree : Prop := ∀ [EarlyRule] (H : Bytes → Out) (E : Rho → Mat) (F : Field₂) (M : EtaMac)
    (Fpr : PairKey → Sid → Seed F M) (c : Corruption) (a : Rho × Mat) (s : Pair) (named : Party → ModPair)
    (keys : Party → PairKey),
  SameLive (hostPlanted H E Fpr c a s named keys) startPlanted seenPlanted
    (hostCompact H E Fpr c a s named keys) startCompact seenCompact

/-- **The compact simulator and the engine with redrawn records agree on live runs** (hop A2): the engine with random seeds,
the named pieces for the honest dealer and the kernel `redraw` that draws a batch's hidden values afresh when it joins
signing. The claim moves the draw of a planted seed to its first read and the draw of its batch's hidden values to its
joining; it says nothing of runs with a slip. -/
def RedrawAgree : Prop := ∀ [EarlyRule] (H : Bytes → Out) (E : Rho → Mat) (F : Field₂) (M : EtaMac)
    (Fpr : PairKey → Sid → Seed F M) (c : Corruption) (a : Rho × Mat) (s : Pair) (named : Party → ModPair)
    (keys : Party → PairKey),
  SameLive (hostCompact H E Fpr c a s named keys) startCompact seenCompact
    (hostKernel H E Fpr c a s named keys named (redraw c a.2 (truePiece c s named) (EW H E))) startRandom seenRandom
end Nunatak.Engine.SimHop
