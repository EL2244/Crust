import Nunatak.Engine.Proof.Honest.Statement
import Nunatak.Engine.Proof.Honest.Agree
import Nunatak.Engine.Proof.Toward.EagerProof
import Nunatak.Engine.Proof.Hosts.Steps
/-! # The engine over a table of seeds, part by part -/
noncomputable section
namespace Nunatak.Engine.Honest
open Classical Finset Function Common Nunatak.Protocol Tools
open scoped ENNReal
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F : Field₂} {M : EtaMac}

section Real
variable {W : World} {Q : Type} {R : Q → Type} {σ : Type}
theorem pick_real (c : Corruption) (r : Run F M) : (Play.real : Play F M).pick c r = Play.real := ite_self _
/-- The engine over its own computations is the engine. -/
theorem play_real (h : Hook F M W Q R σ) (A : Mat) (c : Corruption) (pc : Party → ModPair) :
    Ops.play Play.real h A c pc = Ops.ofHook h A c pc := by
  unfold Ops.play
  simp only [pick_real]
  conv_rhs => unfold Ops.ofHook
  congr 1
  funext i r rq sd x mac u
  refine congrArg _ (funext fun ⟨seed, z, s⟩ => ?_)
  unfold Play.partAfter
  rcases x with p | p
  all_goals
    refine congrArg _ (funext fun ⟨mac', s⟩ => ?_)
    dsimp only [Play.real, Inputs.unpad, Run.inputs]
    by_cases hm : mac = mac'
    · rw [if_pos hm]
      simp only [hm, true_and]
      split
      · rename_i P h; split at h
        · rename_i ht; obtain rfl := Option.some.inj h; rw [if_pos ht]; rfl
        · cases h
      · rename_i h; split at h
        · cases h
        · rename_i ht; rw [if_neg ht]
    · rw [if_neg hm, if_neg fun h => hm h.1]
/-- The taking of a part, once the padded part `x`, what its MAC reads (`w`) and whether the dealer gave it (`giv`) are fixed. -/
def partCore (π : Play F M) (h : Hook F M W Q R σ) (c : Corruption) (I : Inputs F M) (i : ℕ) (r : Run F M) (rq : Request)
    (sd : Sid) (x : Part F M) (w : MacIn F M) (giv : Prop) (mac : B32) (z : RState F M) (s : σ) :
    Prog Q R (Option (Option (Body F) × Bool) × (RState F M × σ)) := do
  let (mac', s) ← h.run (ask' (.mac (I.seedD sd).linkMac w)) s
  let z := z.slip .part (mac = mac' ∧ ¬ giv)
  match (if mac = mac' then π.plain I x else none) with
  | some P => do
    let st := { r.st with part := some P }
    let (gs, s) ← h.run (π.digests I P) s
    let r := { r with st := st, gs := some gs }
    if r.me = 0 then do
      let ((out, st), s) ← h.run (π.send I P st) s
      pure (some (some (z.seen c rq I out), false), (z.setRun i { r with st := st }, s))
    else pure (some (none, false), (z.setRun i r, s))
  | none => pure (none, (z.setRun i { r with st := { r.st with failed := true } }, s))
/-- The padded part as the signer reads it. -/
def cutPart (rq : Request) (x : Part F M) : Part F M := x.map (PartOne.restrict rq) (PartTwo.restrict rq)
/-- What the MAC on a padded part reads. -/
def partIn (x : Part F M) : MacIn F M := x.elim .one .two
/-- The honest dealer gave the padded part `x` with the MAC `mac` for the request, if the dealer is honest. -/
def GivenAt (c : Corruption) (dealt : List (Request × Sid × (PartOne F M × B32) × (PartTwo F M × B32))) (rq : Request)
    (sd : Sid) (x : Part F M) (mac : B32) : Prop :=
  ¬ c.At rq.plan.roles 0 → ∃ d ∈ dealt, d.1 = rq ∧ d.2.1 = sd ∧
    x.elim (fun p => d.2.2.1 = (p, mac)) fun p => d.2.2.2 = (p, mac)
theorem partAfter_eq (π : Play F M) (h : Hook F M W Q R σ) (A : Mat) (c : Corruption) (seed : Piece → Sid → Seed F M) (i : ℕ)
    (r : Run F M) (rq : Request) (sd : Sid) (x : Part F M) (mac : B32) (z : RState F M) (s : σ) :
    π.partAfter h A c seed i r rq sd x mac z s = partCore π h c (Run.inputs F M A r rq sd seed) i r rq sd (cutPart rq x)
      (partIn (cutPart rq x)) (GivenAt c z.dealt rq sd (cutPart rq x) mac) mac z s := by
  rcases x with p | p <;> rfl
end Real

variable (F M) in
/-- What both stages fix before the second stage runs: the hash, ExpandA, the function in place of the PRF, the corruption,
the matrix, the stock key, the named pieces and pair keys, the pieces of the honest dealer and the kernel of the hidden signing
fields. -/
structure Setup where
  (H : Bytes → Out) (E : Rho → Mat) (Fpr : PairKey → Sid → Seed F M) (c : Corruption) (a : Rho × Mat) (s : Pair)
  (named : Party → ModPair) (keys : Party → PairKey) (pc : Party → ModPair) (κ : FieldKernel F M)
variable (F M) in
/-- A state of the engine over a table of seeds. -/
abbrev U := (RState F M × EagerState F M) × Table F M
namespace Setup
variable [EarlyRule] (S : Setup F M) (Θ : SeedTable F M)
/-- The world. -/
abbrev W : World := EW S.H S.E
/-- A program of the world and of the engine's oracles. -/
abbrev Prog (α : Type) := Common.Prog (S.W.Q ⊕ Call F M) (Two S.W.R (Call.Reply F M)) α
/-- The hook over the table. -/
abbrev hook := hookEager S.H S.E S.Fpr S.c S.a S.s S.named S.keys S.κ Θ
/-- The operations over the computations `π`. -/
abbrev ops (π : Play F M) := Ops.play π (S.hook Θ) S.a.2 S.c S.pc
/-- The host over the computations `π`. -/
abbrev host (π : Play F M) := hostPlay S.H S.E S.Fpr S.c S.a S.s S.named S.keys π S.pc S.κ Θ
/-- The seeds that a read for a request gives. -/
abbrev seeds (rq : Request) (sd : Sid) := fetched S.c S.Fpr S.keys Θ rq sd
/-- The law of a program from a table of the engine's oracles. -/
abbrev lo {α : Type} (p : S.Prog α) (T : Table F M) := lawWith (oracles S.H S.E) p T
/-- The engine's state after a read of the seeds of a request. -/
def readZ (rq : Request) (sd : Sid) (z : RState F M) (st : EagerState F M) : RState F M :=
  (z.known S.c rq sd (S.seeds Θ rq sd)).keyCheck (st.fetch S.c Θ rq sd).hiddenKeys

omit [EarlyRule] in
theorem oracles_inr (y : Call F M) (T : Table F M) : oracles S.H S.E (.inr y) T = ro (ν F M) y T := by
  unfold oracles keeps
  rcases h : T y with _ | v
  · simp only [h]; rw [ro_none _ h]
    exact (LowerBounds.Exact.law_map _ _).trans (congrArg _ (LowerBounds.Exact.law_sample _))
  · simp only [h]; rw [ro_some _ h]; exact LowerBounds.Exact.law_pure _
theorem lo_run {α : Type} (p : Ask F M α) (st : EagerState F M) (T : Table F M) :
    S.lo ((S.hook Θ).run p st) T = (lr p T).map fun r => ((r.1, st), r.2) := by
  rw [(S.hook Θ).run_still (fun y => call (R := Two S.W.R (Call.Reply F M)) (Sum.inr y)) (fun _ _ => rfl), lo, lawWith_map,
    lawWith_via]
  simp only [lawWith_call, oracles_inr]
theorem lo_ora (y : Call F M) (st : EagerState F M) (T : Table F M) :
    S.lo ((S.hook Θ).ora (.inr y) st) T = (ro (ν F M) y T).map fun r => ((r.1, st), r.2) := by
  show S.lo ((·, st) <$> call (R := Two S.W.R (Call.Reply F M)) (Sum.inr y)) T = _
  rw [lo, lawWith_map, lawWith_call, oracles_inr]
theorem seedsZ_eq (rq : Request) (sd : Sid) (z : RState F M) (st : EagerState F M) :
    (S.hook Θ).seedsZ S.c rq sd z st = pure (S.seeds Θ rq sd, S.readZ Θ rq sd z st, st.fetch S.c Θ rq sd) :=
  seedsZ_eager ..
omit [EarlyRule] in
theorem lo_world {α : Type} (p : S.W.Prog α) (T : Table F M) :
    S.lo (p.via fun y => call (R := Two S.W.R (Call.Reply F M)) (Sum.inl y)) T = (LowerBounds.Exact.law p).map (·, T) := by
  induction p with
  | ret a => exact ((congrArg (PMF.map (·, T)) (LowerBounds.Exact.law_ret a)).trans (PMF.pure_map _ _)).symm
  | draw l k ih =>
    exact (congrArg l.bind (funext ih)).trans ((PMF.map_bind _ _ _).symm.trans (congrArg _ (LowerBounds.Exact.law_draw l k).symm))
  | ask x k _ => exact x.elim
/-- The law of a step of signing. -/
def signLaw (x : Protocol.Ask M) (p : Protocol.State M) : PMF (x.Reply × Protocol.State M) :=
  LowerBounds.Exact.law (Protocol.parties S.W S.c S.a S.s (truePiece S.c S.s S.named) (.inr x) p)
theorem lo_sign (x : Protocol.Ask M) (st : EagerState F M) (T : Table F M) :
    S.lo ((S.hook Θ).sign x st) T = (S.signLaw x st.proto).map fun r => ((r.1, { st with proto := r.2 }), T) := by
  show S.lo (_ <$> _) T = _
  rw [lo, lawWith_map, ← lo, lo_world, PMF.map_comp]; rfl
/-- The law of the records of a batch that joins signing, with the indices of its fresh nonces. -/
def settleLaw (seed : Piece → Sid → Seed F M) (rq : Request) (sd : Sid) (z : RState F M) (p : Protocol.State M) :
    PMF (Protocol.State M × List ℕ) :=
  (S.κ seed rq sd z p).map fun ω => ideal S.c S.a.2 (truePiece S.c S.s S.named) (seedsWith S.c rq.plan.roles sd seed ω) rq sd z p
theorem lo_settle (seed : Piece → Sid → Seed F M) (rq : Request) (sd : Sid) (z : RState F M) (st : EagerState F M)
    (T : Table F M) : S.lo ((S.hook Θ).settle seed rq sd z st) T =
      (S.settleLaw seed rq sd z st.proto).map fun r => (({ st with proto := r.1 }, r.2), T) := by
  unfold settleLaw
  rw [PMF.map_comp]; rfl
end Setup
end Nunatak.Engine.Honest
