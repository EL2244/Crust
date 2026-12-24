import Nunatak.Engine.Proof.Toward.InOrder
import Nunatak.Engine.Proof.Tools.Defer
import Nunatak.Engine.Proof.Facts.Holds
/-! # The honest signer's proof toward a corrupt signer can be simulated

The engine asks the box for the dealer's pair of the honest signer's proof and for that signer's levels. On live runs its calls
are in order, so the guard of the box changes nothing, and behind the guard the answers from a uniform table of streams have the
law of the simulated answers. -/
noncomputable section
namespace Nunatak.Engine.Toward
open Classical Finset Function Common Nunatak.Protocol Nunatak.Engine.Hosts Inputs
open scoped ENNReal

section Generic
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F : Field₂} {M : EtaMac} {W : World} {σ τ : Type}
theorem addsSlips_via {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {o : Ops F M W Q R σ} (h : o.AddsSlips)
    (k : (x : Q) → Prog Q' R' (R x)) : (o.via k).AddsSlips :=
  ⟨fun y z s => leaves_via (h.ora y z s) k, fun rq sd z s => leaves_via (h.seeds rq sd z s) k,
    fun rq t₁ t₂ z s => leaves_via (h.deal rq t₁ t₂ z s) k, fun i r rq sd x mac z s => leaves_via (h.part i r rq sd x mac z s) k,
    fun i r b z s => leaves_via (h.take i r b z s) k⟩
theorem keepsGood_via {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {o : Ops F M W Q R σ} {c : Corruption} (h : o.KeepsGood c)
    (k : (x : Q) → Prog Q' R' (R x)) : (o.via k).KeepsGood c :=
  ⟨fun y z s a => leaves_via (h.ora y z s a) k, fun rq sd z s => leaves_via (h.seeds rq sd z s) k,
    fun rq t₁ t₂ z s a => leaves_via (h.deal rq t₁ t₂ z s a) k,
    fun i r rq sd x mac z s a₁ a₂ a₃ a₄ a₅ a₆ => leaves_via (h.part i r rq sd x mac z s a₁ a₂ a₃ a₄ a₅ a₆) k,
    fun i r b z s a₁ a₂ a₃ => leaves_via (h.take i r b z s a₁ a₂ a₃) k⟩
/-- The plug-ins `X` with the honest signer's proof answered by `k`. -/
def withBox (X : Plug F M (W.Q ⊕ Call F M) (Two W.R (Call.Reply F M)) σ)
    (k : (b : BoxCall F) → Prog (W.Q ⊕ Call F M) (Two W.R (Call.Reply F M)) b.Reply) :
    Plug F M (W.Q ⊕ Call F M) (Two W.R (Call.Reply F M)) σ :=
  { X with pair := fun rq sd me w pts => k (.pair rq sd me w pts), level := fun rq sd me a => k (.level rq sd me a) }
/-- The calls of the box answered by `k`, and the others passed on. -/
def down (k : (b : BoxCall F) → Prog (W.Q ⊕ Call F M) (Two W.R (Call.Reply F M)) b.Reply) :
    (y : QB W F M) → Prog (W.Q ⊕ Call F M) (Two W.R (Call.Reply F M)) (RB W F M y)
  | .inl y => call y
  | .inr b => k b
variable (k : (b : BoxCall F) → Prog (W.Q ⊕ Call F M) (Two W.R (Call.Reply F M)) b.Reply)
theorem down_up {α : Type} (p : Prog (W.Q ⊕ Call F M) (Two W.R (Call.Reply F M)) α) : (p.via up).via (down k) = p := by
  rw [via_via]
  exact (congrArg p.via (funext fun y => via_call (down k) (Sum.inl y))).trans (via_self p)
theorem boxed_down (X : Plug F M (W.Q ⊕ Call F M) (Two W.R (Call.Reply F M)) σ) : (boxed X).via (down k) = withBox X k := by
  simp only [boxed, Plug.via, withBox, down_up, via_call]
  rfl
theorem base_down (o : Ops F M W (W.Q ⊕ Call F M) (Two W.R (Call.Reply F M)) σ) : (o.via up).via (down k) = o := by
  simp only [Ops.via, down_up]

variable {own : Request → Sid → Signer → Tabs} {g₀ : (y : W.Q ⊕ Call F M) → τ → PMF (Two W.R (Call.Reply F M) y × τ)}
  {Wt : τ → F.E → Weights F → Prop} (hT : Tracks g₀ Wt) {X : Plug F M (W.Q ⊕ Call F M) (Two W.R (Call.Reply F M)) σ}
  (hora : ∀ y, X.ora y = call (R := Two W.R (Call.Reply F M)) (Sum.inr y)) (hC : Facts.Causal) {c : Corruption} {A : Mat}
  {sv raw : Request → Sid → Piece → Sid → Seed F M} {base : Ops F M W (W.Q ⊕ Call F M) (Two W.R (Call.Reply F M)) σ}
  (hB : BaseOk base sv)
  (hP : ∀ (r : Run F M) rq sd, c.At rq.plan.roles (roleOf (1 - r.me)) → Paired own X (Run.inputs F M A r rq sd (sv rq sd))
    (Run.inputs F M A r rq sd (raw rq sd)) (partOfSeeds A rq sd (raw rq sd) r.me))
  (hm : ∀ rq sd me, rq.plan.Ok → (own rq sd me).1.sum ≤ Facts.maxSlots) (hG : base.KeepsGood c) (hA : base.AddsSlips)
  (hset : Settles (W := W) c fun _ => X.settle)
include hT hora hC hB hP hm hG hA hset
/-- On live runs, the engine with the honest signer's proof answered by `k`, whose answers have the law `κ`, is the engine over the
box that answers calls in order by `κ`. -/
theorem stage_box (pc : Party → ModPair) (κ : Ker F) (hk : ∀ b t, lawWith g₀ (k b) t = (κ b).map (·, t)) {α : Type}
    (p : Prog (FCall W F M) (FReply W F M) α) (s : σ) (t : τ) (f : α × RState F M × σ × Store F M → ℝ≥0∞)
    (hf : ∀ r, ¬ r.2.1.Live → f r = 0) :
    mean (lawWith (under g₀ (engineWith c (Ops.stage (withBox X k) A base c pc))) p ((RState.init F M, s, fun _ => none), t))
      (fun r => f (r.1, r.2.1)) =
    mean (lawWith (low own g₀ (guarded own κ)) (p.serve (engineWith c (Ops.stage (boxed X) A (base.via up) c pc))
      (RState.init F M, s, fun _ => none)) (t, fun _ => none)) fun r => f r.1 := by
  set E := engineWith c (Ops.stage (boxed X) A (base.via up) c pc)
  have e₁ : under g₀ (engineWith c (Ops.stage (withBox X k) A base c pc)) = under (fun y t => lawWith g₀ (down k y) t) E := by
    funext x u
    rw [under, under, ← lawWith_via, engineWith_stage_via, boxed_down, base_down]
  have e₂ := lawWith_abs (h := low own g₀ fun _ => κ) (h' := fun y t => lawWith g₀ (down k y) t) Prod.fst (by
    rintro (y | b) ⟨t, g⟩
    · simp only [low, down, lawWith_call, PMF.map_comp]; exact PMF.map_id _
    · simp only [low, down, hk, PMF.map_comp]; rfl) (p.serve E (RState.init F M, s, fun _ => none)) (t, fun _ => none)
  have slips := engineWith_slips c _ (stage_addsSlips (boxed X) A (base.via up) c pc (addsSlips_via hA up)
    (keepsGood_via hG up).seeds)
  have good := engineWith_good c _ (stage_keepsGood (boxed X) A (base.via up) c pc (keepsGood_via hG up)
    fun seed rq sd z s a₁ a₂ a₃ a₄ a₅ => leaves_via (hset seed rq sd z s a₁ a₂ a₃ a₄ a₅) up)
  have dead (κ' : Ghost F → Ker F) (x) (u : (RState F M × σ × Store F M) × τ × Ghost F) (hu : ¬ u.1.1.Live) :
      ∀ r ∈ (under (low own g₀ κ') E x u).support, ¬ r.2.1.1.Live := fun r hr hl => hu <| by
    have := mem_under_of_leaves (P := fun _ r => u.1.1.slips <+: r.2.1.slips) _ _ x u (slips x u.1.1 u.1.2) r hr
    exact List.prefix_nil.1 (hl ▸ this)
  have e₃ := Tools.rewriteLive (under (low own g₀ fun _ => κ) E) (under (low own g₀ (guarded own κ)) E) (fun u => u.1.1.Live)
    (fun u => u.1.1.Good c ∧ Mine c A sv raw Wt u.1.1 u.1.2.2 u.2.1 u.2.2) (dead _) (dead _) (by
      rintro x ⟨⟨z, s, G⟩, t, g⟩ ⟨hz, h⟩ - r hr hl
      have hg := mem_under_of_leaves (P := fun _ r => r.2.1.Live → r.2.1.Good c) _ _ x _ (good x z (s, G) hz) r hr hl
      obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      exact ⟨hg, (wp_step hT hora hC hB hP hm hz h pc x).post _ y hy (not_not.2 hl) hg⟩) (by
      rintro x ⟨⟨z, s, G⟩, t, g⟩ ⟨hz, h⟩ - r hl
      rw [under, under, PMF.map_apply, PMF.map_apply]
      refine tsum_congr fun y => ?_
      split_ifs with e
      · exact (wp_step hT hora hC hB hP hm hz h pc x).law κ y (by subst e; exact not_not.2 hl)
      · rfl)
    p ((RState.init F M, s, fun _ => none), t, fun _ => none) ⟨RState.good_init c, fun _ _ => rfl, fun _ _ e => (nomatch e),
      fun _ _ e => (nomatch e), fun _ _ e => (nomatch e)⟩ rfl (fun r => f (r.1, r.2.1)) fun r hr => hf _ hr
  rw [e₁, mean_lawWith_serve, ← e₃, ← mean_lawWith_serve _ _ _ _ _ fun r => f r.1,
    ← mean_lawWith_serve (low own g₀ fun _ => κ) _ _ _ _ fun r => f r.1, ← e₂, mean_map]
end Generic

section Base
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F : Field₂} {M : EtaMac} {W : World} {Q : Type} {R : Q → Type} {σ : Type}
theorem closeWith_moves (settle : RState F M → σ → Prog Q R (σ × List ℕ)) (c : Corruption) (i : ℕ) (r : Run F M) (rq : Request)
    (sd : Sid) (seen g out) (st : RunState F M) (z : RState F M) (s : σ) :
    Leaves (fun q => q.2.1.runs = z.runs.set i (r.took st) ∧ q.2.1.names = z.names)
      (closeWith settle c i r rq sd seen g out st z s) := by
  unfold closeWith
  rcases out with _ | o
  · refine leaves_pure ?_
    dsimp only
    split <;> exact ⟨rfl, rfl⟩
  · dsimp only
    split_ifs
    · exact leaves_bind_all _ fun q => leaves_pure ⟨rfl, rfl⟩
    · exact leaves_pure ⟨rfl, rfl⟩
    · exact leaves_pure ⟨rfl, rfl⟩
/-- The engine over the computations of a run changes runs and names as the proof needs. -/
theorem play_baseOk (π : Play F M) (hπ : π.Decodes) (h : Hook F M W Q R σ) (A : Mat) (c : Corruption) (pc : Party → ModPair)
    (sv : Request → Sid → Piece → Sid → Seed F M) (hs : ∀ rq sd z s, Leaves (fun q => q.1 = sv rq sd) (h.seedsZ c rq sd z s)) :
    BaseOk (Ops.play π h A c pc) sv := by
  refine ⟨fun y z s => ?_, fun rq sd z s => leaves_and (hs rq sd z s) (seedsZ_frame h c rq sd z s),
    fun i r rq sd x mac z s => ?_, fun i r b z s => ?_⟩
  · refine leaves_bind_all _ fun q => ?_
    obtain ⟨a, s'⟩ := q
    refine leaves_pure ?_
    rcases y with y | y
    · exact ⟨by simp [RState.keyCheck], by simp [RState.keyCheck]⟩
    · cases y <;> refine ⟨by simp [RState.keyCheck], ?_⟩ <;> simp only [RState.keyCheck, RState.slip_names] <;>
        first | exact named_subset _ _ _ | exact List.Subset.refl _
  · refine leaves_bind_of (seedsZ_frame h c rq sd z s) fun q hq => ?_
    refine leaves_mono (Play.partAfter_leaves _ h A c (hπ.pick c r) ..) ?_
    rintro y ⟨k, r', hf, e⟩
    rw [e]
    refine ⟨by simp [RState.setRun, hq.2.1], .inr ⟨r', by simp [RState.setRun, hq.1], ?_⟩⟩
    rcases hf with rfl | ⟨P, gs, l, -, rfl⟩ <;> exact ⟨rfl, rfl⟩
  · simp only [Ops.play]
    split
    · rename_i rq sd P hrq hsd hP
      split_ifs with hg
      · refine leaves_bind_of (seedsZ_frame h c rq sd z s) fun q hq => ?_
        obtain ⟨seed, z1, s1⟩ := q
        obtain ⟨k₁, k₂, k₃, seen, g, e⟩ := Play.takeAfter_eq (π.pick c r) h A c ((π.pick c r).view seed) seed i r rq sd P b z1 s1
        dsimp only
        rw [e]
        refine leaves_bind_all _ fun q => leaves_mono (closeWith_moves ..) fun y hy => ?_
        have h₁ : z1.runs = z.runs := hq.1
        have h₂ : z1.names = z.names := hq.2.1
        exact ⟨by simp [hy.2, RState.slips₃, h₂], .inr ⟨r.took q.1.2, by simp [hy.1, RState.slips₃, h₁], rfl, rfl⟩⟩
      · exact leaves_pure ⟨List.Subset.refl _, .inl rfl⟩
    · exact leaves_pure ⟨List.Subset.refl _, .inl rfl⟩

variable (A : Mat) (rq : Request) (sd : Sid) (raw : Piece → Sid → Seed F M)
theorem rawOwn_shape (me : Signer) :
    (rawOwn A rq sd raw me).1 = Facts.laneShape rq.plan.fresh rq.plan.attempts.length Facts.signerShape :=
  Facts.lanes.1 rq _ _ (Facts.sizes.1 _ me (fun _ _ _ _ => 0) (fun _ _ _ _ => 0) fun _ _ _ _ => 0).2.2.1
theorem secondTables_shape (I : Inputs F M) (st : RunState F M) (j : Signer) :
    (I.secondTables st j).1 = Facts.laneShape I.rq.plan.fresh I.rq.plan.attempts.length Facts.signerShape :=
  Facts.lanes.1 I.rq _ _ (Facts.sizes.1 (fun _ _ _ => ⟨fun _ => 0, fun _ => 0, 0⟩) j _ _ _).2.2.2
/-- The tables that the honest signer forms of its own relations are the dealer's. -/
theorem firstTables_raw (hT : Facts.SameTables) (r : Run F M) (st : RunState F M) :
    (Run.inputs F M A r rq sd raw).firstTables (partOfSeeds A rq sd raw r.me) st = rawOwn A rq sd raw r.me := by
  have e := hT.1 F M (Run.inputs F M A r rq sd raw) (partOfSeeds A rq sd raw r.me) st (raw 0) (raw 1) (by
    show raw (pieceOf r.me) = if r.me = 0 then raw 0 else raw 1
    have two : ∀ m : Signer, m = 0 ∨ m = 1 := by decide
    rcases two r.me with h | h
    · rw [if_pos h, h]; rfl
    · rw [if_neg (by rw [h]; decide), h]; rfl)
  rw [firstTables, e]
  simp only [Run.inputs, rawOwn, ownTabs]
  generalize r.me = m
  match m with
  | 0 => rw [localWith_zero A rq sd (raw 0) (raw 1) (raw 1) _ (dealtHalves A rq sd (raw 0) (raw 1))]
  | 1 =>
    have : dealtIn (partOfSeeds A rq sd raw 1) = dealtHalves A rq sd (raw 0) (raw 1) := by
      rw [partOfSeeds, if_neg one_ne_zero]; funext s; cases s <;> rfl
    rw [this]
/-- With all halves sent and true, the honest signer's relations hold on the dealer's tables and those that it forms of the
second verifier, from seeds `sv` with the same seed `C`. -/
theorem holds_raw (sv : Piece → Sid → Seed F M) (hT : Facts.SameTables) (hC : Facts.Causal) (r : Run F M) (st : RunState F M)
    (e : sv 2 = raw 2) (hl : (halvesOf st true).length = (Run.inputs F M A r rq sd sv).total)
    (ht : TrueHalves (Run.inputs F M A r rq sd raw) (partOfSeeds A rq sd raw r.me) (halvesOf st true) (halvesOf st false)) :
    Facts.HoldsOn (rawOwn A rq sd raw r.me) ((Run.inputs F M A r rq sd sv).secondTables st r.me) := by
  have h := Facts.signerHolds F M (Run.inputs F M A r rq sd raw) (partOfSeeds A rq sd raw r.me) st fun o ho =>
    (ht o (by rw [hl]; exact ho)).trans (myHalf_congr hC _ _ _ _ o (fun k _ => by simp) fun k _ => by simp)
  rw [firstTables_raw A rq sd _ hT] at h
  rw [secondTables_congr hC (Run.inputs F M A r rq sd sv) (Run.inputs F M A r rq sd raw) st st rfl rfl rfl e rfl rfl rfl rfl]
  exact h
end Base

section Hop
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F : Field₂} {M : EtaMac} [EarlyRule] (H : Bytes → Out) (E : Rho → Mat) (Fpr : PairKey → Sid → Seed F M) (c : Corruption)
  (a : Rho × Mat) (s : Pair) (named : Party → ModPair) (keys : Party → PairKey) (κ : FieldKernel F M) (Θ : SeedTable F M)
  (pc : Party → ModPair)
theorem tracks_oracles : Tracks (W := EW H E) (oracles H E) fun (T : Table F M) s w => T (.weights s) = some w := by
  have e (q : Call F M) (T : Table F M) : oracles H E (.inr q) T = ro (ν F M) q T := by
    rcases h : T q with _ | v
    · rw [ro_none _ h]; simp only [oracles, keeps, h]
      exact (LowerBounds.Exact.law_map _ _).trans (congrArg (PMF.map _) (LowerBounds.Exact.law_sample _))
    · rw [ro_some _ h]; simp only [oracles, keeps, h]; exact LowerBounds.Exact.law_pure _
  refine ⟨?_, fun s T r hr => ?_⟩
  · rintro (y | q) T r hr s w h
    · exact y.elim
    · rw [e] at hr
      obtain ⟨h₁, h₂⟩ := mem_ro _ hr
      rw [h₁]
      by_cases hq : Call.weights s = q
      · subst hq; rw [update_self, h₂ w h]
      · rw [update_of_ne hq, h]
  · rw [e] at hr
    obtain ⟨h₁, h₂⟩ := mem_ro _ hr
    exact ⟨by rw [h₁, update_self], h₂⟩
theorem paired_seven (hT : Facts.SameTables) (hC : Facts.Causal) (r : Run F M) (rq : Request) (sd : Sid)
    (hc : c.At rq.plan.roles (roleOf (1 - r.me))) :
    Paired (fun rq sd => rawOwn a.2 rq sd (fetched c Fpr keys Θ rq sd)) (plugSeven H E Fpr c a s named keys κ Θ)
      (Run.inputs F M a.2 r rq sd (fetched c Fpr keys (fun n => (Θ n).stay) rq sd))
      (Run.inputs F M a.2 r rq sd (fetched c Fpr keys Θ rq sd)) (partOfSeeds a.2 rq sd (fetched c Fpr keys Θ rq sd) r.me) := by
  refine ⟨fun _ _ _ => rfl, fun st hl ht => ?_, fun st => (secondTables_shape _ st _).trans (rawOwn_shape ..).symm⟩
  have e := fetched_stay_known Fpr c keys Θ rq sd 2 _ hc (Fin.succ_ne_zero _).symm
  exact holds_raw a.2 rq sd _ _ hT hC r st e hl ht
theorem settles_settleAt : Settles (W := EW H E) c fun _ => settleAt H E Fpr c a s named keys κ Θ :=
  fun _ rq sd z st _ _ _ _ _ => leaves_bind_all _ fun ω => leaves_pure (by simp [ideal])
/-- The table with the streams of the signers' proofs of the seeds that `c.party` lacks set to `T`. -/
def setProof (T : Sid → Signer → Stream F) : SeedTable F M := fun n => if n.1 = c.party then { Θ n with proof := T n.2 } else Θ n
theorem hostSix_setProof (hκ : κ.Reads c) (T : Sid → Signer → Stream F) :
    hostSix H E Fpr c a s named keys κ pc (setProof c Θ T) = hostStage H E c a pc (baseStay H E Fpr c a s named keys κ Θ pc)
      (withBox (plugSeven H E Fpr c a s named keys κ Θ) fun b =>
        pure (realAns (fun rq sd => rawOwn a.2 rq sd (fetched c Fpr keys Θ rq sd)) T b)) := by
  have h : SameOff c (setProof c Θ T) Θ := by
    refine ⟨fun n => ?_, fun n hn => if_neg hn⟩
    simp only [setProof]
    split_ifs <;> rfl
  have e₃ (rq sd) : rawOwn a.2 rq sd (fetched c Fpr keys (setProof c Θ T) rq sd) =
      rawOwn a.2 rq sd (fetched c Fpr keys Θ rq sd) := by
    funext me; rw [← rawOwn_core, h.core_fetched, rawOwn_core]
  have e₅ (sd) : (setProof c Θ T (c.party, sd)).proof = T sd := by simp only [setProof, if_true]
  rw [hostSix, h.baseStay H E a s named hκ, ← h.plugSeven H E a s named hκ]
  simp only [withBox, plugSeven, plugSix, plugFive, realAns, e₃, e₅]
end Hop

set_option synthInstance.maxHeartbeats 1000000 in
set_option synthInstance.maxSize 100000 in
theorem signerProofHop_of (hT : Facts.SameTables) (hC : Facts.Causal) : SignerProofHop := by
  intro _ H E F M Fpr c a s named keys κ hκ pc α p f hf
  rw [mean_table_split c Seed.proof (fun v x => { v with proof := x }) (fun _ _ => rfl) (fun _ _ => rfl)]
  refine congrArg _ (funext fun Θ => ?_)
  have e (T : Sid → Signer → Stream F) := hostSix_setProof H E Fpr c a s named keys κ Θ pc hκ T
  unfold setProof at e
  simp only [e]
  have key (k) (κ' : Ker F) (hk) := stage_box k (tracks_oracles H E) (X := plugSeven H E Fpr c a s named keys κ Θ) (fun _ => rfl) hC
    (play_baseOk _ (honest_decodes c) (hookStay H E Fpr c a s named keys κ Θ) a.2 c pc
      (fun rq sd => fetched c Fpr keys (fun n => (Θ n).stay) rq sd) fun rq sd z st => by
        rw [Hook.seedsZ_table (hookStay H E Fpr c a s named keys κ Θ) (fun _ _ _ _ => rfl) (fun _ => rfl)]
        exact leaves_pure (by dsimp only))
    (paired_seven H E Fpr c a s named keys κ Θ hT hC)
    (fun rq sd me hok => by rw [rawOwn_shape]; exact (Facts.sizes.2.1 _ _ hok.1 hok.2.2.1).2)
    (honest_keepsGood _ a.2 c pc (settles_settleAt H E Fpr c a s named keys κ Θ)) (honest_addsSlips _ a.2 c pc)
    (settles_settleAt H E Fpr c a s named keys κ Θ) pc κ' hk p EagerState.init (fun _ => none)
    (fun r => f (r.1, r.2.2.1.proto.log, r.2.1.slips.length)) fun r hr => hf _ _ _ (List.length_pos_of_ne_nil hr)
  refine Eq.trans (congrArg _ (funext fun T => key _ (fun b => PMF.pure (realAns
    (fun rq sd => rawOwn a.2 rq sd (fetched c Fpr keys Θ rq sd)) T b)) fun b t => by rw [PMF.pure_map]; rfl)) ?_
  rw [box_law]
  refine (key (fun b => sample (simAns b)) simAns fun b t => rfl).symm
end Nunatak.Engine.Toward
