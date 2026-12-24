import Nunatak.Engine.Proof.Toward.Stage
import Nunatak.Engine.Proof.Toward.EagerProof
/-! # What the engine toward a corrupt signer reads of the streams of the proofs

Two tables of seeds that differ only in the streams of the proofs of the seeds that `P*` lacks give the same base, the same
joining of batches to signing, and the same values of the adder. A uniform table may have these streams drawn apart. And every
step but the dealer's leaves the stored values as they are. -/
noncomputable section
namespace Nunatak.Engine
open Classical Finset Function Common Nunatak.Protocol
open scoped ENNReal

section Frame
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F : Field₂} {M : EtaMac}

/-- A seed with the streams of the proofs set to zero. -/
def Seed.core (v : Seed F M) : Seed F M := { v with proofDealer := 0, proof := 0 }
/-- Seeds of each piece with the streams of the proofs set to zero. -/
def coreOf (raw : Piece → Sid → Seed F M) : Piece → Sid → Seed F M := fun K s => (raw K s).core
/-- Two tables differ only in the streams of the proofs of the seeds that `c.party` lacks. -/
def SameOff (c : Corruption) (Θ Θ' : SeedTable F M) : Prop :=
  (∀ n, (Θ n).core = (Θ' n).core) ∧ ∀ n : Party × Sid, n.1 ≠ c.party → Θ n = Θ' n

theorem Seed.stay_core (v : Seed F M) : v.core.stay = v.stay := rfl
theorem Seed.fields_core (v : Seed F M) : v.core.fields = v.fields := rfl

variable {c : Corruption} {Fpr : PairKey → Sid → Seed F M} {keys : Party → PairKey} {Θ Θ' : SeedTable F M}
theorem SameOff.stay (h : SameOff c Θ Θ') : (fun n => (Θ n).stay) = fun n => (Θ' n).stay :=
  funext fun n => by rw [← Seed.stay_core, h.1, Seed.stay_core]
theorem SameOff.core_fetched (h : SameOff c Θ Θ') (rq : Request) (sd : Sid) :
    coreOf (fetched c Fpr keys Θ rq sd) = coreOf (fetched c Fpr keys Θ' rq sd) := by
  funext K s
  simp only [coreOf, fetched, cutAt, SeedView.of, tableView]
  split_ifs <;> first | rfl | exact h.1 _
theorem SameOff.fetched_known (h : SameOff c Θ Θ') (rq : Request) (sd : Sid) (K : Piece)
    (hK : K ≠ hiddenPiece c rq.plan.roles) : fetched c Fpr keys Θ rq sd K = fetched c Fpr keys Θ' rq sd K := by
  have hp : rq.plan.roles (lacking K) ≠ c.party := fun e => hK (by
    simp only [hiddenPiece, Corruption.role, ← e, Equiv.symm_apply_apply, lackedBy, lacking, Fin.rev_rev])
  funext s
  simp only [fetched, cutAt, SeedView.of, tableView]
  split_ifs <;> first | rfl | exact h.2 _ hp

/-- The records from the seeds read their signing fields at the name alone. -/
theorem ideal_congr (A : Mat) (piece : Party → ModPair) {seedP seedP' : Piece → Sid → Seed F M} (rq : Request) (sd : Sid)
    (z : RState F M) (st : Protocol.State M) (h : ∀ K, (seedP K sd).fields = (seedP' K sd).fields) :
    ideal c A piece seedP rq sd z st = ideal c A piece seedP' rq sd z st := by
  have e (seedP : Piece → Sid → Seed F M) : ideal c A piece seedP rq sd z st =
      ideal c A piece (fun K _ => (Classical.arbitrary (Seed F M)).withFields (seedP K sd).fields) rq sd z st := rfl
  rw [e seedP, e seedP']
  simp only [h]

variable (A : Mat) (rq : Request) (sd : Sid) (raw : Piece → Sid → Seed F M)
theorem viewOf_core (i : Signer) (key : ModPair) : viewOf A rq sd (coreOf raw) i key = viewOf A rq sd raw i key := rfl
theorem dealtHalves_core : dealtHalves A rq sd (coreOf raw 0) (coreOf raw 1) = dealtHalves A rq sd (raw 0) (raw 1) := by
  funext side; cases side <;> rfl
theorem localWith_core (h : Dealt) (j : Signer) :
    Facts.localWith A rq sd (coreOf raw 0) (coreOf raw 1) h j = Facts.localWith A rq sd (raw 0) (raw 1) h j := by
  funext side; cases side <;> rfl
theorem dealerTabs_core (h : Dealt) (i : Signer) : dealerTabs A rq sd (coreOf raw) h i = dealerTabs A rq sd raw h i := by
  simp only [dealerTabs, localWith_core]
theorem rawOwn_core (me : Signer) : rawOwn A rq sd (coreOf raw) me = rawOwn A rq sd raw me := by
  simp only [rawOwn, ownTabs, localWith_core, dealtHalves_core]
theorem halfOf_core (me : Signer) (g : ℕ → Vec 5 (ZMod 8)) (mine theirs : List (Opening .commit)) (o : ℕ) :
    halfOf A rq sd (coreOf raw) me g mine theirs o = halfOf A rq sd raw me g mine theirs o := rfl

variable [EarlyRule] (H : Bytes → Out) (E : Rho → Mat) (a : Rho × Mat) (s : Pair) (named : Party → ModPair)
  {κ : FieldKernel F M}
theorem SameOff.settleAt (h : SameOff c Θ Θ') (hκ : κ.Reads c) :
    settleAt H E Fpr c a s named keys κ Θ = settleAt H E Fpr c a s named keys κ Θ' := by
  funext rq sd z st
  have hf (K : Piece) (s' : Sid) : (fetched c Fpr keys Θ rq sd K s').fields = (fetched c Fpr keys Θ' rq sd K s').fields := by
    rw [← Seed.fields_core, ← Seed.fields_core (fetched c Fpr keys Θ' rq sd K s')]
    exact congrArg Seed.fields (congrFun (congrFun (h.core_fetched rq sd) K) s')
  simp only [Engine.settleAt, Hook.eager]
  rw [hκ _ (fetched c Fpr keys Θ' rq sd) rq sd z z st.proto (fun s' _ => hf _ s') (fun _ => h.fetched_known rq sd) rfl]
  refine bind_congr fun ω => ?_
  rw [ideal_congr (seedP' := seedsWith c rq.plan.roles sd (fetched c Fpr keys Θ' rq sd) ω)]
  intro K
  simp only [seedsWith]
  split_ifs
  · simp only [Seed.withFields, Seed.fields]
  · exact hf K sd
theorem SameOff.baseStay (h : SameOff c Θ Θ') (hκ : κ.Reads c) (pc : Party → ModPair) :
    baseStay H E Fpr c a s named keys κ Θ pc = baseStay H E Fpr c a s named keys κ Θ' pc := by
  simp only [Engine.baseStay, hookStay, h.stay, h.settleAt H E a s named hκ]
theorem SameOff.plugSeven (h : SameOff c Θ Θ') (hκ : κ.Reads c) :
    plugSeven H E Fpr c a s named keys κ Θ = plugSeven H E Fpr c a s named keys κ Θ' := by
  have e₁ (rq sd) : viewOf a.2 rq sd (fetched c Fpr keys Θ rq sd) = viewOf a.2 rq sd (fetched c Fpr keys Θ' rq sd) := by
    funext i key; rw [← viewOf_core, h.core_fetched, viewOf_core]
  have e₂ (rq sd) : halfOf a.2 rq sd (fetched c Fpr keys Θ rq sd) = halfOf a.2 rq sd (fetched c Fpr keys Θ' rq sd) := by
    funext me g mine theirs o; rw [← halfOf_core, h.core_fetched, halfOf_core]
  simp only [Engine.plugSeven, plugSix, plugFive, h.settleAt H E a s named hκ, e₁, e₂]
/-- A read of the seeds over the base gives the hidden seeds with their secret fields zero. -/
theorem baseStay_seeds (pc : Party → ModPair) (z : RState F M) (st : EagerState F M) :
    (baseStay H E Fpr c a s named keys κ Θ pc).seeds rq sd (z, st) = pure (fetched c Fpr keys (fun n => (Θ n).stay) rq sd,
      (z.known c rq sd (fetched c Fpr keys (fun n => (Θ n).stay) rq sd)).keyCheck
        (st.fetch c (fun n => (Θ n).stay) rq sd).hiddenKeys, st.fetch c (fun n => (Θ n).stay) rq sd) :=
  Hook.seedsZ_table (hookStay H E Fpr c a s named keys κ Θ) (fun _ _ _ _ => rfl) (fun _ => rfl) rq sd z st
end Frame

section Split
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F : Field₂} {M : EtaMac} (c : Corruption)
/-- A uniform table may have one field of the seeds that `c.party` lacks drawn apart, by name. -/
theorem mean_table_split {V : Type} [Fintype V] [Nonempty V] (get : Seed F M → V) (set : Seed F M → V → Seed F M)
    (h₁ : ∀ v x, get (set v x) = x) (h₂ : ∀ v x, set (set v x) (get v) = v) (G : SeedTable F M → ℝ≥0∞) :
    mean (unif (SeedTable F M)) G = mean (unif (SeedTable F M)) fun Θ => mean (unif (Sid → V)) fun T =>
      G fun n => if n.1 = c.party then set (Θ n) (T n.2) else Θ n := by
  let f : SeedTable F M × (Sid → V) → SeedTable F M × (Sid → V) := fun x =>
    (fun n => if n.1 = c.party then set (x.1 n) (x.2 n.2) else x.1 n, fun sd => get (x.1 (c.party, sd)))
  have hf : ∀ x, f (f x) = x := by
    rintro ⟨Θ, T⟩
    refine Prod.ext (funext fun n => ?_) (funext fun sd => ?_)
    · obtain ⟨p, sd⟩ := n
      by_cases e : p = c.party
      · subst e; simp only [f, if_true, h₂]
      · simp only [f, e, if_false]
    · simp only [f, if_true, h₁]
  have := mean_unif_equiv (⟨f, f, hf, hf⟩ : _ ≃ _) fun x => G x.1
  rw [mean_unif_prod, mean_unif_prod] at this
  simp only [mean_const] at this
  exact this.symm
end Split

section Frozen
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F : Field₂} {M : EtaMac} {W : World} {Q : Type} {R : Q → Type} {σ : Type} (X : Plug F M Q R σ) (A : Mat)
  (base : Ops F M W Q R σ) (c : Corruption) (pc : Party → ModPair)
/-- The operations toward a corrupt signer with the stored values fixed, for every step but the dealer's. -/
def Ops.frozen (G : Store F M) : Ops F M W Q R σ :=
  { base with
    part := fun i r rq sd x mac u =>
      if BothHonest c r.plan.roles then base.part i r rq sd x mac u else stagePart X A base c i r rq sd x mac u.1 u.2 G
    take := fun i r b u => if BothHonest c r.plan.roles then base.take i r b u else stageTake X A base c i r b u.1 u.2 G }
/-- The call is the dealer's step. -/
def IsDeal : (W.Q ⊕ Call F M) ⊕ RAsk F M → Prop
  | .inr (.deal ..) => True
  | _ => False
/-- Every step but the dealer's runs with the stored values fixed. -/
theorem engineWith_stage_frozen (x : (W.Q ⊕ Call F M) ⊕ RAsk F M) (hx : ¬ IsDeal x) (z : RState F M) (s : σ) (G : Store F M) :
    engineWith c (Ops.stage X A base c pc) x (z, s, G) = beside G <$> engineWith c (Ops.frozen X A base c G) x (z, s) := by
  rcases x with y | x
  · rfl
  cases x with
  | deal rq t₁ t₂ => exact absurd trivial hx
  | sign x => cases x <;> first | rfl | (simp only [engineWith, Ops.stage, Functor.map_map]; rfl)
  | start plan => simp only [engineWith, apply_ite (beside G <$> ·), map_bind, map_pure]; rfl
  | join plan n₁ =>
    simp only [engineWith, Ops.stage, apply_ite (beside G <$> ·), map_bind, map_pure, bind_map_left]; rfl
  | adopt i n₂ =>
    simp only [engineWith]
    rcases z.runs[i]? with _ | r
    · rfl
    · simp only [Ops.stage, apply_ite (beside G <$> ·), map_bind, map_pure, bind_map_left]; rfl
  | part i x mac =>
    simp only [engineWith]
    rcases z.runs[i]? with _ | r
    · rfl
    dsimp only
    rcases r.request with _ | rq <;> rcases r.sid with _ | sd <;> first | rfl | (dsimp only; split_ifs <;> rfl)
  | body i b =>
    simp only [engineWith]
    rcases z.runs[i]? with _ | r
    · rfl
    dsimp only
    rcases r.request with _ | rq <;> first | rfl | (dsimp only; split_ifs <;> rfl)
  | relay i =>
    simp only [engineWith]
    rcases z.runs[i]? with _ | r
    · rfl
    dsimp only
    rcases r.request with _ | rq <;> rcases r.sid with _ | sd <;> try rfl
    dsimp only
    rw [apply_ite (beside G <$> ·)]
    congr 1
    rcases z.runs.find? _ with _ | r'
    · rfl
    dsimp only
    rcases r'.st.mine[r.st.theirs.length]? with _ | b
    · rfl
    dsimp only
    split_ifs <;> rfl
  | spoil i =>
    simp only [engineWith]
    rcases z.runs[i]? with _ | r
    · rfl
    dsimp only
    split_ifs <;> rfl
  | view i => rfl
  | onlineKey i =>
    simp only [engineWith]
    rcases z.runs[i]? with _ | r
    · rfl
    dsimp only
    rcases r.request with _ | rq <;> rcases r.sid with _ | sd <;> try rfl
    simp only [Ops.stage, map_bind, map_pure, bind_map_left]; rfl
end Frozen
end Nunatak.Engine
