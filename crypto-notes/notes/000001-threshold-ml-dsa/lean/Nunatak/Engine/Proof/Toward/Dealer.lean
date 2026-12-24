import Nunatak.Engine.Proof.Toward.Frame
import Nunatak.Engine.Proof.Hosts.Tools
import Nunatak.Engine.Proof.Facts.Sizes
import Nunatak.Engine.Proof.Facts.Lanes
import Nunatak.Engine.Proof.Check.Dealer
import Nunatak.Engine.Proof.Check.HidesTop
/-! # The dealer's proof toward a corrupt signer can be simulated

The stream of the dealer's proof in the hidden seed of a name is read at the dealer's first answer under that name alone. So it
is a fresh uniform stream there, and over a fresh stream the dealer's proof has the law of its simulator. -/
noncomputable section
namespace Nunatak.Engine
open Classical Finset Function Common Nunatak.Protocol Nunatak.Engine.Hosts
open scoped ENNReal

theorem same_bind_of_leaves {Q α β : Type} {R : Q → Type} {P : α → Prop} {p : Prog Q R α} {f f' : α → Prog Q R β}
    (hp : Leaves P p) (e : ∀ a, P a → (f a).Same (f' a)) : (p >>= f).Same (p >>= f') := fun σ h s => by
  rw [lawWith_seq, lawWith_seq]
  exact bind_congr_support _ fun r hr => e r.1 (lawWith_leaves hp s r hr) σ h r.2
theorem same_of_map {Q α β γ : Type} {R : Q → Type} {l : PMF α} {l' : PMF β} {f : α → γ} {f' : β → γ}
    (e : l.map f = l'.map f') :
    (sample l >>= fun a => (pure (f a) : Prog Q R γ)).Same (sample l' >>= fun b => pure (f' b)) :=
  (Prog.Same.sample_map l f pure).symm.trans (e ▸ Prog.Same.sample_map l' f' pure)
/-- One entry of a uniform vector is uniform. -/
theorem unif_map_apply {ι V : Type} [Fintype ι] [DecidableEq ι] [Fintype V] [Nonempty V] (n : ι) :
    (unif (ι → V)).map (· n) = unif V :=
  ext_mean fun g => by rw [mean_map, mean_unif_update n]; simp

section Tables
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F : Field₂} {M : EtaMac} (A : Mat) (rq : Request) (sd : Sid) (seed raw : Piece → Sid → Seed F M)
theorem dealerTabs_zero (h : Dealt) : dealerTabs A rq sd raw h 0 =
    batchTables rq fun side k c => Adder.dealerRel₁ side.shape (Facts.localWith A rq sd (raw 0) (raw 1) h 0 side k c) := by
  simp only [dealerTabs, if_true]
theorem dealerTabs_one (h : Dealt) : dealerTabs A rq sd raw h 1 =
    batchTables rq fun side k c => Adder.dealerRel₂ side.shape (Facts.localWith A rq sd (raw 0) (raw 1) h 1 side k c) := by
  simp only [dealerTabs, one_ne_zero, if_false]
/-- The first signer's local values read seed `A` alone. -/
theorem localWith_zero (sA sB sB' : Sid → Seed F M) (h h' : Dealt) :
    Facts.localWith A rq sd sA sB h 0 = Facts.localWith A rq sd sA sB' h' 0 := by
  funext side k c; cases side <;> simp only [Facts.localWith, localOf, dealerCoord, if_true]
/-- The second signer's local values read seed `B` and the dealt halves alone. -/
theorem localWith_one (sA sA' sB : Sid → Seed F M) (h : Dealt) :
    Facts.localWith A rq sd sA sB h 1 = Facts.localWith A rq sd sA' sB h 1 := by
  funext side k c; cases side <;> simp only [Facts.localWith, localOf, dealerCoord, one_ne_zero, if_false]
theorem dealerTabs_shape (h : Dealt) (i : Signer) :
    (dealerTabs A rq sd raw h i).1 = Facts.laneShape rq.plan.fresh rq.plan.attempts.length Facts.dealerShape := by
  have hs := Facts.sizes.1 (Facts.localWith A rq sd (raw 0) (raw 1) h i) 0 (fun _ _ _ _ => 0) (fun _ _ _ _ => 0) fun _ _ _ _ => 0
  match i with
  | 0 => rw [dealerTabs_zero]; exact Facts.lanes.1 rq _ _ hs.1
  | 1 => rw [dealerTabs_one]; exact Facts.lanes.1 rq _ _ hs.2.1
theorem dealer_slots (hok : rq.plan.Ok) (h : Dealt) (i : Signer) : (dealerTabs A rq sd raw h i).1.sum ≤ Facts.maxSlots := by
  rw [dealerTabs_shape]; exact (Facts.sizes.2.1 _ _ hok.1 hok.2.2.1).1
/-- The honest dealer's relations hold on the tables from the seeds and its dealt halves. -/
theorem dealer_holds (hT : Facts.SameTables) (hD : Facts.DealerHolds) (h : Dealt) :
    Facts.HoldsOn (dealerTabs A rq sd raw h 0) (dealerTabs A rq sd raw (dealtHalves A rq sd (raw 0) (raw 1)) 1) := by
  rw [dealerTabs_zero, dealerTabs_one, localWith_zero A rq sd (raw 0) (raw 1) (raw 1) h (dealtHalves A rq sd (raw 0) (raw 1))]
  have := hD F M A rq sd (raw 0) (raw 1)
  rwa [Facts.lanes.2.2.2 rq _ (fun side k c => Adder.dealerRel₁ side.shape
      (Facts.localWith A rq sd (raw 0) (raw 1) (dealtHalves A rq sd (raw 0) (raw 1)) 0 side k c))
      fun side k hk => funext fun c => by rw [hT.2.1 F M A rq sd _ _ 0 side k c hk],
    Facts.lanes.2.2.2 rq (fun side k c => Adder.dealerRel₂ side.shape (localAtDealer A rq sd (raw 0) (raw 1) 1 side k c))
      (fun side k c => Adder.dealerRel₂ side.shape
      (Facts.localWith A rq sd (raw 0) (raw 1) (dealtHalves A rq sd (raw 0) (raw 1)) 1 side k c))
      fun side k hk => funext fun c => by rw [hT.2.1 F M A rq sd _ _ 1 side k c hk]] at this
/-- The points of the dealer's proof are no nodes. -/
theorem coinsAt_points (gs : Fin 6 → B64) :
    Leaves (fun co => ∀ k, ¬ Check.IsNode (Check.Field.nodes F) (co.2 k)) (coinsAt A rq sd seed gs) := by
  unfold coinsAt Inputs.dealerCoins
  intro r0 r1 r2 r3 r4 r5 k
  match k with
  | 0 => exact Facts.sizes.2.2.2.2.2.1 F r1.2
  | 1 => exact Facts.sizes.2.2.2.2.2.1 F r2.2
  | 2 => exact Facts.sizes.2.2.2.2.2.1 F r3.2
  | 3 => exact Facts.sizes.2.2.2.2.2.1 F r4.2
  | 4 => exact Facts.sizes.2.2.2.2.2.1 F r5.2

/-- Toward a corrupt second signer, the dealer's proof on a fresh stream has the law of its simulator. -/
theorem proofReal_two (hT : Facts.SameTables) (hD : Facts.DealerHolds) (hok : rq.plan.Ok) (e : seed 1 = raw 1) :
    (sample (unif (Stream F)) >>= fun st => proofReal A seed raw st rq sd 1 (dealtHalves A rq sd (raw 0) (raw 1))).Same
      (proofSim A seed rq sd 1 (dealtHalves A rq sd (raw 0) (raw 1))) := by
  set h := dealtHalves A rq sd (raw 0) (raw 1)
  have e₂ : dealerTabs A rq sd seed h 1 = dealerTabs A rq sd raw h 1 := by
    rw [dealerTabs_one, dealerTabs_one, e, localWith_one A rq sd (seed 0) (raw 0)]
  have e₁ : (dealerTabs A rq sd raw h 1).1 = (dealerTabs A rq sd raw h 0).1 := by rw [dealerTabs_shape, dealerTabs_shape]
  have hs := Facts.sizes.2.2.1 _ (dealer_slots A rq sd raw hok h 0)
  have key := dealerHides F M _ hs.2.1 (hs.2.2.2.trans (by norm_num)) (fun k hk => (hs.2.2.1 k hk).trans (by norm_num))
    _ _ _ _ (dealer_holds A rq sd raw hT hD h) ((seed 1 sd).proofDealer 0) (seed 1 sd).salt sd
  unfold proofReal proofSim
  simp only [if_true, e₂, e₁]
  refine (Prog.Same.sample_comm _ _ _).trans (Prog.Same.right _ fun g0 => ?_)
  refine Prog.Same.trans (Prog.Same.of_eq ?_) ((key g0).left _)
  simp only [fsReal, bind_assoc, pure_bind]
  rfl
/-- The second verifier's pair over a uniform pad has the law of `simOne`. -/
theorem pair_two_law (pr : List ℕ) (u v l₁ l₂ : ℕ → Adder.Bit) (hm : pr.sum ≤ Facts.maxSlots) (hh : Check.Holds pr u v l₁ l₂)
    (w : ℕ → F.E) (st₁ : Stream F) (pts : Fin 5 → F.E) (hp : ∀ k, ¬ Check.IsNode (Check.Field.nodes F) (pts k)) :
    (unif (Stream F)).map (fun st => Check.Field.pair₂ F pr v l₂ w
      (fun k => Check.Field.level F pr u v l₁ l₂ w st₁ (st 0) pts k) (st 0) pts) =
    (unif F.E).map fun vh => (vh, (Check.Field.pair₁ F pr u l₁ w st₁ pts).1 * vh - (Check.Field.pair₁ F pr u l₁ w st₁ pts).2) := by
  have key := Check.hidesFromOne (Check.Field.ofBit F) (Check.Field.nodes F) (Facts.sizes.2.2.2.2.2.2 F) pr
    (Facts.sizes.2.2.1 _ hm).2.1 _ _ _ _ hh w (Check.streamOf (Facts.firstDraws F (Check.draws pr.sum) st₁)) pts hp
  have f (pv : F.E) := Facts.sizes.2.2.2.1 F pr u v l₁ l₂ w st₁ pv pts hm
  rw [(f 0).2]
  refine Eq.trans ?_ key
  rw [Check.viewOne, ← unif_map_apply (V := F.E) (0 : Fin 512), PMF.monad_map_eq_map, PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun st => ?_)
  simp only [Function.comp, Check.Field.pair₂, (f (st 0)).1]
/-- Toward a corrupt first signer, the dealer's proof on a fresh stream has the law of its simulator. -/
theorem proofReal_one (hT : Facts.SameTables) (hD : Facts.DealerHolds) (hok : rq.plan.Ok) (e : seed 0 = raw 0) (h : Dealt) :
    (sample (unif (Stream F)) >>= fun st => proofReal A seed raw st rq sd 0 h).Same (proofSim A seed rq sd 0 h) := by
  have e₂ : dealerTabs A rq sd seed h 0 = dealerTabs A rq sd raw h 0 := by
    rw [dealerTabs_zero, dealerTabs_zero, e, localWith_zero A rq sd (raw 0) (seed 1) (raw 1) h h]
  have e₁ : (dealerTabs A rq sd raw (dealtHalves A rq sd (raw 0) (raw 1)) 1).1 = (dealerTabs A rq sd raw h 0).1 := by
    rw [dealerTabs_shape, dealerTabs_shape]
  have key := pair_two_law (F := F) _ _ _ _ _ (dealer_slots A rq sd raw hok h 0) (dealer_holds A rq sd raw hT hD h)
  unfold proofReal proofSim
  simp only [zero_ne_one, if_false, e₂, e₁]
  refine (Prog.Same.sample_swap _ _ _).trans (Prog.Same.right _ fun gs => ?_)
  refine (Prog.Same.sample_comm _ _ _).trans (same_bind_of_leaves (coinsAt_points A rq sd seed gs) fun co hco => ?_)
  have k₂ := congrArg (PMF.map fun x => ((0 : Fin 5 → LevelVals F), gs, co.2 4, x)) (key co.1 (seed 0 sd).proofDealer co.2 hco)
  rw [PMF.map_comp, PMF.map_comp] at k₂
  exact same_of_map k₂
end Tables

section Hop
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F : Field₂} {M : EtaMac} {W : World} {Q : Type} {R : Q → Type} {σ : Type}
/-- The plug-ins `X` with the dealer's proof from the whole seeds `raw` and the streams `T`, by name. -/
def Plug.withProof (X : Plug F M Q R σ) (A : Mat) (raw : Request → Sid → Piece → Sid → Seed F M) (T : Sid → Stream F) :
    Plug F M Q R σ :=
  { X with dealerProof := fun seed rq sd i h => proofReal A seed (raw rq sd) (T sd) rq sd i h }
/-- The dealer's first answer with its proof on a fresh value, when the proof on a fresh value has the law of the plug-in's. -/
theorem dealFirst_same {V : Type} (X : Plug F M Q R σ) (A : Mat) (c : Corruption) (pc : Party → ModPair) (rq : Request)
    (sd : Sid) (seed : Piece → Sid → Seed F M) (l : PMF V)
    (dp : V → (Piece → Sid → Seed F M) → Request → Sid → Signer → Dealt →
      Ask F M ((Fin 5 → LevelVals F) × (Fin 6 → B64) × F.E × FinalPair F))
    (vw : Signer → ModPair → Dealt × Laws.Tags M) (hv : ∀ i key, X.view rq sd i key = pure (vw i key))
    (h₁ : c.At rq.plan.roles 1 → (sample l >>= fun v => dp v seed rq sd 0 (vw 0 (keyPieceAt pc rq.plan.roles 0)).1).Same
      (X.dealerProof seed rq sd 0 (vw 0 (keyPieceAt pc rq.plan.roles 0)).1))
    (h₂ : c.At rq.plan.roles 2 → (sample l >>= fun v => dp v seed rq sd 1 (vw 1 (keyPieceAt pc rq.plan.roles 1)).1).Same
      (X.dealerProof seed rq sd 1 (vw 1 (keyPieceAt pc rq.plan.roles 1)).1)) :
    (sample l >>= fun v => Plug.dealFirst { X with dealerProof := dp v } A c pc rq sd seed).Same
      (X.dealFirst A c pc rq sd seed) := by
  unfold Plug.dealFirst
  split_ifs with c₁ c₂
  · have key := (h₁ c₁).via X.ora
    rw [via_bind, via_sample] at key
    unfold Plug.dealOne Plug.run
    simp only [hv, pure_bind]
    rw [← bind_assoc]
    exact key.left _
  · have key := (h₂ c₂).via X.ora
    rw [via_bind, via_sample] at key
    unfold Plug.dealTwo Plug.run
    simp only [hv, pure_bind]
    rw [← bind_assoc]
    exact key.left _
  · exact Prog.Same.sample_const l (X.dealNone A rq sd seed)

theorem IsDeal.eq {x : (W.Q ⊕ Call F M) ⊕ RAsk F M} (h : IsDeal x) : ∃ rq t₁ t₂, x = .inr (.deal rq t₁ t₂) := by
  rcases x with y | x
  · exact h.elim
  cases x <;> first | exact h.elim | exact ⟨_, _, _, rfl⟩
theorem engineWith_stage_deal (X : Plug F M Q R σ) (A : Mat) (base : Ops F M W Q R σ) (c : Corruption) (pc : Party → ModPair)
    (rq : Request) (t₁ t₂ : B32) (z : RState F M) (s : σ) (G : Store F M) :
    engineWith c (Ops.stage X A base c pc) (.inr (.deal rq t₁ t₂)) (z, s, G) =
      if ¬ c.At rq.plan.roles 0 ∧ rq.plan.Ok then stageDeal X A base c pc rq t₁ t₂ z s G else pure (none, (z, s, G)) := rfl
/-- A name with stored values keeps them. -/
theorem stage_stored (X : Plug F M Q R σ) (A : Mat) (base : Ops F M W Q R σ) (c : Corruption) (pc : Party → ModPair)
    (x : (W.Q ⊕ Call F M) ⊕ RAsk F M) (z : RState F M) (s : σ) (G : Store F M) (n : Sid) (S : Stored F M) (hn : G n = some S) :
    Leaves (fun r => r.2.2.2 n = some S) (engineWith c (Ops.stage X A base c pc) x (z, s, G)) := by
  by_cases hx : IsDeal x
  · obtain ⟨rq, t₁, t₂, rfl⟩ := hx.eq
    rw [engineWith_stage_deal]
    split_ifs
    · refine leaves_bind_all _ fun y => leaves_bind_all _ fun y' => ?_
      obtain ⟨sd, s⟩ := y
      obtain ⟨seed, z, s⟩ := y'
      dsimp only
      split_ifs
      · rcases hG : G sd with _ | S'
        · refine leaves_bind_all _ fun S' => leaves_pure ?_
          have : n ≠ sd := fun e => by rw [e, hG] at hn; exact Option.some_ne_none _ hn.symm
          simp only [update_of_ne this, hn]
        · exact leaves_pure hn
      · exact leaves_pure hn
    · exact leaves_pure hn
  · rw [engineWith_stage_frozen _ _ _ _ _ x hx]
    exact leaves_map _ (leaves_true (fun _ => hn) _)
/-- A table of values that the dealer's proof alone reads, by name, is a fresh value at the first answer under each name. -/
theorem stage_readOnce {V τ α : Type} [Fintype V] [Nonempty V] (g : (y : Q) → τ → PMF (R y × τ)) (X : Plug F M Q R σ) (A : Mat)
    (base : Ops F M W Q R σ) (c : Corruption) (pc : Party → ModPair)
    (dp : V → (Piece → Sid → Seed F M) → Request → Sid → Signer → Dealt →
      Ask F M ((Fin 5 → LevelVals F) × (Fin 6 → B64) × F.E × FinalPair F))
    (sv : Request → Sid → Piece → Sid → Seed F M) (hs : ∀ rq sd z s, ∃ u, base.seeds rq sd (z, s) = pure (sv rq sd, u))
    (hd : ∀ rq sd, rq.plan.Ok → (sample (unif V) >>= fun v =>
      Plug.dealFirst { X with dealerProof := dp v } A c pc rq sd (sv rq sd)).Same (X.dealFirst A c pc rq sd (sv rq sd)))
    (p : Prog (FCall W F M) (FReply W F M) α) (u : (RState F M × σ × Store F M) × τ)
    (f : α × (RState F M × σ × Store F M) × τ → ℝ≥0∞) :
    (mean (unif (Sid → V)) fun T => mean (lawWith (under g (engineWith c
      (Ops.stage { X with dealerProof := fun seed rq sd => dp (T sd) seed rq sd } A base c pc))) p u) f) =
      mean (lawWith (under g (engineWith c (Ops.stage X A base c pc))) p u) f := by
  have other (T : Sid → V) (x : FCall W F M) (hx : ¬ IsDeal x) (u) :
      under g (engineWith c (Ops.stage { X with dealerProof := fun seed rq sd => dp (T sd) seed rq sd } A base c pc)) x u =
        under g (engineWith c (Ops.stage X A base c pc)) x u := by
    obtain ⟨⟨z, st, G⟩, Tb⟩ := u
    simp only [under, engineWith_stage_frozen _ _ _ _ _ x hx]
    rfl
  have first (T : Sid → V) (rq : Request) (sd : Sid) (seed : Piece → Sid → Seed F M) :
      Plug.dealFirst { X with dealerProof := fun seed rq sd => dp (T sd) seed rq sd } A c pc rq sd seed =
        Plug.dealFirst { X with dealerProof := dp (T sd) } A c pc rq sd seed := rfl
  refine readOnce (fun T => under g (engineWith c
      (Ops.stage { X with dealerProof := fun seed rq sd => dp (T sd) seed rq sd } A base c pc)))
    (under g (engineWith c (Ops.stage X A base c pc))) (fun u n => u.1.2.2 n ≠ none) ?_ ?_ ?_ p u f
  · intro T T' x u hTT
    by_cases hx : IsDeal x
    · obtain ⟨⟨z, st, G⟩, Tb⟩ := u
      obtain ⟨rq, t₁, t₂, rfl⟩ := hx.eq
      simp only [under, engineWith_stage_deal]
      congr 2
      split_ifs
      · refine bind_congr fun y => bind_congr fun y' => ?_
        obtain ⟨sd, s⟩ := y
        obtain ⟨seed, z, s⟩ := y'
        dsimp only
        split_ifs
        · rcases hG : G sd with _ | S
          · have : T sd = T' sd := hTT sd (by simpa using hG)
            simp only [first, this]
          · rfl
        · rfl
      · rfl
    · rw [other T x hx, other T' x hx]
  · intro T x u r hr n hn
    obtain ⟨S, hS⟩ := Option.ne_none_iff_exists'.1 hn
    have := mem_under_of_leaves (P := fun _ r => r.2.2.2 n = some S) _ _ x _ (stage_stored _ A base c pc x _ _ _ n S hS) r hr
    exact Option.ne_none_iff_exists'.2 ⟨S, this⟩
  · intro x u Φ hΦ
    by_cases hx : IsDeal x
    · obtain ⟨⟨z, st, G⟩, Tb⟩ := u
      obtain ⟨rq, t₁, t₂, rfl⟩ := hx.eq
      simp only [under, mean_map, engineWith_stage_deal]
      split_ifs with hok
      · simp only [stageDeal, mean_lawWith_seq]
        rw [mean_comm]
        refine congrArg _ (funext fun y => ?_)
        obtain ⟨⟨sd, s⟩, t⟩ := y
        obtain ⟨⟨z', s'⟩, e⟩ := hs rq sd (z.named rq sd) s
        simp only [e, lawWith_pure, mean_pure]
        split_ifs
        · rcases hG : G sd with _ | S
          · simp only [mean_lawWith_seq, lawWith_pure, mean_pure, first]
            rw [mean_unif_update sd, ← hd rq sd hok.2, mean_lawWith_sample_seq]
            refine congrArg _ (funext fun v => ?_)
            rw [← mean_comm]
            refine congrArg _ (funext fun T => ?_)
            rw [update_self]
            refine congrArg _ (funext fun r => hΦ _ _ _ fun n hn => update_of_ne (fun e => hn ?_) _ _)
            subst e; simp
          · simp only [lawWith_pure, mean_pure]
        · simp only [lawWith_pure, mean_pure]
      · simp only [lawWith_pure, mean_pure]
    · simp only [other _ x hx]
      exact mean_comm _ _ _

variable [EarlyRule] (H : Bytes → Out) (E : Rho → Mat) (Fpr : PairKey → Sid → Seed F M) (c : Corruption) (a : Rho × Mat)
  (s : Pair) (named : Party → ModPair) (keys : Party → PairKey) (κ : FieldKernel F M) (Θ : SeedTable F M) (pc : Party → ModPair)
/-- The seeds that the corrupt party holds are the same with the secret fields of the hidden seeds zero. -/
theorem fetched_stay_known (rq : Request) (sd : Sid) (K : Piece) (r : Role) (hc : c.At rq.plan.roles r) (hK : lacking K ≠ r) :
    fetched c Fpr keys (fun n => (Θ n).stay) rq sd K = fetched c Fpr keys Θ rq sd K := by
  have hp : ¬ hiddenKey c (rq.plan.roles (lacking K)) := fun e => hK (by
    rw [← hc.2, Corruption.role, ← e hc.1, Equiv.symm_apply_apply])
  funext s'
  simp only [fetched, cutAt, SeedView.of, tableView, hp, if_false]
/-- The dealer's first answer on a fresh stream has the law of the answer with the proof simulated. -/
theorem dealFirst_fresh (hT : Facts.SameTables) (hD : Facts.DealerHolds) (rq : Request) (sd : Sid) (hok : rq.plan.Ok) :
    (sample (unif (Stream F)) >>= fun st =>
      ((plugSix H E Fpr c a s named keys κ Θ).withProof a.2 (fetched c Fpr keys Θ) fun _ => st).dealFirst a.2 c pc rq sd
        (fetched c Fpr keys (fun n => (Θ n).stay) rq sd)).Same
      ((plugSix H E Fpr c a s named keys κ Θ).dealFirst a.2 c pc rq sd (fetched c Fpr keys (fun n => (Θ n).stay) rq sd)) := by
  refine dealFirst_same (plugSix H E Fpr c a s named keys κ Θ) a.2 c pc rq sd _ _
    (fun st seed rq sd i h => proofReal a.2 seed (fetched c Fpr keys Θ rq sd) st rq sd i h)
    (viewOf a.2 rq sd (fetched c Fpr keys Θ rq sd)) (fun _ _ => rfl) (fun h₁ => ?_) fun h₂ => ?_
  · exact proofReal_one a.2 rq sd _ _ hT hD hok (fetched_stay_known Fpr c keys Θ rq sd 0 1 h₁ (by decide)) _
  · have e : (viewOf a.2 rq sd (fetched c Fpr keys Θ rq sd) 1 (keyPieceAt pc rq.plan.roles 1)).1 =
        dealtHalves a.2 rq sd (fetched c Fpr keys Θ rq sd 0) (fetched c Fpr keys Θ rq sd 1) := by
      simp only [viewOf, if_true]
    rw [e]
    exact proofReal_two a.2 rq sd _ _ hT hD hok (fetched_stay_known Fpr c keys Θ rq sd 1 2 h₂ (by decide))

/-- The table with the streams of the dealer's proof of the seeds that `c.party` lacks set to `T`. -/
def setDealer (T : Sid → Stream F) : SeedTable F M := fun n => if n.1 = c.party then { Θ n with proofDealer := T n.2 } else Θ n
theorem sameOff_setDealer (T : Sid → Stream F) : SameOff c (setDealer c Θ T) Θ := by
  refine ⟨fun n => ?_, fun n hn => if_neg hn⟩
  simp only [setDealer]
  split_ifs <;> rfl
theorem proofReal_core (seed raw : Piece → Sid → Seed F M) (st : Stream F) (rq : Request) (sd : Sid) (i : Signer) (h : Dealt) :
    proofReal a.2 seed (coreOf raw) st rq sd i h = proofReal a.2 seed raw st rq sd i h := by
  simp only [proofReal, dealerTabs_core, dealtHalves_core]
theorem hostFive_setDealer (hκ : κ.Reads c) (T : Sid → Stream F) :
    hostFive H E Fpr c a s named keys κ pc (setDealer c Θ T) = hostStage H E c a pc (baseStay H E Fpr c a s named keys κ Θ pc)
      ((plugSix H E Fpr c a s named keys κ Θ).withProof a.2 (fetched c Fpr keys Θ) T) := by
  have h := sameOff_setDealer c Θ T
  have e₁ (rq sd) : viewOf a.2 rq sd (fetched c Fpr keys (setDealer c Θ T) rq sd) =
      viewOf a.2 rq sd (fetched c Fpr keys Θ rq sd) := by
    funext i key; rw [← viewOf_core, h.core_fetched, viewOf_core]
  have e₂ (rq sd) : halfOf a.2 rq sd (fetched c Fpr keys (setDealer c Θ T) rq sd) =
      halfOf a.2 rq sd (fetched c Fpr keys Θ rq sd) := by
    funext me g mine theirs o; rw [← halfOf_core, h.core_fetched, halfOf_core]
  have e₃ (rq sd) : rawOwn a.2 rq sd (fetched c Fpr keys (setDealer c Θ T) rq sd) =
      rawOwn a.2 rq sd (fetched c Fpr keys Θ rq sd) := by
    funext me; rw [← rawOwn_core, h.core_fetched, rawOwn_core]
  have e₄ (seed st rq sd) : proofReal a.2 seed (fetched c Fpr keys (setDealer c Θ T) rq sd) st rq sd =
      proofReal a.2 seed (fetched c Fpr keys Θ rq sd) st rq sd := by
    funext i d; rw [← proofReal_core, h.core_fetched, proofReal_core]
  have e₅ (sd) : (setDealer c Θ T (c.party, sd)).proofDealer = T sd := by simp only [setDealer, if_true]
  have e₆ (sd) : (setDealer c Θ T (c.party, sd)).proof = (Θ (c.party, sd)).proof := by simp only [setDealer, if_true]
  simp only [hostFive, h.baseStay H E a s named hκ, Plug.withProof, plugSix, plugFive, h.settleAt H E a s named hκ, e₁, e₂,
    e₃, e₄, e₅, e₆]
end Hop

set_option synthInstance.maxHeartbeats 1000000 in
set_option synthInstance.maxSize 100000 in
theorem dealerProofHop_of (hT : Facts.SameTables) (hD : Facts.DealerHolds) : DealerProofHop := by
  intro _ H E F M Fpr c a s named keys κ hκ pc α p f _
  rw [mean_table_split c Seed.proofDealer (fun v x => { v with proofDealer := x }) (fun _ _ => rfl) (fun _ _ => rfl)]
  refine congrArg _ (funext fun Θ => ?_)
  have e (T : Sid → Stream F) := hostFive_setDealer H E Fpr c a s named keys κ Θ pc hκ T
  unfold setDealer at e
  simp only [e]
  exact stage_readOnce (oracles H E) (plugSix H E Fpr c a s named keys κ Θ) a.2 (baseStay H E Fpr c a s named keys κ Θ pc) c pc
    (fun st seed rq sd i h => proofReal a.2 seed (fetched c Fpr keys Θ rq sd) st rq sd i h)
    (fun rq sd => fetched c Fpr keys (fun n => (Θ n).stay) rq sd) (fun rq sd z st => ⟨_, baseStay_seeds rq sd H E a s named pc z st⟩)
    (dealFirst_fresh H E Fpr c a s named keys κ Θ pc hT hD) p startStage _
end Nunatak.Engine
