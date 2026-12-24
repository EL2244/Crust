import Nunatak.Engine.Proof.Slips.SignerDeal
import Nunatak.Engine.Proof.Check.Round
import Nunatak.Engine.Proof.Facts.Sizes
import Nunatak.Engine.Proof.Facts.Lanes
/-! # A signer's proof, round by round, on the engine's types

The claim that the check is sound round by round, for the tables, streams, weights, levels and coins of one signer's proof in
one batch. -/
noncomputable section
namespace Nunatak.Engine.Slips.Signer
open Classical Function Common Nunatak.Protocol Nunatak.Engine
open scoped ENNReal
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F : Field₂} {M : EtaMac}

theorem card_field (F : Field₂) : 2 ^ 16 < Fintype.card F.E := by
  obtain ⟨x, hx⟩ := F.spare
  have := Fintype.card_lt_of_injective_of_notMem F.nd F.nd_inj (b := x) fun ⟨i, e⟩ => hx i e.symm
  rwa [Fintype.card_fin] at this
theorem mean_eval {ι A : Type} [Fintype (ι → A)] [Fintype A] [Nonempty A] (i : ι) (f : A → ℝ≥0∞) :
    mean (unif (ι → A)) (fun g => f (g i)) = mean (unif A) f := by
  rw [mean_update i]; simp only [update_self, mean_const]
theorem mean_point (f : F.E → ℝ≥0∞) : mean (unif F.Point) (fun p => f p.1) = mean (Check.coin (Check.Field.nodes F)) f := by
  have e : (fun z => ¬ Check.IsNode (Check.Field.nodes F) z) = fun z => ∀ i, z ≠ F.nd i := funext fun z => propext
    ⟨fun h i e => h ⟨i, i.isLt, by rw [e, Check.Field.nodes, dif_pos i.isLt]⟩,
      fun h ⟨k, hk, e⟩ => h ⟨k, hk⟩ (by rw [← e, Check.Field.nodes, dif_pos hk])⟩
  rw [Check.coin, e]
  exact @mean_subtype F.E _ _ (fun z => ∀ i, z ≠ F.nd i) (inferInstanceAs (Fintype F.Point)) (inferInstanceAs (Nonempty F.Point)) f
/-- One point of uniform coins may be drawn afresh. -/
theorem mean_coins (m : Fin 5) (f : Coins F → ℝ≥0∞) :
    mean (unif (Coins F)) f = mean (unif (Coins F)) fun y => mean (unif F.Point) fun p => f (y.1, update y.2 m p) :=
  (mean_fst_invol (fun x : Coins F × F.Point => ((x.1.1, update x.1.2 m x.2), x.1.2 m)) (fun x => by simp) f).symm

/-- What a signer's proof is about: the tables of its two verifiers, its stream with the first and its value with the second. -/
structure Inst (F : Field₂) where
  (t₁ t₂ : List ℕ × (ℕ → Adder.Bit) × (ℕ → Adder.Bit)) (st₁ : Stream F) (pv : F.E)
namespace Inst
variable (J : Inst F)
/-- The tables have one shape, within the engine's sizes. -/
def Ok : Prop := J.t₁.1.sum ≤ Facts.maxSlots ∧ J.t₂.1 = J.t₁.1 ∧ J.t₁.1.length ≤ relCap
/-- The claim after the first `j` coins is false. -/
def Doomed (w : Weights F) (lv : List (LevelVals F)) (x : Coins F) (j : ℕ) : Prop :=
  Check.Doomed (Check.Field.ofBit F) (Check.Field.nodes F) J.t₁.1 J.t₁.2.1 J.t₂.2.1 J.t₁.2.2 J.t₂.2.2 (wfun w)
    (Check.Field.stream F J.st₁) J.pv (fun k => Check.Field.vals F (lv.getD k 0)) (points x) j
variable {J} (h : J.Ok)
include h
theorem rounds : type_of% (Check.roundByRound (Check.Field.ofBit F) (RingHom.injective _) (Check.Field.nodes F)
    (Facts.sizes.2.2.2.2.2.2 F) (card_field F) J.t₁.1 (Facts.sizes.2.2.1 _ h.1).2.1 J.t₁.2.1 J.t₂.2.1 J.t₁.2.2 J.t₂.2.2
    (Check.Field.stream F J.st₁) J.pv) :=
  Check.roundByRound (Check.Field.ofBit F) (RingHom.injective _) (Check.Field.nodes F)
    (Facts.sizes.2.2.2.2.2.2 F) (card_field F) J.t₁.1 (Facts.sizes.2.2.1 _ h.1).2.1 J.t₁.2.1 J.t₂.2.1 J.t₁.2.2 J.t₂.2.2
    (Check.Field.stream F J.st₁) J.pv
theorem doomed_congr (w : Weights F) {lv lv' : List (LevelVals F)} {x x' : Coins F} {j : ℕ}
    (e : ∀ k : Fin 5, k.val < j → lv.getD k 0 = lv'.getD k 0 ∧ x.2 k = x'.2 k) : J.Doomed w lv x j ↔ J.Doomed w lv' x' j :=
  (rounds h).1 _ _ _ _ _ j fun k hk => ⟨by rw [(e k hk).1], by rw [points, points, (e k hk).2]⟩
theorem doomed_weights (f : FalseRel J.t₁ J.t₂) (lv : List (LevelVals F)) (x : Coins F) :
    mean (unif (Weights F)) (fun w => ind (¬ J.Doomed w lv x 0)) ≤ 1 / Fintype.card F.E := by
  refine le_trans (le_of_eq ?_) ((rounds h).2.1 ((Facts.lanes.2.2.1 _ _).1 f) (fun k => Check.Field.vals F (lv.getD k 0)) (points x))
  rw [← mean_castLE h.2.2]
  refine congrArg _ (funext fun w => ind_congr (not_congr ?_))
  refine exists_congr fun y => and_congr_right fun _ => not_congr (Eq.congr_left ?_)
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.1 hj
  rw [wfun, Check.weights, dif_pos hj', dif_pos (hj'.trans_le h.2.2)]; rfl
theorem doomed_point (w : Weights F) (lv : List (LevelVals F)) (x : Coins F) (j : Fin 5) (d : J.Doomed w lv x j) :
    mean (unif F.Point) (fun p => ind (¬ J.Doomed w lv (x.1, update x.2 j p) (j.val + 1))) ≤
      Check.deg J.t₁.1.sum j / (Fintype.card F.E - 2 ^ 16 : ℕ) := by
  refine le_trans (le_of_eq ?_) ((rounds h).2.2.1 _ _ _ j d)
  rw [← mean_point]
  refine congrArg _ (funext fun p => ?_)
  have : points (x.1, update x.2 j p) = update (points x) j p.1 := funext fun k => by
    by_cases e : k = j
    · simp [points, e]
    · simp [points, update_of_ne e]
  rw [Doomed, this]
theorem doomed_test (w : Weights F) (lv : List (LevelVals F)) (x : Coins F) (d : J.Doomed w lv x 5) :
    ¬ Check.Field.test F (Check.Field.pair₁ F J.t₁.1 J.t₁.2.1 J.t₁.2.2 (wfun w) J.st₁ (points x))
      (Check.Field.pair₂ F J.t₂.1 J.t₂.2.1 J.t₂.2.2 (wfun w) (fun i => lv.getD i 0) J.pv (points x)) := by
  rw [h.2.1]; exact (rounds h).2.2.2 _ _ _ d
end Inst

/-- The count of slots of a lane in a signer's proof. -/
def slots (p : Plan) : ℕ := (Facts.laneShape p.fresh p.attempts.length Facts.signerShape).sum
theorem slots_le {p : Plan} (h : p.Ok) : slots p ≤ Facts.maxSlots := (Facts.sizes.2.1 _ _ h.1 h.2.2.1).2
/-- The proof of the other signer of run `r`, on the state `st` of its exchange. -/
def instOf (A : Mat) (r : Run F M) (rq : Request) (sd : Sid) (seed : Family F M) (st : RunState F M) : Inst F :=
  ⟨ownTables A rq sd seed (1 - r.me), (Run.inputs F M A r rq sd seed).secondTables st (1 - r.me),
    (seed (pieceOf (1 - r.me)) sd).proof (1 - r.me), (seed 2 sd).proof (1 - r.me) 0⟩
theorem instOf_shape (A : Mat) (r : Run F M) (rq : Request) (sd : Sid) (seed : Family F M) (st : RunState F M) :
    (instOf A r rq sd seed st).t₁.1 = Facts.laneShape rq.plan.fresh rq.plan.attempts.length Facts.signerShape ∧
    (instOf A r rq sd seed st).t₂.1 = Facts.laneShape rq.plan.fresh rq.plan.attempts.length Facts.signerShape :=
  ⟨Facts.lanes.1 rq _ _ (Facts.sizes.1 _ _ (fun _ _ _ _ => 0) (fun _ _ _ _ => 0) fun _ _ _ _ => 0).2.2.1,
    Facts.lanes.1 rq _ _ (Facts.sizes.1 (localAtDealer A rq sd (seed 0) (seed 1) 0) _ _ _ _).2.2.2⟩
theorem instOf_ok (A : Mat) (r : Run F M) {rq : Request} (h : rq.plan.Ok) (sd : Sid) (seed : Family F M) (st : RunState F M) :
    (instOf A r rq sd seed st).Ok := by
  obtain ⟨e₁, e₂⟩ := instOf_shape A r rq sd seed st
  have s := slots_le h
  refine ⟨by rw [e₁]; exact s, e₂.trans e₁.symm, ?_⟩
  rw [e₁]
  refine le_trans (List.length_le_sum_of_one_le _ fun y hy => ?_) (s.trans (by norm_num))
  simp only [Facts.laneShape, Facts.signerShape, List.mem_append, List.mem_flatten, List.mem_replicate] at hy
  rcases hy with ⟨l, ⟨-, rfl⟩, hy⟩ | ⟨l, ⟨-, rfl⟩, hy⟩ <;>
    simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_replicate] at hy <;> omega
theorem instOf_halves (A : Mat) (r : Run F M) (rq : Request) (sd : Sid) (seed : Family F M) {st st' : RunState F M}
    (h₁ : Inputs.halvesOf st' true = Inputs.halvesOf st true) (h₂ : Inputs.halvesOf st' false = Inputs.halvesOf st false) :
    instOf A r rq sd seed st' = instOf A r rq sd seed st := by
  have e : ∀ b, Inputs.halvesOf st' b = Inputs.halvesOf st b := fun b => by cases b <;> assumption
  have e' : Inputs.opened st' = Inputs.opened st := by funext o k c; simp only [Inputs.opened, e]
  suffices k : ∀ (I : Inputs F M) j, I.secondTables st' j = I.secondTables st j by rw [instOf, instOf, k]
  intro I j
  refine congrArg (batchTables I.rq) (funext fun s => funext fun k => funext fun c => ?_)
  have e₁ : ∀ (I : Inputs F M) s k c, I.openedOn st' s k c = I.openedOn st s k c := fun I s k c => by
    unfold Inputs.openedOn; rw [e']
  have e₂ : ∀ (I : Inputs F M) j, I.gAt st' j = I.gAt st j := fun I j => by
    unfold Inputs.gAt Inputs.gFresh; simp only [e₁]
  have e₃ : ∀ (I : Inputs F M), I.indices st' s k c = I.indices st s k c := fun I => by
    cases s
    · rfl
    · simp only [Inputs.indices, e₂]
  have e₄ : ∀ (I : Inputs F M) b, I.sentOn st' b s k c = I.sentOn st b s k c := fun I b => by
    unfold Inputs.sentOn; rw [e]
  rw [e₁, e₃, e₄]
end Nunatak.Engine.Slips.Signer
