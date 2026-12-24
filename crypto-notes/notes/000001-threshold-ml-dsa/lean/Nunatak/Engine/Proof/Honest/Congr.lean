import Nunatak.Engine.Proof.Honest.Erase
/-! # What the computations of a run read -/
noncomputable section
namespace Nunatak.Engine.Honest
open Classical Finset Function Common Nunatak.Protocol Tools Inputs
variable {F : Field₂} {M : EtaMac}

/-! ## The state of the exchange -/
section State
variable (I : Inputs F M) (P : Part F M) (st st' : RunState F M)
theorem loc_st : I.loc P st = I.loc P st' := by
  funext s k c
  have e : (I.indices st s k c).1 = (I.indices st' s k c).1 := by
    cases s
    · rfl
    · exact Eq.trans (b := commitIndex I.A (pieceOf I.me) 0 (noncePiece I.seedD I.sid I.rq.plan (I.rq.plan.placeOf k))
        ((I.seedD I.sid).attempt k) ((I.seedD I.sid).eta k) c) rfl rfl
  rw [Inputs.loc, Inputs.loc, e]
theorem dealerTables_st : I.dealerTables P st = I.dealerTables P st' := by unfold dealerTables; rw [loc_st I P st st']
theorem firstTables_st : I.firstTables P st = I.firstTables P st' := by unfold firstTables; rw [loc_st I P st st']
theorem firstPart_st : I.firstPart P st = I.firstPart P st' := by unfold firstPart; rw [dealerTables_st I P st st']
theorem gap_st (J : Inputs F M) (P' : Part F M) : I.gap P st J P' = I.gap P st' J P' := by
  unfold Inputs.gap; rw [firstTables_st J P' st st']
variable {st st'} (h : ∀ m, halvesOf st m = halvesOf st' m)
include h
theorem opened_eq : opened st = opened st' := by funext o k c; simp only [opened, h]
theorem openedOn_eq : I.openedOn st = I.openedOn st' := by unfold openedOn; rw [opened_eq h]
theorem gFresh_eq : I.gFresh st = I.gFresh st' := by unfold gFresh; rw [openedOn_eq I h]
theorem indices_eq : I.indices st = I.indices st' := by
  funext s k c; cases s
  · rfl
  · simp only [indices, gAt, gFresh_eq I h]
theorem myHalf_eq : I.myHalf P st = I.myHalf P st' := by
  unfold myHalf; rw [loc_st I P st st', indices_eq I h, openedOn_eq I h]
theorem secondTables_eq : I.secondTables st = I.secondTables st' := by
  unfold secondTables sentOn; simp only [indices_eq I h, openedOn_eq I h, h]
theorem nextHalves_eq : I.nextHalves P st = I.nextHalves P st' := by
  have e : nextOpenings I.total st = nextOpenings I.total st' := by simp only [nextOpenings, h]
  unfold nextHalves
  rw [e]
  refine congrArg (fun f => List.foldl f [] _) (funext fun acc => funext fun o => ?_)
  rw [myHalf_eq I P (st' := { st' with mine := st'.mine ++ [⟨none, acc, none, none, none⟩] })]
  intro m; cases m
  · exact h false
  · have := h true
    simp only [halvesOf, if_true, List.flatMap_append] at this ⊢
    rw [this]
end State

/-! ## The seeds -/
/-- The seeds with their streams of the signers' proofs set to zero. -/
def strip (f : Sid → Seed F M) : Sid → Seed F M := fun s => { f s with proof := 0 }
/-- The inputs with the streams of the signers' proofs set to zero. -/
def stripI (I : Inputs F M) : Inputs F M := { I with seedD := strip I.seedD, seedC := strip I.seedC }
section Seeds
variable {I I' : Inputs F M} (h : stripI I = stripI I')
include h
theorem of_strip {α : Sort _} (f : Inputs F M → α) (hf : ∀ I, f (stripI I) = f I) : f I = f I' := by rw [← hf I, h, hf]
theorem strip_me : I.me = I'.me := congrArg (·.me) h
theorem strip_sid : I.sid = I'.sid := congrArg (·.sid) h
theorem strip_total : I.total = I'.total := of_strip h total fun _ => rfl
theorem strip_other : I.other = I'.other := of_strip h other fun _ => rfl
theorem strip_unpad : I.unpad = I'.unpad := of_strip h unpad fun _ => rfl
theorem strip_digests : I.digests = I'.digests := of_strip h digests fun _ => rfl
theorem strip_firstPart : I.firstPart = I'.firstPart := of_strip h firstPart fun _ => rfl
theorem strip_firstTables : I.firstTables = I'.firstTables := of_strip h firstTables fun _ => rfl
theorem strip_dealerTables : I.dealerTables = I'.dealerTables := of_strip h dealerTables fun _ => rfl
theorem strip_secondTables : I.secondTables = I'.secondTables := of_strip h secondTables fun _ => rfl
theorem strip_nextHalves : I.nextHalves = I'.nextHalves := of_strip h nextHalves fun _ => rfl
theorem strip_nextCoin : I.nextCoin = I'.nextCoin := of_strip h nextCoin fun _ => rfl
theorem strip_firstOk : I.firstOk = I'.firstOk := of_strip h firstOk fun _ => rfl
theorem strip_coinOk : I.coinOk = I'.coinOk := of_strip h coinOk fun _ => rfl
theorem strip_gFresh : I.gFresh = I'.gFresh := of_strip h gFresh fun _ => rfl
theorem strip_endCall : endCall I = endCall I' := of_strip h endCall fun _ => rfl
theorem strip_withHalves : withHalves I = withHalves I' := of_strip h withHalves fun _ => rfl
theorem strip_coins : (I.seedD I.sid).coins = (I'.seedD I'.sid).coins :=
  of_strip h (fun I => (I.seedD I.sid).coins) fun _ => rfl
variable (hD : (I.seedD I.sid).proof = (I'.seedD I'.sid).proof) (hC : (I.seedC I.sid).proof = (I'.seedC I'.sid).proof)
include hD hC
theorem near_nextBody : I.nextBody = I'.nextBody := by
  funext P st
  have : I.myLevel = I'.myLevel := by
    funext P st i; unfold myLevel; rw [strip_firstTables h, strip_secondTables h, hD, hC, strip_me h]
  rw [nextBody_eq, nextBody_eq, strip_digests h, strip_firstPart h, this, strip_withHalves h, strip_nextHalves h,
    strip_total h, strip_nextCoin h, strip_endCall h, strip_me h]
theorem near_accepts : I.accepts = I'.accepts := by
  funext P st b
  have : I.otherPasses = I'.otherPasses := by
    funext P st l; unfold otherPasses; rw [strip_secondTables h, hC, strip_coins h, strip_other h]
  rw [accepts_eq, accepts_eq, strip_digests h, strip_firstPart h, this, strip_total h, strip_endCall h, strip_other h,
    strip_firstOk h, strip_coinOk h]
end Seeds
/-- The dealer reads the streams of the signers' proofs at the request's own name alone. -/
theorem near_dealer (A : Mat) (rq : Request) (sd : Sid) {a a' b b' : Sid → Seed F M} (ha : strip a = strip a')
    (hb : strip b = strip b') (ha' : a sd = a' sd) (hb' : b sd = b' sd) (k k' : ModPair) :
    dealer A rq sd a b k k' = dealer A rq sd a' b' k k' := by
  have e {α : Type} (f : (Sid → Seed F M) → (Sid → Seed F M) → α) (hf : ∀ a b, f (strip a) (strip b) = f a b) :
      f a b = f a' b' := by rw [← hf a b, ha, hb, hf]
  unfold dealer
  rw [e (dealtHalves A rq sd) fun _ _ => rfl, e (localAtDealer A rq sd) fun _ _ => rfl,
    e (fun a b => signingTags A rq sd a b 0 k) fun _ _ => rfl, e (fun a b => signingTags A rq sd b a 1 k') fun _ _ => rfl,
    ha', hb']

/-! ## Draws and calls -/
section Calls
variable (I : Inputs F M) (P : Part F M) (st : RunState F M)
/-- The points of the MACs on the signers' ends. -/
def IsEnd : Call F M → Prop | .mac _ (.fin ..) => True | _ => False
/-- The points of the MACs on the signers' ends under a key of `ks`. -/
def EndIn (ks : B32 → Prop) : Call F M → Prop | .mac k (.fin ..) => ks k | _ => False
theorem EndIn.isEnd {ks : B32 → Prop} (x : Call F M) (h : EndIn ks x) : IsEnd x := by
  rcases x with _ | _ | _ | _ | ⟨k, _ | _ | _ | _⟩ <;> trivial
theorem plain_weights (x : F.E) : NoDraw (weightsOf (M := M) x) ∧ Avoids IsEnd (weightsOf (M := M) x) :=
  ⟨fun _ => trivial, id, fun _ => trivial⟩
theorem plain_digests : NoDraw (I.digests P) ∧ Avoids IsEnd (I.digests P) := by
  rcases P with p | p
  · exact ⟨trivial, trivial⟩
  · exact ⟨fun _ _ _ _ _ _ => trivial, id, fun _ => ⟨id, fun _ => ⟨id, fun _ => ⟨id, fun _ => ⟨id, fun _ =>
      ⟨id, fun _ => trivial⟩⟩⟩⟩⟩⟩
theorem plain_firstPart : NoDraw (I.firstPart P st) ∧ Avoids IsEnd (I.firstPart P st) :=
  ⟨noDraw_bind (plain_digests I P).1 fun _ _ _ _ _ _ _ => trivial,
    avoids_bind (plain_digests I P).2 fun _ => ⟨id, fun _ => ⟨id, fun _ => ⟨id, fun _ => ⟨id, fun _ => ⟨id, fun _ =>
      ⟨id, fun _ => trivial⟩⟩⟩⟩⟩⟩⟩
theorem plain_myLevel (i : Fin 5) : NoDraw (I.myLevel P st i) ∧ Avoids IsEnd (I.myLevel P st i) :=
  ⟨fun _ => trivial, id, fun _ => trivial⟩
theorem plain_otherPasses (l : List (LevelVals F)) :
    NoDraw (I.otherPasses P st l) ∧ Avoids IsEnd (I.otherPasses P st l) := ⟨fun _ => trivial, id, fun _ => trivial⟩
theorem plain_dealer (A : Mat) (rq : Request) (sd : Sid) (a b : Sid → Seed F M) (k k' : ModPair) :
    NoDraw (dealer A rq sd a b k k') ∧ Avoids IsEnd (dealer A rq sd a b k k') :=
  ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial, id, fun _ => ⟨id, fun _ => ⟨id, fun _ => ⟨id, fun _ => ⟨id, fun _ =>
    ⟨id, fun _ => ⟨id, fun _ => ⟨id, fun _ => ⟨id, fun _ => ⟨id, fun _ => ⟨id, fun _ => ⟨id, fun _ => ⟨id, fun _ =>
    ⟨id, fun _ => ⟨id, fun _ => ⟨id, fun _ => trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
variable {ks : B32 → Prop}
theorem avoids_end {α : Type} {p : Ask F M α} (h : Avoids IsEnd p) : Avoids (EndIn ks) p := h.mono EndIn.isEnd
theorem avoids_nextBody (hk : ¬ ks (I.seedC I.sid).exchangeMac) : Avoids (EndIn ks) (I.nextBody P st) := by
  rw [nextBody_eq]
  refine avoids_bind (avoids_end (plain_digests I P).2) fun _ => avoids_bind
    (avoids_ite (avoids_map _ (avoids_end (plain_firstPart I P st).2)) trivial) fun _ => avoids_bind
    (avoids_ite (avoids_map _ (avoids_end (plain_myLevel I P _ _).2)) trivial) fun _ =>
    avoids_ite (avoids_map _ (avoids_call hk)) trivial
theorem avoids_accepts (hk : ¬ ks (I.seedC I.sid).exchangeMac) (b : Body F) : Avoids (EndIn ks) (I.accepts P st b) := by
  rw [accepts_eq]
  refine avoids_bind (avoids_end (plain_digests I P).2) fun _ => avoids_bind (avoids_end (plain_firstPart I P st).2) fun _ =>
    avoids_bind (avoids_ite (avoids_end (plain_otherPasses I P _ _).2) trivial) fun _ => avoids_bind ?_ fun _ => trivial
  split
  · trivial
  · exact avoids_map _ (avoids_call hk)
theorem noDraw_nextBody : NoDraw (I.nextBody P st) := by
  rw [nextBody_eq]
  refine noDraw_bind (plain_digests I P).1 fun _ => noDraw_bind
    (noDraw_ite (noDraw_map _ (plain_firstPart I P st).1) trivial) fun _ => noDraw_bind
    (noDraw_ite (noDraw_map _ (plain_myLevel I P _ _).1) trivial) fun _ => noDraw_ite (noDraw_map _ (noDraw_call _)) trivial
end Calls
end Nunatak.Engine.Honest
