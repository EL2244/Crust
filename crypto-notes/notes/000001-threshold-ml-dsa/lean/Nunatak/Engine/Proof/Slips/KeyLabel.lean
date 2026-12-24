import Nunatak.Engine.Proof.Slips.KeyHost
/-! # The honest parties read the keys of a seed only as keys of calls

Each program of an honest party runs alike on its seeds and on the seeds with each key replaced by a label, except that its
calls of the digest and the MAC hold the label in place of the key (`Keyed`). -/
noncomputable section
namespace Nunatak.Engine.Slips
open Classical Function Common Nunatak.Protocol
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F : Field₂} {M : EtaMac}

/-- The second program is the first with the label of party `p` in place of a key of the seed `(f p).1`, at each call of the digest
or the MAC, and each such key lies in the group `(f p).2`. -/
inductive Keyed (f : Party → Seed F M × Bool) {α : Type} : Ask F M α → Ask F M α → Prop
  | ret (a : α) : Keyed f (.ret a) (.ret a)
  | plain (y : Call F M) (hy : keyOf y = []) {k k' : Call.Reply F M y → Ask F M α} :
      (∀ r, Keyed f (k r) (k' r)) → Keyed f (.ask y k) (.ask y k')
  | dig (p : Party) (s : Sid) (d : DigestIn F) (hg : grp 0 = (f p).2) {k k' : B64 → Ask F M α} : (∀ r, Keyed f (k r) (k' r)) →
      Keyed f (.ask (.digest (getKeys (f p).1 0) s d) k) (.ask (.digest (enc p) s d) k')
  | mac (p : Party) (m : MacIn F M) (hg : grp (macSlot m) = (f p).2) {k k' : B32 → Ask F M α} : (∀ r, Keyed f (k r) (k' r)) →
      Keyed f (.ask (.mac (getKeys (f p).1 (macSlot m)) m) k) (.ask (.mac (enc p) m) k')

namespace Keyed
variable {f : Party → Seed F M × Bool} {α β : Type}
theorem pure (a : α) : Keyed f (Pure.pure a) (Pure.pure a) := ret a
theorem bind {p p' : Ask F M α} {k k' : α → Ask F M β} (h : Keyed f p p') (hk : ∀ a, Keyed f (k a) (k' a)) :
    Keyed f (p >>= k) (p' >>= k') := by
  induction h with
  | ret a => exact hk a
  | plain y hy _ ih => exact plain y hy ih
  | dig p s d hg _ ih => exact dig p s d hg ih
  | mac p m hg _ ih => exact mac p m hg ih
theorem map {p p' : Ask F M α} (g : α → β) (h : Keyed f p p') : Keyed f (g <$> p) (g <$> p') := h.bind fun _ => ret _
theorem ite {c : Prop} {d d' : Decidable c} {p p' q q' : Ask F M α} (h : Keyed f p p') (h' : Keyed f q q') :
    Keyed f (@_root_.ite _ c d p q) (@_root_.ite _ c d' p' q') := by
  by_cases e : c
  · rwa [if_pos e, if_pos e]
  · rwa [if_neg e, if_neg e]
theorem coin (s : Sid) (gs : List B64) (cs : List F.E) : Keyed f (ask' (.coin s gs cs)) (ask' (.coin s gs cs)) :=
  plain _ rfl fun _ => ret _
theorem weights (x : F.E) : Keyed f (weightsOf x) (weightsOf x) := (plain (.weights x) rfl fun _ => ret _ :)
theorem digest {p : Party} {v : Seed F M} (e : f p = (v, false)) (s : Sid) (d : DigestIn F) :
    Keyed f (ask' (.digest v.salt s d)) (ask' (.digest (enc p) s d)) := by
  have := dig (f := f) p s d (by rw [e]; rfl) fun r => ret r
  rwa [e] at this
theorem macOne {p : Party} {v : Seed F M} (e : f p = (v, false)) (x : PartOne F M) :
    Keyed f (ask' (.mac v.linkMac (.one x))) (ask' (.mac (enc p) (.one x))) := by
  have := mac (f := f) p (.one x) (by rw [e]; rfl) fun r => ret r
  rwa [e] at this
theorem macTwo {p : Party} {v : Seed F M} (e : f p = (v, false)) (x : PartTwo F M) :
    Keyed f (ask' (.mac v.linkMac (.two x))) (ask' (.mac (enc p) (.two x))) := by
  have := mac (f := f) p (.two x) (by rw [e]; rfl) fun r => ret r
  rwa [e] at this
theorem macFin {p : Party} {v : Seed F M} (e : f p = (v, true)) (i : Signer) (T : List B64 × List (Body F)) :
    Keyed f (ask' (.mac v.exchangeMac (.fin i T))) (ask' (.mac (enc p) (.fin i T))) := by
  have := mac (f := f) p (.fin i T) (by rw [e]; rfl) fun r => ret r
  rwa [e] at this
end Keyed

/-! ## The dealer -/
section Dealer
variable {f : Party → Seed F M × Bool}
theorem keyed_proveFS {p : Party} {w : Seed F M} (e : f p = (w, false)) (pr : List ℕ) (u v l₁ l₂ : ℕ → Adder.Bit) (st₁ : Stream F)
    (pv : F.E) (s : Sid) (g0 : B64) :
    Keyed f (proveFS pr u v l₁ l₂ st₁ pv w.salt s g0) (proveFS pr u v l₁ l₂ st₁ pv (enc p) s g0) := by
  unfold proveFS
  repeat' first
    | exact Keyed.pure _
    | refine Keyed.bind (Keyed.coin _ _ _) fun _ => ?_
    | refine Keyed.bind (Keyed.digest e _ _) fun _ => ?_
variable (A : Mat) (rq : Request) (s : Sid) (sA sB : Sid → Seed F M) (pA pB : Party)
theorem noncePiece_lab (p : Party) (seed : Sid → Seed F M) (plan : Plan) (j : ℕ) :
    noncePiece (fun s => lab p (seed s)) s plan j = noncePiece seed s plan j := rfl
theorem dealerCoord_lab : dealerCoord A rq s (fun s => lab pA (sA s)) (fun s => lab pB (sB s)) = dealerCoord A rq s sA sB := by
  funext side; cases side <;> rfl
theorem dealtHalves_lab : dealtHalves A rq s (fun s => lab pA (sA s)) (fun s => lab pB (sB s)) = dealtHalves A rq s sA sB := by
  unfold dealtHalves; rw [dealerCoord_lab]
theorem localAtDealer_lab :
    localAtDealer A rq s (fun s => lab pA (sA s)) (fun s => lab pB (sB s)) = localAtDealer A rq s sA sB := by
  funext j side k i; unfold localAtDealer; rw [dealerCoord_lab]
theorem signingTags_lab : signingTags A rq s (fun s => lab pA (sA s)) (fun s => lab pB (sB s)) = signingTags A rq s sA sB := rfl
theorem keyed_dealer (eA : f pA = (sA s, false)) (eB : f pB = (sB s, false)) (kA kB : ModPair) :
    Keyed f (dealer A rq s sA sB kA kB) (dealer A rq s (fun s => lab pA (sA s)) (fun s => lab pB (sB s)) kA kB) := by
  unfold dealer
  rw [dealtHalves_lab, localAtDealer_lab, signingTags_lab, signingTags_lab]
  refine Keyed.bind (Keyed.digest eB _ _) fun g0 => ?_
  refine Keyed.bind (keyed_proveFS eB _ _ _ _ _ _ _ _ _) fun ⟨levels, gs, _, _⟩ => ?_
  refine Keyed.bind (Keyed.weights _) fun w₁ => ?_
  refine Keyed.bind (Keyed.weights _) fun w₂ => ?_
  refine Keyed.bind (Keyed.macOne eA _) fun m₁ => ?_
  refine Keyed.bind (Keyed.macTwo eB _) fun m₂ => ?_
  exact Keyed.pure _
end Dealer

/-! ## The signers -/
/-- The inputs of a signer with each key of its seeds replaced by a label. -/
def labIn (I : Inputs F M) (pD pC : Party) : Inputs F M :=
  { I with seedD := fun s => lab pD (I.seedD s), seedC := fun s => lab pC (I.seedC s) }
section Signer
variable {f : Party → Seed F M × Bool} (I : Inputs F M) (pD pC : Party) (P : Part F M) (st : RunState F M)
theorem gFresh_lab : (labIn I pD pC).gFresh st = I.gFresh st := rfl
theorem w1Hat_lab : (labIn I pD pC).w1Hat st = I.w1Hat st := rfl
theorem indices_lab : (labIn I pD pC).indices st = I.indices st := by
  funext s; cases s <;> rfl
theorem loc_lab : (labIn I pD pC).loc P st = I.loc P st := by
  funext s k c; unfold Inputs.loc; rw [indices_lab]; rfl
theorem myHalf_lab : (labIn I pD pC).myHalf P = I.myHalf P := by
  funext st o; unfold Inputs.myHalf; rw [loc_lab, indices_lab]; rfl
theorem dealerTables_lab : (labIn I pD pC).dealerTables P st = I.dealerTables P st := by
  unfold Inputs.dealerTables; rw [loc_lab]; rfl
theorem secondTables_lab : (labIn I pD pC).secondTables st = I.secondTables st := by
  funext j; unfold Inputs.secondTables; rw [indices_lab]; rfl
theorem firstTables_lab : (labIn I pD pC).firstTables P st = I.firstTables P st := by
  unfold Inputs.firstTables; rw [loc_lab]; rfl
variable {I pD pC} (eD : f pD = (I.seedD I.sid, false)) (eC : f pC = (I.seedC I.sid, true))
include eD in
theorem keyed_digests : Keyed f (I.digests P) ((labIn I pD pC).digests P) := by
  cases P with
  | inl p => exact Keyed.pure _
  | inr p =>
    unfold Inputs.digests
    repeat' first
      | exact Keyed.pure _
      | refine Keyed.bind (Keyed.digest eD _ _) fun _ => ?_
theorem keyed_dealerCoins (gs : Fin 6 → B64) : Keyed f (I.dealerCoins gs) ((labIn I pD pC).dealerCoins gs) := by
  unfold Inputs.dealerCoins
  repeat' first
    | exact Keyed.pure _
    | refine Keyed.bind (Keyed.coin _ _ _) fun _ => ?_
    | refine Keyed.bind ?_ fun _ => ?_
include eD in
theorem keyed_firstPart : Keyed f (I.firstPart P st) ((labIn I pD pC).firstPart P st) := by
  unfold Inputs.firstPart
  rw [dealerTables_lab]
  exact (keyed_digests P eD).bind fun gs => (keyed_dealerCoins gs).bind fun ⟨_, _⟩ => Keyed.pure _
theorem keyed_myLevel (i : Fin 5) : Keyed f (I.myLevel P st i) ((labIn I pD pC).myLevel P st i) := by
  unfold Inputs.myLevel
  rw [firstTables_lab, secondTables_lab]
  exact (Keyed.weights _).bind fun _ => Keyed.pure _
theorem keyed_otherPasses (lv : List (LevelVals F)) : Keyed f (I.otherPasses P st lv) ((labIn I pD pC).otherPasses P st lv) := by
  unfold Inputs.otherPasses
  rw [secondTables_lab]
  exact (Keyed.weights _).bind fun _ => Keyed.pure _
include eD eC
theorem keyed_accepts (b : Body F) : Keyed f (I.accepts P st b) ((labIn I pD pC).accepts P st b) := by
  unfold Inputs.accepts
  obtain ⟨first, halves, coin, level, fin⟩ := b
  refine (keyed_digests P eD).bind fun gs => (keyed_firstPart P st eD).bind fun fp => ?_
  cases level <;> cases fin <;>
  repeat' first
    | exact Keyed.pure _
    | exact keyed_otherPasses P st _
    | exact Keyed.macFin eC _ _
    | refine Keyed.ite ?_ ?_
    | refine Keyed.bind ?_ fun _ => ?_
theorem keyed_nextBody : Keyed f (I.nextBody P st) ((labIn I pD pC).nextBody P st) := by
  unfold Inputs.nextBody
  rw [myHalf_lab]
  refine (keyed_digests P eD).bind fun gs => ?_
  refine Keyed.bind (Keyed.ite ((keyed_firstPart P st eD).map _) (Keyed.pure _)) fun first => ?_
  refine Keyed.bind (Keyed.ite ((keyed_myLevel P _ _).map _) (Keyed.pure _)) fun level => ?_
  exact Keyed.ite ((Keyed.macFin eC _ _).bind fun _ => Keyed.pure _) (Keyed.pure _)
theorem keyed_send : Keyed f (I.send P st) ((labIn I pD pC).send P st) :=
  (keyed_nextBody P st eD eC).bind fun _ => Keyed.pure _
theorem keyed_take (b : Body F) : Keyed f (I.take P st b) ((labIn I pD pC).take P st b) := by
  unfold Inputs.take
  refine (keyed_accepts P st eD eC b).bind fun ok => Keyed.ite (Keyed.ite (Keyed.pure _) ?_) (Keyed.pure _)
  exact (keyed_send P _ eD eC).bind fun ⟨_, _⟩ => Keyed.ite (Keyed.pure _) (Keyed.pure _)
end Signer
end Nunatak.Engine.Slips
