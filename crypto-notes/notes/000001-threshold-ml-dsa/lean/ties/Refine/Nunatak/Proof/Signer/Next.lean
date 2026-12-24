import Refine.Nunatak.Proof.Signer.Mid
/-! # The model's next body, part by part -/
noncomputable section
namespace Refine.Nunatak.Engine.Exchange
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Engine _root_.Nunatak.Protocol Classical
open _root_.Nunatak.Engine.Inputs (halvesOf coinsIn levelsIn coinsOut levelsOut otherFromPart)
open nunatak (Abort)
variable {S : Setup} {I : In} {P : Got} {st st' : St} {x : nunatak.engine.Signer} {own : Bytes}

theorem view_mine (h : view st = view st') : halvesOf st true = halvesOf st' true := congrArg Seen.mine h
theorem view_theirs (h : view st = view st') : halvesOf st false = halvesOf st' false := congrArg Seen.theirs h
theorem view_coins (h : view st = view st') : coinsIn st = coinsIn st' := congrArg Seen.coins h
theorem view_levels (h : view st = view st') : levelsIn st = levelsIn st' := congrArg Seen.levels h
theorem view_shown (h : view st = view st') : coinsOut st = coinsOut st' := congrArg Seen.shown h
theorem view_sent (h : view st = view st') : levelsOut st = levelsOut st' := congrArg Seen.sent h
/-- The model's functions read a state through its halves. -/
theorem openedOn_congr (m : halvesOf st true = halvesOf st' true) (t : halvesOf st false = halvesOf st' false) :
    I.openedOn st = I.openedOn st' := by
  funext s k c p; simp only [Inputs.openedOn, Inputs.opened, m, t]
theorem indices_congr (m : halvesOf st true = halvesOf st' true) (t : halvesOf st false = halvesOf st' false) :
    I.indices st = I.indices st' := by
  funext s k c
  cases s
  · rfl
  · have g : I.gFresh st = I.gFresh st' := by funext k c; simp only [Inputs.gFresh, openedOn_congr m t]
    simp only [Inputs.indices, Inputs.gAt, g]
theorem sentOn_congr (m : halvesOf st true = halvesOf st' true) (t : halvesOf st false = halvesOf st' false) :
    I.sentOn st = I.sentOn st' := by
  funext b s k c p; cases b <;> simp only [Inputs.sentOn, m, t]
theorem firstTables_congr (m : halvesOf st true = halvesOf st' true) (t : halvesOf st false = halvesOf st' false) :
    I.firstTables P st = I.firstTables P st' := by
  simp only [Inputs.firstTables, Inputs.loc, indices_congr m t]
theorem secondTables_congr (m : halvesOf st true = halvesOf st' true) (t : halvesOf st false = halvesOf st' false) :
    I.secondTables st = I.secondTables st' := by
  funext j; simp only [Inputs.secondTables, indices_congr m t, openedOn_congr m t, sentOn_congr m t]
theorem myLevel_congr (h : view st = view st') : I.myLevel P st = I.myLevel P st' := by
  funext i
  simp only [Inputs.myLevel, view_coins h, firstTables_congr (view_mine h) (view_theirs h),
    secondTables_congr (view_mine h) (view_theirs h)]
theorem otherPasses_congr (m : halvesOf st true = halvesOf st' true) (t : halvesOf st false = halvesOf st' false) :
    I.otherPasses P st = I.otherPasses P st' := by
  funext l; simp only [Inputs.otherPasses, secondTables_congr m t]
theorem nextCoin_congr (h : view st = view st') : nextCoin I P st = nextCoin I P st' := by
  have a : mineN st = mineN st' := congrArg List.length (view_mine h)
  have b : theirsN st = theirsN st' := congrArg List.length (view_theirs h)
  unfold nextCoin
  rw [a, b, view_shown h, view_levels h]
theorem nextLevel_congr (h : view st = view st') : nextLevel S I P st = nextLevel S I P st' := by
  unfold nextLevel
  rw [view_sent h, view_coins h, myLevel_congr h]
theorem foldl_snoc_length {α β : Type} (f : List α → β → α) (l : List β) (a : List α) :
    (l.foldl (fun acc o => acc ++ [f acc o]) a).length = a.length + l.length := by
  induction l generalizing a with
  | nil => rfl
  | cons o l ih => simp [ih]; omega
theorem nextHalves_length :
    (nextHalves I P st).length = ((List.range I.total).filter fun o => mineN st ≤ o ∧ o ≤ theirsN st).length := by
  unfold nextHalves
  exact (foldl_snoc_length (fun acc o => I.myHalf P { st with mine := st.mine ++ [⟨none, acc, none, none, none⟩] } o) _ []).trans
    (Nat.zero_add _)
/-- The state with the halves of the next body added. -/
def withHalves (I : In) (P : Got) (st : St) : St := { st with mine := st.mine ++ [⟨none, nextHalves I P st, none, none, none⟩] }
theorem view_withHalves : view (withHalves I P st) = { view st with mine := (view st).mine ++ nextHalves I P st } := by
  simp [view, withHalves, halvesOf, coinsIn, levelsIn, coinsOut, levelsOut]
/-- The next body before its end. -/
def nextOpen (S : Setup) (I : In) (P : Got) (st st' : St) : Body gfField :=
  ⟨if st.mine = [] then some (val S.ans (I.firstPart P st)) else none, nextHalves I P st, nextCoin I P st', nextLevel S I P st',
    none⟩
/-- The signer ends with this body. -/
def EndsNow (S : Setup) (I : In) (P : Got) (st st' : St) : Prop := ¬ Ended st.mine ∧ (levelsIn st).length = 5 ∧ st.theirs ≠ [] ∧
  levelsOut st + (nextLevel S I P st').toList.length = 5
/-- The MAC of the signer's end after the body b. -/
def endTag (S : Setup) (I : In) (P : Got) (st : St) (b : Body gfField) : B32 :=
  let T := I.transcript (val S.ans (I.digests P)) st.mine st.theirs
  S.ans (.mac (I.seedC I.sid).exchangeMac (.fin I.me (T.1, T.2 ++ [b])))
theorem nextBody_with : val S.ans (I.nextBody P st) =
    { nextOpen S I P st (withHalves I P st) with
      fin := if EndsNow S I P st (withHalves I P st) then some (endTag S I P st (nextOpen S I P st (withHalves I P st))) else none } := by
  have c : nextCoin I P (withHalves I P st) = if theirsN st = I.total ∧ mineN st +
      ((List.range I.total).filter fun o => mineN st ≤ o ∧ o ≤ theirsN st).length = I.total ∧ coinsOut st < 5 ∧
      (coinsOut st = 0 ∨ coinsOut st ≤ (levelsIn st).length) then
      some (shown ((I.seedD I.sid).coins I.other) (.ofNat 5 (coinsOut st)), (otherFromPart P).2 (.ofNat 5 (coinsOut st)))
      else none := by
    have v := view_withHalves (I := I) (P := P) (st := st)
    have a : halvesOf (withHalves I P st) true = halvesOf st true ++ nextHalves I P st := congrArg Seen.mine v
    have b : halvesOf (withHalves I P st) false = halvesOf st false := congrArg Seen.theirs v
    have d : coinsOut (withHalves I P st) = coinsOut st := congrArg Seen.shown v
    have e : levelsIn (withHalves I P st) = levelsIn st := congrArg Seen.levels v
    have a' : mineN (withHalves I P st) = mineN st + _ := (congrArg List.length a).trans (List.length_append.trans
      (congrArg (mineN st + ·) nextHalves_length))
    have b' : theirsN (withHalves I P st) = theirsN st := congrArg List.length b
    unfold nextCoin
    rw [a', b', d, e]
  have l : nextLevel S I P (withHalves I P st) = if levelsOut st < 5 ∧ levelsOut st + 1 ≤ (coinsIn st).length then
      some (val S.ans (I.myLevel P (withHalves I P st) (.ofNat 5 (levelsOut st)))) else none := by
    have v := view_withHalves (I := I) (P := P) (st := st)
    have d : levelsOut (withHalves I P st) = levelsOut st := congrArg Seen.sent v
    have e : coinsIn (withHalves I P st) = coinsIn st := congrArg Seen.coins v
    unfold nextLevel
    rw [d, e]
  have f : ((st.mine.filterMap (·.fin)).length > 0) ↔ Ended st.mine := by simp [Ended, List.length_pos_iff]
  have k₁ : val S.ans (if st.mine = [] then some <$> I.firstPart P st else pure none) =
      if st.mine = [] then some (val S.ans (I.firstPart P st)) else none := by split <;> simp
  have k₂ : val S.ans (if levelsOut st < 5 ∧ levelsOut st + 1 ≤ (coinsIn st).length then
      some <$> I.myLevel P (withHalves I P st) ⟨levelsOut st % 5, Nat.mod_lt _ (by norm_num)⟩ else pure none) =
      nextLevel S I P (withHalves I P st) := by rw [l]; split <;> simp [Fin.ofNat]
  have k₃ (o : Option (LevelVals gfField)) : (if o.isSome then 1 else 0) = o.toList.length := by cases o <;> rfl
  have k₄ (b : Body gfField) (q : Prop) [Decidable q] : val S.ans (if q then do
        pure { b with fin := some (← ask' (.mac (I.seedC I.sid).exchangeMac (.fin I.me
          ((I.transcript (val S.ans (I.digests P)) st.mine st.theirs).1,
            (I.transcript (val S.ans (I.digests P)) st.mine st.theirs).2 ++ [b])))) } else pure b) =
      if q then { b with fin := some (endTag S I P st b) } else b := by split <;> rfl
  have : val S.ans (I.nextBody P st) = if EndsNow S I P st (withHalves I P st) then
      { nextOpen S I P st (withHalves I P st) with fin := some (endTag S I P st (nextOpen S I P st (withHalves I P st))) }
      else nextOpen S I P st (withHalves I P st) := by
    unfold Inputs.nextBody
    rw [val_bind, val_bind, val_bind]
    refine (k₄ _ _).trans ?_
    have o : (⟨_, _, _, _, none⟩ : Body gfField) = nextOpen S I P st (withHalves I P st) :=
      congr (congr (congr (congrArg (Body.mk · (nextHalves I P st)) k₁) c.symm) k₂) rfl
    exact if_congr (and_congr (not_congr f) (and_congr_right fun _ => and_congr_right fun _ => by
      rw [← k₃, ← k₂]; exact Iff.rfl)) (congrArg (fun b : Body gfField => { b with fin := some (endTag S I P st b) }) o) o
  rw [this]
  split <;> rfl
/-- **The model's next body**, with its coin and level read at any state that holds its halves. -/
theorem nextBody_eq (h : view st' = { view st with mine := (view st).mine ++ nextHalves I P st }) : val S.ans (I.nextBody P st) =
    { nextOpen S I P st st' with fin := if EndsNow S I P st st' then some (endTag S I P st (nextOpen S I P st st')) else none } := by
  have e : view (withHalves I P st) = view st' := view_withHalves.trans h.symm
  have a : nextOpen S I P st (withHalves I P st) = nextOpen S I P st st' := by
    unfold nextOpen; rw [nextCoin_congr e, nextLevel_congr e]
  have b : EndsNow S I P st (withHalves I P st) = EndsNow S I P st st' := by unfold EndsNow; rw [nextLevel_congr e]
  rw [nextBody_with, a, b]

end Refine.Nunatak.Engine.Exchange
