import Nunatak.Engine.Proof.Links.Answer
/-! # The honest signer on stored values

Toward a corrupt signer, the honest signer's checks and next body on the stored values and the true plug-ins have the law of
the engine's own, on a table that fixes the dealer's answer. -/
noncomputable section
namespace Nunatak.Engine.Links
open Classical Function Common Nunatak.Protocol Tools Inputs Nunatak.Engine.Honest

set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
set_option maxRecDepth 20000
variable {F : Field₂} {M : EtaMac}

section Inputs
variable (I : Inputs F M) (D : Sid → Seed F M) (P P' : Part F M) (st : RunState F M)
theorem secondTables_seedD (j : Signer) : secondTables { I with seedD := D } st j = I.secondTables st j := by
  unfold secondTables
  refine congrArg _ (funext fun s => ?_)
  cases s <;> rfl
theorem accepts_split (b : Body F) : I.accepts P st b =
    I.digests P >>= fun gs => I.firstPart P st >>= fun first => I.acceptsWith P st gs first b := rfl
theorem acceptsWith_congr (hk : (D I.sid).coinKeys = (I.seedD I.sid).coinKeys) (hc : (D I.sid).coins = (I.seedD I.sid).coins)
    (ho : otherFromPart P' = otherFromPart P) (gs : Fin 6 → B64) (first : F.E × FinalPair F) (b : Body F) :
    acceptsWith { I with seedD := D } P' st gs first b = I.acceptsWith P st gs first b := by
  have e : otherPasses { I with seedD := D } P' st = I.otherPasses P st := by
    funext lv
    simp only [otherPasses, secondTables_seedD, hc, ho]
    rfl
  simp only [acceptsWith, e, hk]
  rfl
theorem myHalf_part (h : dealtIn P = dealtIn P') : I.myHalf P st = I.myHalf P' st := by
  have e : I.loc P st = I.loc P' st := by unfold loc; rw [h]
  unfold myHalf; rw [e]
/-- The next body after its digests and its first part. -/
def nextRest (gs : Fin 6 → B64) (first : Option (F.E × FinalPair F)) : Ask F M (Body F) := do
  let level ← (if sendsLevel st then some <$> I.myLevel P (withHalves I P st) (levelPlace st) else pure none)
  let b : Body F := ⟨first, I.nextHalves P st, (nextShape I.total st).coin.map fun _ => I.nextCoin P st, level, none⟩
  if sendsEnd st then (fun t : B32 => { b with fin := some t }) <$> endCall I I.me gs st.mine st.theirs b else pure b
variable {I P} {A : Mat} {rq : Request} {sd : Sid} {raw : Piece → Sid → Seed F M} {T : Table F M} {S : Stored F M}
theorem law_nextBody (h : Fixes A rq sd raw T I P S) : lawWith (ro (ν F M)) (I.nextBody P st) T =
    lawWith (ro (ν F M)) (nextRest I P st S.gs (if st.mine = [] then some S.first else none)) T := by
  rw [nextBody_eq, lawWith_replay _ h.digests]
  by_cases e : st.mine = []
  · rw [if_pos e, if_pos e, lawWith_replay _ (replay_map (h.first st))]; rfl
  · rw [if_neg e, if_neg e, pure_bind]; rfl
theorem law_accepts (h : Fixes A rq sd raw T I P S) (b : Body F) :
    lawWith (ro (ν F M)) (I.accepts P st b) T = lawWith (ro (ν F M)) (I.acceptsWith P st S.gs S.first b) T := by
  rw [accepts_split, lawWith_replay _ h.digests, lawWith_replay _ (h.first st)]
theorem other_part (me : Signer) : otherFromPart (S.part me) = S.other := by
  unfold Stored.part; split_ifs <;> rfl
end Inputs

section Host
variable [EarlyRule] (H : Bytes → Out) (E : Rho → Mat) (Fpr : PairKey → Sid → Seed F M) {c : Corruption} (a : Rho × Mat)
  (s : Pair) (named : Party → ModPair) (keys : Party → PairKey) (κ : FieldKernel F M) (Θ : SeedTable F M) {rq : Request}
  (sd : Sid) {me : Signer} (hc : c.At rq.plan.roles (roleOf (1 - me))) (g : ℕ → Vec 5 (ZMod 8))
variable (c rq me) in
/-- The inputs of a run from the seeds of a table. -/
abbrev inputsAt (Θ : SeedTable F M) : Inputs F M :=
  ⟨a.2, rq, sd, me, fetched c Fpr keys Θ rq sd (pieceOf me), fetched c Fpr keys Θ rq sd 2, g⟩
include hc
omit [EarlyRule] in
theorem seedC_known : fetched c Fpr keys (stayed Θ) rq sd 2 = fetched c Fpr keys Θ rq sd 2 :=
  fetched_off Fpr keys _ _ sd hc (Fin.succ_ne_zero _).symm
omit [EarlyRule] in
theorem seedD_hidden : Θ (c.party, sd) = fetched c Fpr keys Θ rq sd (pieceOf me) sd :=
  (fetched_at Fpr keys Θ sd hc (by fin_cases me <;> rfl)).symm
omit [EarlyRule] in
theorem inputsAt_stayed : inputsAt Fpr c a keys rq sd me g (stayed Θ) =
    { inputsAt Fpr c a keys rq sd me g Θ with seedD := fetched c Fpr keys (stayed Θ) rq sd (pieceOf me) } := by
  simp only [inputsAt, seedC_known Fpr keys Θ sd hc]
variable {T : Table F M} {P : Part F M} {S : Stored F M}
  (h : Fixes a.2 rq sd (fetched c Fpr keys Θ rq sd) T (inputsAt Fpr c a keys rq sd me g Θ) P S)
include h
omit [EarlyRule] in
theorem firstTables_eq (st : RunState F M) :
    (inputsAt Fpr c a keys rq sd me g Θ).firstTables P st = tabOwn a.2 rq sd (fetched c Fpr keys Θ rq sd) me := by
  refine (Facts.sameTables.2.2 F M (inputsAt Fpr c a keys rq sd me g Θ) P st (fetched c Fpr keys Θ rq sd 0)
    (fetched c Fpr keys Θ rq sd 1) ?_ fun e side k _ => ?_).2
  · fin_cases me <;> rfl
  · obtain rfl : me = 1 := e
    rw [h.dealtIn]; cases side <;> rfl
theorem plug_nextBody (cs : Coins F) (st : RunState F M) :
    (plugFive H E Fpr c a s named keys κ Θ).nextBody (inputsAt Fpr c a keys rq sd me g (stayed Θ)) S cs st =
      (plugFive H E Fpr c a s named keys κ Θ).run (nextRest (inputsAt Fpr c a keys rq sd me g Θ) P st S.gs
        (if st.mine = [] then some S.first else none)) := by
  rw [inputsAt_stayed Fpr a keys Θ sd hc g]
  have hs : (plugFive H E Fpr c a s named keys κ Θ).nextHalves
      { inputsAt Fpr c a keys rq sd me g Θ with seedD := fetched c Fpr keys (stayed Θ) rq sd (pieceOf me) } st =
      pure ((inputsAt Fpr c a keys rq sd me g Θ).nextHalves P st) := by
    unfold Plug.nextHalves Inputs.nextHalves
    show List.foldlM _ [] (nextOpenings (inputsAt Fpr c a keys rq sd me g Θ).total st) = _
    generalize nextOpenings (inputsAt Fpr c a keys rq sd me g Θ).total st = l
    suffices k : ∀ acc, l.foldlM _ acc = pure (l.foldl _ acc) from k []
    induction l with
    | nil => exact fun _ => rfl
    | cons o l ih =>
      intro acc
      rw [List.foldlM_cons, List.foldl_cons, ← ih]
      have e : halfOf a.2 rq sd (fetched c Fpr keys Θ rq sd) me g (halvesOf st true ++ acc) (halvesOf st false) o =
          (inputsAt Fpr c a keys rq sd me g Θ).myHalf P { st with mine := st.mine ++ [⟨none, acc, none, none, none⟩] } o := by
        unfold halfOf
        rw [myHalf_part _ P _ _ h.dealtIn]
        refine congrFun (myHalf_eq _ _ fun m => ?_) o
        cases m <;> simp [halvesOf, Laws.runState]
      rw [← e]; rfl
  have hl : (plugFive H E Fpr c a s named keys κ Θ).nextLevel
      { inputsAt Fpr c a keys rq sd me g Θ with seedD := fetched c Fpr keys (stayed Θ) rq sd (pieceOf me) } S cs st
        ((inputsAt Fpr c a keys rq sd me g Θ).nextHalves P st) =
      (plugFive H E Fpr c a s named keys κ Θ).run (if sendsLevel st then some <$> (inputsAt Fpr c a keys rq sd me g Θ).myLevel P
        (withHalves (inputsAt Fpr c a keys rq sd me g Θ) P st) (levelPlace st) else pure none) := by
    unfold Plug.nextLevel
    split_ifs
    · simp only [myLevel, Plug.run, via_map, via_bind, via_pure, map_bind, map_pure, plugFive, Plug.levelArgs,
        secondTables_seedD, rawOwn_eq, firstTables_eq Fpr a keys Θ sd hc g h, seedD_hidden Fpr keys Θ sd hc]
      rfl
    · rfl
  have hk : nextCoin { inputsAt Fpr c a keys rq sd me g Θ with seedD := fetched c Fpr keys (stayed Θ) rq sd (pieceOf me) }
      (S.part me) st = (inputsAt Fpr c a keys rq sd me g Θ).nextCoin P st := by
    simp only [nextCoin, other_part, h.other, of_stay Fpr keys Θ rq sd (·.coins) fun _ => rfl]
    rfl
  unfold Plug.nextBody
  rw [hs, pure_bind, hl, nextRest, Plug.run, Plug.run, via_bind]
  refine bind_congr fun lv => ?_
  rw [hk]
  have e : (if sendsCoin (inputsAt Fpr c a keys rq sd me g Θ).total st then
      some ((inputsAt Fpr c a keys rq sd me g Θ).nextCoin P st) else none) =
      (nextShape (inputsAt Fpr c a keys rq sd me g Θ).total st).coin.map fun _ => (inputsAt Fpr c a keys rq sd me g Θ).nextCoin P st := by
    unfold nextShape; dsimp only; split_ifs <;> rfl
  rw [← e]
  unfold Plug.withEnd
  by_cases he : sendsEnd st
  · rw [if_pos he]; dsimp only; rw [if_pos he]; rfl
  · rw [if_neg he]; dsimp only; rw [if_neg he]; rfl
theorem law_plugNext (cs : Coins F) (st : RunState F M) :
    lawWith (oracles H E) ((plugFive H E Fpr c a s named keys κ Θ).nextBody (inputsAt Fpr c a keys rq sd me g (stayed Θ)) S cs st) T =
      lawWith (ro (ν F M)) ((inputsAt Fpr c a keys rq sd me g Θ).nextBody P st) T := by
  rw [plug_nextBody H E Fpr a s named keys κ Θ sd hc g h, lawWith_run, law_nextBody st h]
/-- **The honest signer takes a body on the stored values as the engine does.** -/
theorem law_plugTake (J : Inputs F M) (P' : Part F M) (cs : Coins F) (st : RunState F M) (b : Body F) :
    lawWith (oracles H E) ((plugFive H E Fpr c a s named keys κ Θ).take (inputsAt Fpr c a keys rq sd me g (stayed Θ)) S cs st b) T =
      lawWith (ro (ν F M)) (Play.real.take (inputsAt Fpr c a keys rq sd me g Θ) J P P' st b) T := by
  have e : acceptsWith (inputsAt Fpr c a keys rq sd me g (stayed Θ)) (S.part me) st S.gs S.first b =
      (inputsAt Fpr c a keys rq sd me g Θ).acceptsWith P st S.gs S.first b := by
    rw [inputsAt_stayed Fpr a keys Θ sd hc g]
    exact acceptsWith_congr _ _ _ _ _ (of_stay Fpr keys Θ rq sd (·.coinKeys) (fun _ => rfl) _ _)
      (of_stay Fpr keys Θ rq sd (·.coins) (fun _ => rfl) _ _) ((other_part me).trans h.other.symm) _ _ _
  unfold Plug.take Play.take
  rw [lawWith_seq, lawWith_seq, lawWith_run, e, ← law_accepts st h]
  refine bind_congr_support _ fun r hr => ?_
  have h' := h.mono (replayGrows _ _ _ r hr)
  dsimp only
  split_ifs
  · rfl
  · simp only [Play.send, bind_assoc, pure_bind]
    rw [lawWith_seq, lawWith_seq, law_plugNext H E Fpr a s named keys κ Θ sd hc g h']
    refine congrArg _ (funext fun q => ?_)
    split_ifs <;> rfl
  · rfl
end Host

section Part
variable {Q : Type} {R : Q → Type} {σ : Type} (X : Plug F M Q R σ) (I : Inputs F M) (S : Stored F M) (cs : Coins F)
  (st : RunState F M) (o : Option (Part F M))
theorem nextBody_setPart : X.nextBody I S cs { st with part := o } = X.nextBody I S cs st := rfl
/-- The honest signer on stored values does not read the part in its state. -/
theorem take_setPart (b : Body F) :
    X.take I S cs { st with part := o } b = (fun q => (q.1, { q.2 with part := o })) <$> X.take I S cs st b := by
  unfold Plug.take
  rw [map_bind]
  refine bind_congr fun ok => ?_
  dsimp only
  split_ifs
  · rfl
  · rw [map_bind]
    refine bind_congr fun out => ?_
    by_cases e : out = ⟨none, [], none, none, none⟩ ∧
        ¬ RunState.delivered { st with mine := st.mine ++ [out], theirs := st.theirs ++ [b] }
    · rw [if_pos e]; exact if_pos e
    · rw [if_neg e]; exact if_neg e
  · rfl
end Part
end Nunatak.Engine.Links
