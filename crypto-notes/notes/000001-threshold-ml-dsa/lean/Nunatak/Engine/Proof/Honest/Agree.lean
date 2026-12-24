import Nunatak.Engine.Proof.Honest.Congr
/-! # The computations of a run, compared after an erasure

Three comparisons. With a corrupt dealer, the engine's own run agrees with the run whose levels and ends are zeros and whose
test of the other's proof reads the gap of the dealer's pair (`mid`); the run whose value of that test is a fresh draw
(`fresh`) agrees with the run whose halves are zeros too (`Play.dealer`). With no corrupt party, the engine's own run agrees
with the run on shapes (`Play.quiet`). -/
noncomputable section
namespace Nunatak.Engine.Honest
open Classical Finset Function Common Nunatak.Protocol Tools Inputs
open scoped ENNReal
variable {F : Field₂} {M : EtaMac}

/-- The value `v̂` of the second verifier of the other signer's proof, on the weights `w`. -/
def vhat (I : Inputs F M) (st : RunState F M) (w : ℕ → F.E) : F.E :=
  let v := I.secondTables st I.other
  (Check.Field.pair₂ F v.1 v.2.1 v.2.2 w (fun _ => 0) ((I.seedC I.sid).proof I.other 0)
    (points ((I.seedD I.sid).coins I.other))).1
/-- The run with levels and ends of zeros, whose test of the other's proof reads the gap of the dealer's pair and `v̂`. -/
def mid : Play F M := .shifted id nextHalves (fun I st w => PMF.pure (vhat I st w)) gFresh
/-- The same run, with a fresh uniform value in place of `v̂`. -/
def fresh : Play F M := .shifted id nextHalves (fun _ _ _ => unif F.E) gFresh

/-- The eraser of levels and ends. -/
def eraseLevels : Eraser F M :=
  ⟨fun b => { b with level := b.level.map (fun _ => 0), fin := b.fin.map (fun _ => 0) }, id, id, id,
    fun b => by simp [Body.shape, Option.map_map, Function.comp_def], rfl⟩
/-- The eraser of halves and roundings. -/
def eraseHalves : Eraser F M :=
  ⟨fun b => { b with halves := b.halves.map (fun _ => 0) }, id, id, 0, fun b => by simp [Body.shape], rfl⟩
/-- The eraser of all values. -/
def eraseAll : Eraser F M :=
  ⟨Body.shape, Sum.map 0 0, 0, 0, fun b => by simp [Body.shape, Option.map_map, Function.comp_def], rfl⟩

variable {ks : B32 → Prop} {T : Tab (Call.Reply F M)} (I J : Inputs F M) (P Q : Part F M) (st : RunState F M) (b : Body F)
theorem halvesOf_levels (m : Bool) : halvesOf (eraseLevels.st st) m = halvesOf st m := by
  cases m <;> simp [halvesOf, Eraser.st, eraseLevels, List.flatMap_map]
theorem coinsIn_levels : coinsIn (eraseLevels.st st) = coinsIn st := by
  simp [coinsIn, Eraser.st, eraseLevels, List.filterMap_map, Function.comp_def]
theorem coinsIn_halves : coinsIn (eraseHalves.st st) = coinsIn st := by
  simp [coinsIn, Eraser.st, eraseHalves, List.filterMap_map, Function.comp_def]
theorem nextCoin_st (e : Eraser F M) : I.nextCoin P (e.st st) = I.nextCoin P st := by
  simp only [nextCoin, e.coinsOut_st]
theorem coinOk_st (e : Eraser F M) (h : (e.body b).coin = b.coin) : I.coinOk (e.st st) (e.body b) ↔ I.coinOk st b := by
  simp only [coinOk, e.coinsIn_len, h]
theorem agree_end {α β : Type} {f : α → β} (hk : ks (I.seedC I.sid).exchangeMac) (i : Signer) (gs : Fin 6 → B64)
    (l l' : List (Body F)) (k : B32 → α) (y : β) (h : ∀ t, f (k t) = y) :
    Agree (EndIn ks) f (k <$> endCall I i gs l l' b) (pure y) T := by
  rw [← bind_pure_comp]
  refine Agree.bind_left fun r hr => ⟨?_, Agree.pure (h _)⟩
  rw [lr, endCall, ask', lawWith_call] at hr
  exact mem_ro_drop _ (by exact hk) hr

theorem next_levels (hk : ks (I.seedC I.sid).exchangeMac) (vh g) :
    Agree (EndIn ks) (eraseLevels (M := M)).body (I.nextBody P st)
      ((Play.shifted id nextHalves vh g).next I P (eraseLevels.st st)) T := by
  rw [nextBody_eq]
  simp only [Play.shifted, Eraser.mine_nil, Eraser.sendsLevel_st, coinsIn_levels, Eraser.nextShape_st, nextCoin_st,
    firstPart_st I P (eraseLevels.st st) st, nextHalves_eq I P (halvesOf_levels st)]
  refine (Agree.of_avoids (avoids_end (plain_digests I P).2)).bind fun r _ => ?_
  refine (Agree.of_avoids (avoids_ite (avoids_map _ (avoids_end (plain_firstPart I P st).2)) (avoids_pure _))).bind fun r' _ => ?_
  have tail (T : Tab (Call.Reply F M)) (level : Option (LevelVals F)) (hl : level.map (fun _ => 0) = (nextShape I.total st).level) :
      Agree (EndIn ks) (eraseLevels (M := M)).body
      (if sendsEnd st then (fun t : B32 => ({ (⟨r'.1, I.nextHalves P st, (nextShape I.total st).coin.map fun _ => I.nextCoin P st,
          level, none⟩ : Body F) with fin := some t } : Body F)) <$> endCall I I.me r.1 st.mine st.theirs
          ⟨r'.1, I.nextHalves P st, (nextShape I.total st).coin.map fun _ => I.nextCoin P st, level, none⟩
        else pure ⟨r'.1, I.nextHalves P st, (nextShape I.total st).coin.map fun _ => I.nextCoin P st, level, none⟩)
      (pure ⟨r'.1, I.nextHalves P st, (nextShape I.total st).coin.map fun _ => I.nextCoin P st,
        (nextShape I.total st).level, (nextShape I.total st).fin⟩) T := by
    by_cases he : sendsEnd st
    · rw [if_pos he]
      exact agree_end I _ hk _ _ _ _ _ _ fun t => by simp [eraseLevels, hl, nextShape, he]
    · rw [if_neg he]
      exact Agree.pure (by simp [eraseLevels, hl, nextShape, he])
  by_cases hl : sendsLevel st
  · simp only [if_pos hl, myLevel, map_bind, bind_assoc, map_pure, pure_bind]
    exact (Agree.of_avoids (avoids_end (plain_weights _).2)).bind fun r'' _ => tail _ _ (by simp [nextShape, hl])
  · simp only [if_neg hl, pure_bind]
    exact tail _ _ (by simp [nextShape, hl])

theorem accepts_levels {gs : Fin 6 → B64} (hg : replay T (I.digests P) = some gs)
    (hfin : ∀ t ∈ b.fin, T (.mac (I.seedC I.sid).exchangeMac (endIn I I.other gs st.mine st.theirs { b with fin := none })) =
      some t)
    (hpass : shapeOk I.total st b → b.level.isSome → (levelsIn st).length = 4 → ∀ w T', Extends T T' →
      replay T' (weightsOf ((I.seedD I.sid).coins I.other).1) = some w →
      (Check.Field.test F (otherFromPart P).1 (Check.Field.pair₂ F (I.secondTables st I.other).1 (I.secondTables st I.other).2.1
        (I.secondTables st I.other).2.2 w (fun i => (levelsIn st ++ [b.level.getD 0]).getD i 0)
        ((I.seedC I.sid).proof I.other 0) (points ((I.seedD I.sid).coins I.other))) ↔
      (I.gap P st J Q w).1 * vhat I st w = (I.gap P st J Q w).2)) :
    Agree (EndIn ks) id (I.accepts P st b) (mid.accepts I J P Q (eraseLevels.st st) ((eraseLevels (M := M)).body b)) T := by
  rw [accepts_eq]
  have hv : vhat I (eraseLevels.st st) = vhat I st := by
    funext w; unfold vhat; rw [secondTables_eq I (halvesOf_levels st)]
  simp only [mid, Play.shifted, Eraser.level_some, Eraser.levelsIn_len, Eraser.shapeOk_st,
    firstPart_st I P (eraseLevels.st st) st, gap_st I P (eraseLevels.st st) st, hv,
    coinOk_st I st b (eraseLevels (M := M)) rfl]
  refine (Agree.of_avoids (avoids_end (plain_digests I P).2)).bind fun r hr => ?_
  obtain rfl := mem_replay _ hg hr
  refine (Agree.of_avoids (avoids_end (plain_firstPart I P st).2)).bind fun r' hr' => ?_
  have h₁ := replayGrows _ _ _ _ hr'
  have tail (T' : Tab (Call.Reply F M)) (hT : Extends T T') (pass pass' : Prop) (hp : shapeOk I.total st b → (pass ↔ pass')) :
      Agree (EndIn ks) id ((match b.fin with
        | none => pure True
        | some t => (fun t' : B32 => t = t') <$> endCall I I.other gs st.mine st.theirs { b with fin := none }) >>= fun fin =>
        pure (shapeOk I.total st b ∧ I.firstOk r'.1 b ∧ I.coinOk st b ∧ pass ∧ fin))
      (pure (shapeOk I.total st b ∧ I.firstOk r'.1 ((eraseLevels (M := M)).body b) ∧ I.coinOk st b ∧ pass')) T' := by
    rcases hb : b.fin with _ | t
    · exact Agree.pure (propext ⟨fun ⟨h₁, h₂, h₃, h₄, _⟩ => ⟨h₁, h₂, h₃, (hp h₁).1 h₄⟩,
        fun ⟨h₁, h₂, h₃, h₄⟩ => ⟨h₁, h₂, h₃, (hp h₁).2 h₄, trivial⟩⟩)
    · refine Agree.replay_left (a := t = t) ?_ (Agree.pure (propext ⟨fun ⟨h₁, h₂, h₃, h₄, _⟩ => ⟨h₁, h₂, h₃, (hp h₁).1 h₄⟩,
        fun ⟨h₁, h₂, h₃, h₄⟩ => ⟨h₁, h₂, h₃, (hp h₁).2 h₄, rfl⟩⟩))
      rw [replay_map, endCall, ask', replay_call, hT _ _ (hfin t hb)]; rfl
  by_cases hl : b.level.isSome ∧ (levelsIn st).length = 4
  · simp only [if_pos hl, otherPasses, bind_assoc, pure_bind]
    refine (Agree.of_avoids (avoids_end (plain_weights _).2)).bind fun r'' hr'' => ?_
    have h₂ := extends_trans h₁ (replayGrows _ _ _ _ hr'')
    intro G
    refine (tail _ h₂ _ _ (fun hs => hpass hs hl.1 hl.2 _ _ h₂ (replayRecords _ _ _ (plain_weights _).1 _ hr'')) G).trans ?_
    simp only [lr, mean_lawWith_sample_seq, mean_pure, id]
  · simp only [if_neg hl, pure_bind]
    exact tail _ h₁ _ _ fun _ => Iff.rfl

/-! ## Halves and roundings -/
section Halves
variable (x : Sid → Seed F M) (y : ℕ → Vec 5 (ZMod 8))
theorem loc_blind : Inputs.loc { I with seedC := x, gOld := y } = I.loc := by
  funext P st s k c
  have i : (Inputs.indices { I with seedC := x, gOld := y } st s k c).1 = (I.indices st s k c).1 := by
    cases s <;> simp only [Inputs.indices]
  rw [Inputs.loc, Inputs.loc, i]
theorem firstPart_blind : Inputs.firstPart { I with seedC := x, gOld := y } = I.firstPart := by
  funext P st; unfold firstPart dealerTables; rw [loc_blind]; rfl
theorem dealerTables_blind : Inputs.dealerTables { I with seedC := x, gOld := y } = I.dealerTables := by
  funext P st; unfold dealerTables; rw [loc_blind]
theorem firstTables_blind : Inputs.firstTables { I with seedC := x, gOld := y } = I.firstTables := by
  funext P st; unfold firstTables; rw [loc_blind]
theorem nextHalves_zero : (I.nextHalves P st).map (fun _ => 0) = (nextShape I.total st).halves := by
  have : ∀ (l : List ℕ) (acc : List (Opening .commit)) (f : List (Opening .commit) → ℕ → Opening .commit),
      (l.foldl (fun acc o => acc ++ [f acc o]) acc).length = acc.length + l.length := fun l => by
    induction l with
    | nil => simp
    | cons o l ih => intro acc f; simp [ih]; omega
  refine List.ext_getElem (by simp [nextHalves, nextShape, this]) fun i _ _ => by simp [nextShape]
theorem next_halves :
    Agree (EndIn ks) (eraseHalves (M := M)).body (fresh.next I P st)
      (Play.dealer.next { I with seedC := x, gOld := y } P (eraseHalves.st st)) T := by
  simp only [fresh, Play.dealer, Play.shifted, Eraser.mine_nil, Eraser.sendsLevel_st, coinsIn_halves, Eraser.nextShape_st,
    nextCoin_st, firstPart_blind, firstPart_st I P (eraseHalves.st st) st]
  refine (Agree.of_avoids (avoids_end (plain_digests I P).2)).bind fun r _ => ?_
  refine (Agree.of_avoids (avoids_ite (avoids_map _ (avoids_end (plain_firstPart I P st).2)) (avoids_pure _))).bind fun r' _ => ?_
  refine (Agree.of_avoids (avoids_ite (avoids_end (plain_weights _).2) (avoids_pure _))).bind fun r'' _ => ?_
  exact Agree.pure (by simp only [eraseHalves, nextHalves_zero]; rfl)
theorem accepts_halves (x' : Sid → Seed F M) (y' : ℕ → Vec 5 (ZMod 8)) :
    Agree (EndIn ks) id (fresh.accepts I J P Q st b) (Play.dealer.accepts { I with seedC := x, gOld := y }
      { J with seedC := x', gOld := y' } P Q (eraseHalves.st st) ((eraseHalves (M := M)).body b)) T := by
  have hg : Inputs.gap { I with seedC := x, gOld := y } P (eraseHalves.st st) { J with seedC := x', gOld := y' } Q =
      I.gap P st J Q := by
    rw [gap_st _ _ _ st]; unfold Inputs.gap; rw [firstTables_blind]; rfl
  have hc : Inputs.coinOk { I with seedC := x, gOld := y } (eraseHalves.st st) ((eraseHalves (M := M)).body b) ↔ I.coinOk st b :=
    coinOk_st _ st b eraseHalves rfl
  have hs : shapeOk (Inputs.total { I with seedC := x, gOld := y }) (eraseHalves.st st) ((eraseHalves (M := M)).body b) ↔
      shapeOk I.total st b := Eraser.shapeOk_st ..
  simp only [fresh, Play.dealer, Play.shifted, Eraser.level_some, Eraser.levelsIn_len, hs, firstPart_blind,
    firstPart_st I P (eraseHalves.st st) st, hg, hc]
  exact Agree.of_avoids (avoids_bind (avoids_end (plain_digests I P).2) fun _ => avoids_bind
    (avoids_end (plain_firstPart I P st).2) fun _ => avoids_bind (avoids_ite (avoids_bind (avoids_end (plain_weights _).2)
      fun _ _ => avoids_pure _) (avoids_pure _)) fun _ => avoids_pure _)
end Halves

/-! ## Shapes alone -/
theorem next_all (I' : Inputs F M) (P' : Part F M) (hn : I'.total = I.total) (hk : ks (I.seedC I.sid).exchangeMac)
    (hg : (replay T (I.digests P)).isSome) (hf : (replay T (I.firstPart P st)).isSome)
    (hw : sendsLevel st → (replay T (weightsOf ((coinsIn st).getD 0 (0, 0)).1)).isSome) :
    Agree (EndIn ks) (eraseAll (M := M)).body (I.nextBody P st) (Play.quiet.next I' P' (eraseAll.st st)) T := by
  rw [nextBody_eq]
  obtain ⟨gs, hg⟩ := Option.isSome_iff_exists.1 hg
  obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 hf
  simp only [Play.quiet, Eraser.nextShape_st, hn]
  refine Agree.replay_left hg (Agree.replay_left (a := if st.mine = [] then some f else none) ?_ ?_)
  · split
    · rw [replay_map, hf]; rfl
    · rfl
  have tail (level : Option (LevelVals F)) (hl : level.map (fun _ => 0) = (nextShape I.total st).level) :
      Agree (EndIn ks) (eraseAll (M := M)).body
      (if sendsEnd st then (fun t : B32 => ({ (⟨if st.mine = [] then some f else none, I.nextHalves P st,
          (nextShape I.total st).coin.map fun _ => I.nextCoin P st, level, none⟩ : Body F) with fin := some t } : Body F)) <$>
          endCall I I.me gs st.mine st.theirs ⟨if st.mine = [] then some f else none, I.nextHalves P st,
          (nextShape I.total st).coin.map fun _ => I.nextCoin P st, level, none⟩
        else pure ⟨if st.mine = [] then some f else none, I.nextHalves P st,
          (nextShape I.total st).coin.map fun _ => I.nextCoin P st, level, none⟩)
      (pure (nextShape I.total st)) T := by
    have h₁ : (if st.mine = [] then some f else none).map (fun _ => (0 : F.E × FinalPair F)) = (nextShape I.total st).first := by
      simp only [nextShape]; split <;> rfl
    have h₂ : ((nextShape I.total st).coin.map fun _ => I.nextCoin P st).map (fun _ => (0 : F.E × F.E)) =
        (nextShape I.total st).coin := by simp only [nextShape]; split <;> rfl
    have h₃ := nextHalves_zero I P st
    by_cases he : sendsEnd st
    · rw [if_pos he]
      refine agree_end I _ hk _ _ _ _ _ _ fun t => ?_
      simp only [eraseAll, Body.shape, h₁, h₂]
      exact congr (congr (congr (congr (congrArg _ rfl) h₃) rfl) hl) (by simp [nextShape, he])
    · rw [if_neg he]
      refine Agree.pure ?_
      simp only [eraseAll, Body.shape, h₁, h₂]
      exact congr (congr (congr (congr (congrArg _ rfl) h₃) rfl) hl) (by simp [nextShape, he])
  by_cases hl : sendsLevel st
  · obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (hw hl)
    simp only [if_pos hl, myLevel, map_bind, bind_assoc, map_pure, pure_bind]
    exact Agree.replay_left hw (tail _ (by simp [nextShape, hl]))
  · simp only [if_neg hl, pure_bind]
    exact tail _ (by simp [nextShape, hl])

theorem accepts_all (I' J' : Inputs F M) (P' Q' : Part F M) (hn : I'.total = I.total) {gs : Fin 6 → B64}
    (hg : replay T (I.digests P) = some gs) {f : F.E × FinalPair F} (hf : replay T (I.firstPart P st) = some f)
    (hfin : ∀ t ∈ b.fin, T (.mac (I.seedC I.sid).exchangeMac (endIn I I.other gs st.mine st.theirs { b with fin := none })) =
      some t)
    (hpass : b.level.isSome → (levelsIn st).length = 4 → ∃ pass : Prop,
      replay T (I.otherPasses P st (levelsIn st ++ [b.level.getD 0])) = some pass ∧ (shapeOk I.total st b → pass))
    (hok : shapeOk I.total st b → I.firstOk f b ∧ I.coinOk st b) :
    Agree (EndIn ks) id (I.accepts P st b) (Play.quiet.accepts I' J' P' Q' (eraseAll.st st) ((eraseAll (M := M)).body b)) T := by
  rw [accepts_eq]
  simp only [Play.quiet, Eraser.shapeOk_st, hn]
  refine Agree.replay_left hg (Agree.replay_left hf ?_)
  have tail (pass : Prop) (hp : shapeOk I.total st b → pass) :
      Agree (EndIn ks) id ((match b.fin with
        | none => pure True
        | some t => (fun t' : B32 => t = t') <$> endCall I I.other gs st.mine st.theirs { b with fin := none }) >>= fun fin =>
        pure (shapeOk I.total st b ∧ I.firstOk f b ∧ I.coinOk st b ∧ pass ∧ fin))
      (pure (shapeOk I.total st b)) T := by
    rcases hb : b.fin with _ | t
    · exact Agree.pure (propext ⟨fun h => h.1, fun h => ⟨h, (hok h).1, (hok h).2, hp h, trivial⟩⟩)
    · refine Agree.replay_left (a := t = t) ?_ (Agree.pure (propext ⟨fun h => h.1, fun h => ⟨h, (hok h).1, (hok h).2, hp h, rfl⟩⟩))
      rw [replay_map, endCall, ask', replay_call, hfin t hb]; rfl
  by_cases hl : b.level.isSome ∧ (levelsIn st).length = 4
  · obtain ⟨pass, h₁, h₂⟩ := hpass hl.1 hl.2
    rw [if_pos hl]
    exact Agree.replay_left h₁ (tail _ h₂)
  · rw [if_neg hl, pure_bind]
    exact tail _ fun _ => trivial
end Nunatak.Engine.Honest
