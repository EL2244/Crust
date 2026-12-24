import Refine.Graupel.Proof.DeliverOnline
/-! # The tests on the form of replies cost the honest run nothing -/
noncomputable section
namespace Refine.Graupel.Deliver
open Classical Finset Function Common Common.Threshold Rust _root_.Graupel _root_.Graupel.Control _root_.Graupel.Live
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {O : Table'} {t : Task} {msg : Bytes} {C : Finset Party} {I : Finset Attempt}

theorem live_eq (pk : PK) : (firstRounds F T N pk t I msg >>= lastRound' F T N t pk) =
    Control.round F T N 0 (.inl (.other (.inl t))) t.signers.toList >>= fun r =>
    Control.round F T N 0 (.inr (.coinCommitments fun j => commitmentIn (r j))) t.signers.toList >>= fun r =>
    Control.round F T N 0 (.inr (.coinOpeners fun j => openerIn (r j))) t.signers.toList >>= fun r =>
    liveOpen F T N t msg I pk (batchIn (t.signers.toList.head?.bind r)).1 fun a =>
      (∑ j, (((batchIn (r j)).2 a).map (·.2)).getD 0, fun j => ((batchIn (r j)).2 a).map (·.1)) := by
  simp only [firstRounds, requested, prepare, liveOpen, liveClose, picking, LawfulMonad.bind_assoc, map_eq_pure_bind, pure_bind]
  rfl

theorem live_le_spec (D : Dealt) {V} (hV : Encodes O D.table.pk msg V) (few : #C < T) (many : T ≤ #t.signers) (good : ∀ j ∈ t.signers, j.val < N ∧ j ∉ C)
    (any : I.Nonempty) (has : ∀ a ∈ I, t.Has a) :
    chance F T N O (strong F T N O msg D.table.pk) (firstRounds F T N D.table.pk t I msg >>= lastRound' F T N t D.table.pk) (D.start F C) ≤
      chance F T N O (listWin F T N O msg D.table.pk) (spec F T N O t msg V D.handle D.table.pk I) (D.start F C) := by
  have bad j m := (good j m).2
  obtain ⟨j₀, m₀, head⟩ : ∃ j ∈ t.signers, t.signers.toList.head? = some j := by
    cases e : t.signers.toList with
    | nil => simp [toList_eq_nil.1 e] at many; omega
    | cons j l => exact ⟨j, mem_toList.1 (e ▸ .head _), rfl⟩
  rw [live_eq]
  unfold spec
  generalize etid : F.hash (.task D.handle t) = tid
  refine chance_heard (round_all (cmd' := Began t) (shape_start D) (by omega) bad (fun _ _ _ => id) nofun
    (fun _ _ _ e => ⟨rfl, (Sum.inl.inj e).symm⟩) fun j m => ⟨_, rfl, step_start (tid := tid) rfl
      ⟨m, many, fun j m => (good j m).1⟩ etid.symm⟩) ?_
  rintro ⟨r, w⟩ ⟨sh, yes, no, -⟩
  have one j (m : j ∈ t.signers) : ∃ u : Seed × Opener, let c := (O (.coinCommit tid j u.2)).1
      r j = some (.coinCommitment c) ∧ w.state j = (D.state E T N j).put 0 (.coinCommitted t u.1 tid u.2 c) :=
    (yes j m).elim fun _ u => u.2.1.imp fun _ e => ⟨u.1.trans (congrArg (some ·.1) e), congrArg (·.2) e⟩
  choose! u hr hw using one
  refine .inr ⟨⟨fun j => (O (.coinCommit tid j (u j).2)).1, listed_of hr no⟩, ?_⟩
  rintro c e
  dsimp only at e no sh ⊢
  have hc j (m : j ∈ t.signers) : c j = (O (.coinCommit tid j (u j).2)).1 :=
    Output.coinCommitment.inj (Option.some.inj (((congrFun e j).trans (listed_in _ m)).symm.trans (hr j m)))
  rw [show (fun j => commitmentIn (r j)) = listed t c from e ▸ Match.listed_map _ commitmentIn]
  generalize eL : listed t c = L
  have hL j (m : j ∈ t.signers) : L j = some (O (.coinCommit tid j (u j).2)).1 := by rw [← eL, listed_in _ m, hc j m]
  have onL : On (· ∈ t.signers) L := on_of (fun j m => by rw [hL j m]; rfl) fun j m => by rw [← eL, listed_out _ m]
  refine chance_heard (round_message (Q := fun j y => y = (.coinOpener (u j).2, State.put (w.state j) 0
    (.coinOpened t (u j).1 tid (u j).2 L))) sh (by omega) bad
    fun j m => ⟨_, rfl, step_commitments (by rw [hw j m]; rfl) ⟨onL, by rw [hw j m]; exact hL j m⟩⟩) ?_
  clear yes no sh e hr
  rintro ⟨r, w'⟩ ⟨sh, yes, no, -⟩
  have hr j (m : j ∈ t.signers) : r j = some (.coinOpener (u j).2) := (yes j m).elim fun _ v => v.1.trans (congrArg (some ·.1) v.2.1)
  have hw' j (m : j ∈ t.signers) : w'.state j = State.put (w.state j) 0 (.coinOpened t (u j).1 tid (u j).2 L) :=
    (yes j m).elim fun _ v => congrArg (·.2) v.2.1
  have id' j (m : j ∈ t.signers) : (w'.state j).secrets = (D.state E T N j).secrets := by rw [hw' j m, hw j m]; rfl
  refine .inr ⟨⟨fun j => (u j).2, listed_of hr no, hc⟩, ?_⟩
  rintro o' ⟨e, -⟩
  dsimp only at e no sh ⊢
  have ho' j (m : j ∈ t.signers) : o' j = (u j).2 :=
    Output.coinOpener.inj (Option.some.inj (((congrFun e j).trans (listed_in _ m)).symm.trans (hr j m)))
  rw [show (fun j => openerIn (r j)) = listed t o' from e ▸ Match.listed_map _ openerIn]
  generalize eo : listed t o' = o
  have ho j (m : j ∈ t.signers) : o j = some (u j).2 := by rw [← eo, listed_in _ m, ho' j m]
  have ono : On (· ∈ t.signers) o := on_of (fun j m => by rw [ho j m]; rfl) fun j m => by rw [← eo, listed_out _ m]
  generalize erid : batchId F O D.table t tid L o = rid
  generalize eb : blocksOf O E D.table t tid L o = blocks
  have len : blocks.length = t.extra + 1 := by rw [← eb]; exact List.length_ofFn
  refine chance_heard (round_message sh (by omega) bad fun j m => ⟨_, rfl, step_blocks (rid := rid) (blocks := blocks)
    (by rw [hw' j m]; rfl) ⟨ono, by rw [id' j m]; exact ho j m⟩ (fun i n => by rw [ho i n]; exact hL i n)
    (fun _ => by rw [hw' j m, hw j m]; rfl) (by rw [id' j m]; exact erid.symm) (by rw [id' j m]; exact eb.symm)⟩) ?_
  clear yes no sh e hr
  rintro ⟨r, w''⟩ ⟨sh, yes, no, -⟩
  by_cases passes : ∀ b ∈ blocks, E.passes b
  swap
  · refine .inl (open_none m₀ _ fun a => ?_)
    obtain ⟨_, e', e, -⟩ := yes j₀ m₀
    rw [if_neg passes] at e
    dsimp only
    rw [show r j₀ = some .dropped from e'.trans (congrArg (some ·.1) e)]; rfl
  obtain ⟨k, ek⟩ : ∃ k, k = made F T N O D t rid blocks fun j => (u j).1 := ⟨_, rfl⟩
  have one j (m : j ∈ t.signers) : r j = some (.commitments rid fun a => (k j a).map (·.2)) ∧
      w''.state j = (State.put (w'.state j) 0 (.bound rid)).store rid (.committed t fun a => (k j a).map fun v => (v.1, v.2.1)) := by
    obtain ⟨_, e', e, -⟩ := yes j m
    rw [if_pos passes, id' j m] at e
    rw [ek]
    exact ⟨e'.trans (congrArg (some ·.1) e), congrArg (·.2) e⟩
  have hk j a : ((k j a).isSome ↔ t.Has a) ∧ ∀ v ∈ k j a, v.2.1 = (O (.wCommit rid a j v.1.opener)).1 := by
    refine ⟨?_, fun v e => ?_⟩
    · rw [ek, made, Option.isSome_map, Task.Has, isSome_getElem?, len]; omega
    · rw [ek, made] at e
      obtain ⟨b, -, rfl⟩ := Option.map_eq_some_iff.1 e
      exact committed_fits ..
  refine .inr ⟨⟨(rid, fun j a => (k j a).map (·.2)), listed_of (fun j m => (one j m).1) no,
    fun j a => by rw [Option.isSome_map]; exact (hk j a).1⟩, ?_⟩
  rintro ⟨rid', y⟩ ⟨e, -⟩
  dsimp only at e no sh ⊢
  have hy j (m : j ∈ t.signers) : rid' = rid ∧ y j = fun a => (k j a).map (·.2) :=
    Output.commitments.inj (Option.some.inj (((congrFun e j).trans (listed_in _ m)).symm.trans (one j m).1))
  obtain rfl := (hy j₀ m₀).1
  have ex : (fun a => (∑ j, (((batchIn (r j)).2 a).map (·.2)).getD 0, fun j => ((batchIn (r j)).2 a).map (·.1)) : Bodies) =
      collected t y := funext fun a => by
    have s1 := Match.sum_listed (t := t) (fun j => Output.commitments rid' (y j)) (fun r => (((batchIn r).2 a).map (·.2)).getD 0) rfl
    have s2 := Match.listed_map (t := t) (fun j => Output.commitments rid' (y j)) fun r => ((batchIn r).2 a).map (·.1)
    have s3 (j) : ((y j a).map (·.2)).getD 0 = (y j a).elim 0 (·.2) := by cases y j a <;> rfl
    rw [e]
    simp only [collected, s1, s2]
    simp only [batchIn, s3, Option.map_none]
  rw [ex, head, Option.bind_some, (one j₀ m₀).1]
  refine open_le D (k := k) hV bad any has sh (fun j m => by rw [(one j m).2]; exact id' j m)
    (fun j m => by rw [(one j m).2, hw' j m, hw j m]; exact ⟨rfl, rfl⟩) (fun j m => by rw [(one j m).2]; exact update_self ..)
    (fun j _ => hk j) (fun a j m => ?_) (fun a j m => if_neg m) fun a out => sum_eq_zero fun j m => ?_
  · rw [collected]; dsimp only; rw [if_pos m, (hy j m).2, Option.map_map]; rfl
  · rw [(hy j m).2]; dsimp only
    rw [Option.not_isSome_iff_eq_none.1 (mt (hk j a).1.1 out)]; rfl
end Refine.Graupel.Deliver
