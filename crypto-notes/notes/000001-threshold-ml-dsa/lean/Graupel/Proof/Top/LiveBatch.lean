import Graupel.Proof.Top.LiveStep
import Graupel.Witness.Run
/-! # Graupel: the honest run up to step W1, with the exact values that the signers keep -/
noncomputable section
namespace Graupel.Live
open Classical Finset Function Common Common.Threshold Graupel.Control
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {C : Finset Party} {g : (z : Oracle) → z.Ans}
  {t : Task} {I : Finset Attempt} {msg : Bytes} (D : Dealt)

variable (F g T N) in
/-- What party j makes of attempt a in step B4, from its string u j. -/
def made (t : Task) (rid : Digest) (blocks : List E.Block) (u : Party → Seed) (j : Party) (a : Attempt) :
    Option (Kept E × Digest × Rounded) :=
  blocks[a.val / 7]?.map (committed F g (D.state E T N j).secrets t.signers (u j) rid a)
variable (F g T N) in
/-- The blocks pass, and the bodies are the sums of what the signers made. -/
structure Batch (t : Task) (rid : Digest) (x : Bodies) (blocks : List E.Block) (u : Party → Seed) : Prop where
  (passes : ∀ b ∈ blocks, E.passes b) (streams : ∀ b ∈ blocks, ∃ id, b = E.eval D.table (g (.streams id)))
  (bodies : ∀ a, (x a).1 = ∑ j ∈ t.signers, ((made F T N g D t rid blocks u j a).map (·.2.2)).getD 0)
variable (g) in
/-- Some block fails, and no signer holds a batch. -/
def Failed (t : Task) (w : Conf F T N) : Prop :=
  (∃ id, ¬ E.passes (E.eval D.table (g (.streams id)))) ∧ ∀ j ∈ t.signers, Stuck (w.state j)
variable (few : #C < T) (many : T ≤ #t.signers) (good : ∀ j ∈ t.signers, j.val < N ∧ j ∉ C)
include few many good
theorem plays_batch : Plays g (prepare F T N t) (D.start F C) fun r => Failed g D t r.2 ∨ Shape D.table C 640 (Began t) r.2.log ∧
    ∃ view blocks u, Batch F T N g D t r.1.1 r.1.2 blocks u ∧ ∀ j ∈ t.signers,
      Ready T N g D t r.1.1 view r.1.2 j (fun a => (made F T N g D t r.1.1 blocks u j a).map (·.1)) (r.2.state j) := by
  have bad j m := (good j m).2
  obtain ⟨j₀, m₀, head⟩ : ∃ j ∈ t.signers, t.signers.toList.head? = some j := by
    cases e : t.signers.toList with
    | nil => simp [toList_eq_nil.1 e] at many; omega
    | cons j l => exact ⟨j, mem_toList.1 (e ▸ .head _), rfl⟩
  unfold prepare
  refine Plays.bind (round_all (cmd' := Began t) (shape_start D) (by omega) bad (fun _ _ _ => id) nofun
    (fun _ _ _ e => ⟨rfl, (Sum.inl.inj e).symm⟩) fun j m => ⟨_, rfl, step_start (tid := F.hash (.task D.handle t)) rfl
      ⟨m, many, fun j m => (good j m).1⟩ rfl⟩) ?_
  rintro ⟨r, w⟩ ⟨sh, yes, no, -⟩
  have one j (m : j ∈ t.signers) : ∃ u : Seed × Opener, let c := (g (.coinCommit (F.hash (.task D.handle t)) j u.2)).1
      r j = some (.coinCommitment c) ∧
        w.state j = (D.state E T N j).put 0 (.coinCommitted t u.1 (F.hash (.task D.handle t)) u.2 c) :=
    (yes j m).elim fun _ u => u.2.1.imp fun _ e => ⟨u.1.trans (congrArg (some ·.1) e), congrArg (·.2) e⟩
  choose! u hr hw using one
  dsimp only at no sh ⊢
  generalize eL : (fun j => commitmentIn (r j)) = L
  have hL j (m : j ∈ t.signers) : L j = some (g (.coinCommit (F.hash (.task D.handle t)) j (u j).2)).1 := by
    rw [← eL]; exact congrArg commitmentIn (hr j m)
  have onL : On (· ∈ t.signers) L := on_of (fun j m => by rw [hL j m]; rfl) fun j m => by rw [← eL]; exact congrArg commitmentIn (no j m)
  refine Plays.bind (round_message (Q := fun j y => y = (.coinOpener (u j).2, State.put (w.state j) 0 (.coinOpened t (u j).1 _ (u j).2 L)))
    sh (by omega) bad
    fun j m => ⟨_, rfl, step_commitments (by rw [hw j m]; rfl) ⟨onL, by rw [hw j m]; exact hL j m⟩⟩) ?_
  rintro ⟨r, w'⟩ ⟨sh, yes, no, -⟩
  have hr j (m : j ∈ t.signers) : r j = some (.coinOpener (u j).2) := (yes j m).elim fun _ v => v.1.trans (congrArg (some ·.1) v.2.1)
  have hw' j (m : j ∈ t.signers) : w'.state j = State.put (w.state j) 0 (.coinOpened t (u j).1 (F.hash (.task D.handle t)) (u j).2 L) :=
    (yes j m).elim fun _ v => congrArg (·.2) v.2.1
  have id' j (m : j ∈ t.signers) : (w'.state j).secrets = (D.state E T N j).secrets := by rw [hw' j m, hw j m]; rfl
  dsimp only at no sh ⊢
  generalize eo : (fun j => openerIn (r j)) = o
  have ho j (m : j ∈ t.signers) : o j = some (u j).2 := by rw [← eo]; exact congrArg openerIn (hr j m)
  have ono : On (· ∈ t.signers) o := on_of (fun j m => by rw [ho j m]; rfl) fun j m => by rw [← eo]; exact congrArg openerIn (no j m)
  generalize erid : batchId F g D.table t (F.hash (.task D.handle t)) L o = rid
  generalize eb : blocksOf g E D.table t (F.hash (.task D.handle t)) L o = blocks
  have streams : ∀ b ∈ blocks, ∃ id, b = E.eval D.table (g (.streams id)) := by
    rw [← eb]; exact List.forall_mem_ofFn_iff.2 fun _ => ⟨_, rfl⟩
  have len : blocks.length = t.extra + 1 := by rw [← eb]; exact List.length_ofFn
  refine Plays.bind (round_message sh (by omega) bad fun j m => ⟨_, rfl, step_blocks (rid := rid) (blocks := blocks)
    (by rw [hw' j m]; rfl) ⟨ono, by rw [id' j m]; exact ho j m⟩ (fun i n => by rw [ho i n]; exact hL i n)
    (fun _ => by rw [hw' j m, hw j m]; rfl) (by rw [id' j m]; exact erid.symm) (by rw [id' j m]; exact eb.symm)⟩) ?_
  rintro ⟨r, w''⟩ ⟨sh, yes, no, -⟩
  by_cases passes : ∀ b ∈ blocks, E.passes b
  swap
  · refine Plays.bind (round_stuck (.inl rfl) (fun _ _ e => by cases Option.some.inj e) _ _) fun v stuck => .inl ⟨?_, fun j m => stuck j ?_⟩
    · obtain ⟨b, mb, fails⟩ := not_forall₂.1 passes |>.imp fun _ => id
      obtain ⟨id, rfl⟩ := streams b mb
      exact ⟨id, fails⟩
    · obtain ⟨_, -, e, -⟩ := yes j m
      rw [if_neg passes] at e
      rw [show w''.state j = _ from congrArg (·.2) e, hw' j m, hw j m]
      exact ⟨rfl, rfl, fun _ => rfl⟩
  obtain ⟨k, ek⟩ : ∃ k, k = made F T N g D t rid blocks fun j => (u j).1 := ⟨_, rfl⟩
  have one j (m : j ∈ t.signers) : r j = some (.commitments rid fun a => (k j a).map (·.2)) ∧
      w''.state j = (State.put (w'.state j) 0 (.bound rid)).store rid (.committed t fun a => (k j a).map fun v => (v.1, v.2.1)) := by
    obtain ⟨_, e', e, -⟩ := yes j m
    rw [if_pos passes, id' j m] at e
    rw [ek]
    exact ⟨e'.trans (congrArg (some ·.1) e), congrArg (·.2) e⟩
  have hk j a : ((k j a).isSome ↔ t.Has a) ∧ ∀ v ∈ k j a, v.2.1 = (g (.wCommit rid a j v.1.opener)).1 := by
    refine ⟨?_, fun v e => ?_⟩
    · rw [ek, made, Option.isSome_map, Task.Has, isSome_getElem?, len]; omega
    · rw [ek, made] at e
      obtain ⟨b, -, rfl⟩ := Option.map_eq_some_iff.1 e
      exact committed_fits ..
  have hw'' j m := (one j m).2
  dsimp only at no sh ⊢
  have hy j (m : j ∈ t.signers) : batchIn (r j) = (rid, fun a => (k j a).map (·.2)) := congrArg batchIn (one j m).1
  have hn j (m : j ∉ t.signers) : batchIn (r j) = (0, fun _ => none) := congrArg batchIn (no j m)
  rw [head, Option.bind_some, hy j₀ m₀]
  generalize ex : (fun a => (∑ j, (((batchIn (r j)).2 a).map (·.2)).getD 0, fun j => ((batchIn (r j)).2 a).map (·.1)) : Bodies) = x
  have hx a j (m : j ∈ t.signers) : (x a).2 j = (k j a).map (·.2.1) := by simp [← ex, hy j m, Function.comp_def]
  have hx' a : (x a).1 = ∑ j ∈ t.signers, ((k j a).map (·.2.2)).getD 0 := by
    rw [← ex]
    dsimp only
    refine (sum_subset (subset_univ t.signers) fun i _ n => ?_).symm.trans (sum_congr rfl fun i n => ?_)
    · rw [hn i n]; rfl
    · rw [hy i n]; dsimp only; rw [Option.map_map]; rfl
  have same j (m : j ∈ t.signers) : (w''.state j).secrets = (D.state E T N j).secrets := by rw [hw'' j m]; exact id' j m
  refine Plays.bind (round_message (Q := fun j y => y = (.done, (State.put (w''.state j) 0 .idle).store rid
      (.ready t (F.hash (.bodies rid x)) x fun a => (k j a).map (·.1)))) sh (by omega) bad
    fun j m => ⟨_, rfl, (step_bodies (t := t) (kept := fun a => (k j a).map fun v => (v.1, v.2.1)) (by rw [hw'' j m]; rfl)
      (by rw [hw'' j m]; exact update_self ..) fun a => ⟨fun i => ?_, ?_⟩).mono (by simp [Function.comp_def])⟩) ?_
  · by_cases n : i ∈ t.signers
    · simp [hx a i n, (hk i a).1, n]
    · simp [← ex, hn i n, n]
  · rw [same j m]
    cases e : k j a with
    | some v => exact (hx a j m).trans (by rw [e]; rfl)
    | none =>
      have out : ¬ t.Has a := fun h => by simpa [e] using (hk j a).1.2 h
      show (x a).1 = 0
      rw [hx' a]
      exact sum_eq_zero fun i _ => by simp [Option.not_isSome_iff_eq_none.1 (mt (hk i a).1.1 out)]
  rintro ⟨r, v⟩ ⟨sh, yes, -, -⟩
  refine .inr ⟨sh.more (by omega) fun _ _ _ => id, F.hash (.bodies rid x), blocks, fun j => (u j).1, ⟨passes, streams, ek ▸ hx'⟩,
    fun j m => ?_⟩
  have e : v.state j = (State.put (w''.state j) 0 .idle).store rid (.ready t (F.hash (.bodies rid x)) x fun a => (k j a).map (·.1)) :=
    (yes j m).elim fun _ u => congrArg (·.2) u.2.1
  dsimp only
  rw [e, ← ek]
  refine ⟨same j m, by rw [hw'' j m, hw' j m, hw j m]; rfl, update_self .., fun a => by simpa using (hk j a).1, fun a y my => ?_⟩
  obtain ⟨z, mz, rfl⟩ := Option.map_eq_some_iff.1 my
  rw [hx a j m, mz]
  exact congrArg some ((hk j a).2 z mz)

variable (any : I.Nonempty) (has : ∀ a ∈ I, t.Has a)
include any has
theorem plays_request : Plays g (requested F T N D.table.pk t I msg t.signers.toList) (D.start F C) fun r => Failed g D t r.2 ∨
    Shape D.table C 768 (Asked T N D.table.pk t r.1.1.1 I msg t.signers) r.2.log ∧ (∀ j ∉ t.signers, r.1.2 j = none) ∧
    ∃ view blocks u, Batch F T N g D t r.1.1.1 r.1.1.2 blocks u ∧ ∀ j ∈ t.signers, Opened F T N g D t I msg r.1.1.1 view r.1.1.2 j
      (fun a => if a ∈ I then (made F T N g D t r.1.1.1 blocks u j a).map (·.1) else none) (r.1.2 j) r.2 := by
  refine (plays_batch D few many good).bind ?_
  rintro ⟨⟨rid, x⟩, w⟩ (failed | ⟨sh, view, blocks, u, batch, h⟩)
  · refine Plays.map (Sure.mono (round_stuck (.inr rfl) (fun p _ e => ?_) _ _) fun v stuck =>
      .inl ⟨failed.1, fun j m => stuck j (failed.2 j m)⟩)
    simp only [input, request] at e
    split_ifs at e; cases e
  dsimp only at sh h batch ⊢
  refine Plays.map (Sure.mono (round_all (cmd' := Asked T N D.table.pk t rid I msg t.signers) sh (by omega) (fun j m => (good j m).2)
    (fun _ _ _ u => by cases u.1) (fun _ _ _ => .inl) (fun _ m _ e => .inr ⟨m, (Sum.inl.inj e).symm⟩)
    fun j m => ⟨.sign t.signers rid I msg, by rw [(h j m).secrets]; exact if_pos rfl, step_sign (μ := digestOf g D.table.pk msg)
      (h j m).idle (h j m).batch ⟨any, fun a u => ((h j m).has a).2 (has a u)⟩ (by rw [(h j m).secrets]; rfl) rfl⟩) ?_)
  rintro ⟨r, v⟩ ⟨sh, yes, no, -⟩
  refine .inr ⟨sh, no, F.hash (.request view I (digestOf g D.table.pk msg)), blocks, u, batch, fun j m => ?_⟩
  obtain ⟨_, e, q, ev⟩ := yes j m
  obtain ⟨rfl, q'⟩ := Prod.mk.inj q
  dsimp only at q' e ev ⊢
  refine ⟨by rw [q']; exact (h j m).secrets, by rw [q']; exact ⟨_, _, _, _, update_self ..⟩, by rw [q']; rfl,
    fun a => ?_, fun a y u => ?_, by rw [(h j m).secrets] at e; exact e, j, rfl, 1, ⟨_, _, ev⟩, _, _, _, ev, .head _⟩
  · by_cases u : a ∈ I
    · rw [if_pos u, (h j m).has a]; exact iff_of_true (has a u) u
    · simp [u]
  · exact (h j m).fit a y (by split_ifs at u; exacts [u, nomatch u])
end Graupel.Live
