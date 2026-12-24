import Graupel.Proof.Delivery.TieRunBase
import Graupel.Proof.Top.LiveBatch
open Graupel.Control
/-! # Graupel: steps B2 to B4 of the honest coordinator under fixed primitives, after the strings are drawn -/
noncomputable section
namespace Graupel.Luck.Tie
open Classical Finset Function Common Common.Threshold Graupel.Control Graupel.Live
variable {E : Evaluator} {F F' : Primitives E} {T N : ℕ} {C : Finset Party} {g : (z : Oracle) → z.Ans} {t : Task}
  (D : Dealt)

variable (F' T N) in
/-- The name of the task. -/
def tidOf (t : Task) : Digest := F'.hash (.task D.handle t)
variable (F' T N) in
/-- The opener of party j in step B1, for its string. -/
def openerOf (t : Task) (u : Party → Seed) (j : Party) : Opener :=
  coin F' (D.state E T N j).secrets (u j) .coinOpener ⟨tidOf F' D t, 0, 0⟩
variable (F' g T N) in
def commitOf (t : Task) (u : Party → Seed) (j : Party) : Digest × Digest := g (.coinCommit (tidOf F' D t) j (openerOf F' T N D t u j))
variable (F' g T N) in
def listOf (t : Task) (u : Party → Seed) : ByParty Digest := fun j => if j ∈ t.signers then some (commitOf F' T N g D t u j).1 else none
variable (F' T N) in
def openersOf (t : Task) (u : Party → Seed) : ByParty Opener := fun j => if j ∈ t.signers then some (openerOf F' T N D t u j) else none
variable (F' g T N) in
/-- The state after step B1: each signer has drawn its string and sent its commitment. -/
structure AfterB1 (t : Task) (u : Party → Seed) (r : ByParty Output) (w : Conf F T N) : Prop where
  shape : Shape D.table C 256 (Began t) w.log
  yes : ∀ j ∈ t.signers, r j = some (.coinCommitment (commitOf F' T N g D t u j).1) ∧
    w.state j = (D.state E T N j).put 0 (.coinCommitted t (u j) (tidOf F' D t) (openerOf F' T N D t u j) (commitOf F' T N g D t u j).1)
  no : ∀ j ∉ t.signers, r j = none
variable (F T N) in
/-- Steps B2 to B4. -/
def prepRest (t : Task) (r : ByParty Output) : Player F T N (Digest × Bodies) := do
  let l := t.signers.toList
  let r ← Control.round F T N 0 (.inr (.coinCommitments fun j => commitmentIn (r j))) l
  let r ← Control.round F T N 0 (.inr (.coinOpeners fun j => openerIn (r j))) l
  let x : Bodies := fun a => (∑ j, (((batchIn (r j)).2 a).map (·.2)).getD 0, fun j => ((batchIn (r j)).2 a).map (·.1))
  let _ ← Control.round F T N 0 (.inr (.bodies x)) l
  pure ((batchIn (l.head?.bind r)).1, x)
theorem prepare_eq : prepare F T N t = Control.round F T N 0 (.inl (.other (.inl t))) t.signers.toList >>= prepRest F T N t := rfl

variable (few : #C < T) (many : T ≤ #t.signers) (good : ∀ j ∈ t.signers, j.val < N ∧ j ∉ C)
include few many good
theorem serves_prepRest {u : Party → Seed} {r : ByParty Output} {w : Conf F T N} (h : AfterB1 F' T N g (C := C) D t u r w) :
    Serves F F' T N g (prepRest F T N t r) w fun y =>
      let blocks := blocksOf g E D.table t (tidOf F' D t) (listOf F' T N g D t u) (openersOf F' T N D t u)
      (¬ ∀ b ∈ blocks, E.passes b) ∨ Shape D.table C 640 (Began t) y.2.log ∧
        y.1.1 = batchId F' g D.table t (tidOf F' D t) (listOf F' T N g D t u) (openersOf F' T N D t u) ∧
        ∃ view, Live.Batch F' T N g D t y.1.1 y.1.2 blocks u ∧ ∀ j ∈ t.signers,
          Ready T N g D t y.1.1 view y.1.2 j (fun a => (Live.made F' T N g D t y.1.1 blocks u j a).map (·.1)) (y.2.state j) := by
  have bad j m := (good j m).2
  obtain ⟨j₀, m₀, head⟩ : ∃ j ∈ t.signers, t.signers.toList.head? = some j := by
    cases e : t.signers.toList with
    | nil => simp [toList_eq_nil.1 e] at many; omega
    | cons j l => exact ⟨j, mem_toList.1 (e ▸ .head _), rfl⟩
  have hr j m := (h.yes j m).1
  have hw j m := (h.yes j m).2
  have no := h.no
  have sh := h.shape
  unfold prepRest
  generalize eL : (fun j => commitmentIn (r j)) = L
  have hL j (m : j ∈ t.signers) : L j = some (commitOf F' T N g D t u j).1 := by
    rw [← eL]; exact congrArg commitmentIn (hr j m)
  have onL : On (· ∈ t.signers) L := on_of (fun j m => by rw [hL j m]; rfl) fun j m => by rw [← eL]; exact congrArg commitmentIn (no j m)
  have eL' : L = listOf F' T N g D t u := funext fun j => by
    by_cases m : j ∈ t.signers
    · rw [hL j m, listOf, if_pos m]
    · rw [← eL, listOf, if_neg m]; exact congrArg commitmentIn (no j m)
  refine Serves.bind (round_messageH (F' := F') (Q := fun j y => y = (.coinOpener (openerOf F' T N D t u j),
      State.put (w.state j) 0 (.coinOpened t (u j) (tidOf F' D t) (openerOf F' T N D t u j) L))) sh (by omega) bad
    fun j m => ⟨_, rfl, step_commitments (by rw [hw j m]; rfl) ⟨onL, by rw [hw j m]; exact hL j m⟩⟩) ?_
  rintro ⟨r, w'⟩ ⟨sh, yes, no, -⟩
  have hr j (m : j ∈ t.signers) : r j = some (.coinOpener (openerOf F' T N D t u j)) :=
    (yes j m).elim fun _ v => v.1.trans (congrArg (some ·.1) v.2.1)
  have hw' j (m : j ∈ t.signers) : w'.state j =
      State.put (w.state j) 0 (.coinOpened t (u j) (tidOf F' D t) (openerOf F' T N D t u j) L) :=
    (yes j m).elim fun _ v => congrArg (·.2) v.2.1
  have id' j (m : j ∈ t.signers) : (w'.state j).secrets = (D.state E T N j).secrets := by rw [hw' j m, hw j m]; rfl
  dsimp only at no sh ⊢
  generalize eo : (fun j => openerIn (r j)) = o
  have ho j (m : j ∈ t.signers) : o j = some (openerOf F' T N D t u j) := by rw [← eo]; exact congrArg openerIn (hr j m)
  have ono : On (· ∈ t.signers) o := on_of (fun j m => by rw [ho j m]; rfl) fun j m => by rw [← eo]; exact congrArg openerIn (no j m)
  have eo' : o = openersOf F' T N D t u := funext fun j => by
    by_cases m : j ∈ t.signers
    · rw [ho j m, openersOf, if_pos m]
    · rw [← eo, openersOf, if_neg m]; exact congrArg openerIn (no j m)
  generalize erid : batchId F' g D.table t (tidOf F' D t) L o = rid
  generalize eb : blocksOf g E D.table t (tidOf F' D t) L o = blocks
  have streams : ∀ b ∈ blocks, ∃ id, b = E.eval D.table (g (.streams id)) := by
    rw [← eb]; exact List.forall_mem_ofFn_iff.2 fun _ => ⟨_, rfl⟩
  have len : blocks.length = t.extra + 1 := by rw [← eb]; exact List.length_ofFn
  refine Serves.bind (round_messageH sh (by omega) bad fun j m => ⟨_, rfl, step_blocks (rid := rid) (blocks := blocks)
    (by rw [hw' j m]; rfl) ⟨ono, by rw [id' j m]; exact ho j m⟩ (fun i n => by rw [ho i n]; exact hL i n)
    (fun _ => by rw [hw' j m, hw j m]; rfl) (by rw [id' j m]; exact erid.symm) (by rw [id' j m]; exact eb.symm)⟩) ?_
  rintro ⟨r, w''⟩ ⟨sh, yes, no, -⟩
  by_cases passes : ∀ b ∈ blocks, E.passes b
  swap
  · exact sure_all _ fun _ => .inl (by rw [← eL', ← eo', eb]; exact passes)
  obtain ⟨k, ek⟩ : ∃ k, k = Live.made F' T N g D t rid blocks u := ⟨_, rfl⟩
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
  refine Serves.bind (round_messageH (Q := fun j y => y = (.done, (State.put (w''.state j) 0 .idle).store rid
      (.ready t (F'.hash (.bodies rid x)) x fun a => (k j a).map (·.1)))) sh (by omega) bad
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
  refine .inr ⟨sh.more (by omega) fun _ _ _ => id, by rw [← erid, eL', eo'], F'.hash (.bodies rid x), ?_, fun j m => ?_⟩
  · rw [← eL', ← eo', eb]; exact ⟨passes, streams, ek ▸ hx'⟩
  have e : v.state j = (State.put (w''.state j) 0 .idle).store rid (.ready t (F'.hash (.bodies rid x)) x fun a => (k j a).map (·.1)) :=
    (yes j m).elim fun _ u => congrArg (·.2) u.2.1
  dsimp only
  rw [e, ← eL', ← eo', eb, ← ek]
  refine ⟨same j m, by rw [hw'' j m, hw' j m, hw j m]; rfl, update_self .., fun a => by simpa using (hk j a).1, fun a y my => ?_⟩
  obtain ⟨z, mz, rfl⟩ := Option.map_eq_some_iff.1 my
  rw [hx a j m, mz]
  exact congrArg some ((hk j a).2 z mz)
end Graupel.Luck.Tie
