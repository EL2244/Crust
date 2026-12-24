import Graupel.Resets.Witness.CopyRefused
/-! # Graupel under copies: an honest batch on chosen strings, for fixed answers of the oracles -/
noncomputable section
namespace Graupel.Resets.Counts
open Classical Finset Function Common Graupel.Control Graupel.Resets.Copy
variable {E : Evaluator} {F : Primitives E} {T N r : ℕ} {C S : Finset Party} {g : (z : Oracle) → z.Ans}
  {w : World E} {t : Task} {σ : Party → Seed} {D : Dealt} {j : Party} {q c : Process E} {b : Party → Process E}
  {extra : List (Process E)} {rid view : Digest} {I : Finset Attempt} {msg : Bytes} {x : Bodies} {i : Input} {y : Output × State E}

/-! ## Moves on the first processes and on one copy -/
theorem acts_round {Q : Party → Output → Process E → Prop} (e : w.procs = t.signers.toList.map b ++ extra) (sub : S ⊆ t.signers)
    (h : ∀ j ∈ S, Takes ((b j).past.map (·.run)) r i ∧
      Sure (answers F g (b j).state.secrets.keys) (step (b j).state r i) fun y => Q j y.1 ((b j).after r i y)) :
    Acts F C g (round t r i S) w fun z => ∃ b', z.2.procs = t.signers.toList.map b' ++ extra ∧
      (∀ j ∈ S, ∃ o, z.1 j = some o ∧ Q j o (b' j)) ∧ ∀ j ∉ S, z.1 j = none ∧ b' j = b j := by
  refine Sure.mono (acts_feeds t.signers.nodup_toList (pre := []) (slot_zero t) S.nodup_toList
    (fun _ m => mem_toList.2 (sub (mem_toList.1 m))) e fun j m => h j (mem_toList.1 m)) ?_
  rintro _ ⟨y, hy, rfl⟩
  refine ⟨_, rfl, fun j m => ⟨(y j).1, if_pos (mem_toList.2 m), ?_⟩, fun j m => ⟨if_neg (mt mem_toList.1 m), if_neg (mt mem_toList.1 m)⟩⟩
  rw [if_pos (mem_toList.2 m)]
  exact hy j (mem_toList.2 m)
theorem acts_twin (e : w.procs = t.signers.toList.map b ++ []) (m : j ∈ t.signers) :
    Acts F C g (call (Move.copy (slot t 0 j))) w fun z => z.2.procs = t.signers.toList.map b ++ [b j] := by
  refine Sure.mono (acts_copy (q := b j) ?_) fun _ u => by rw [u]; simp [e]
  rw [e, slot_zero (α := Process E)]
  exact laid_get [] [] b (mem_toList.2 m)
theorem acts_extra {Q : Process E → Prop} (e : w.procs = t.signers.toList.map b ++ [c]) (h : Takes (c.past.map (·.run)) r i ∧
      Sure (answers F g c.state.secrets.keys) (step c.state r i) fun y => Q (c.after r i y)) :
    Acts F C g (call (Move.feed #t.signers r i)) w fun z => ∃ c', z.2.procs = t.signers.toList.map b ++ [c'] ∧ Q c' := by
  refine Sure.mono (acts_feed (q := c) (by simp [e]) h.1 h.2) ?_
  rintro _ ⟨y, u, rfl⟩
  exact ⟨_, by simp [e], u⟩

/-! ## The states of a process -/
variable (T N t σ D j q) in
/-- The process has the start of signer j, and it has taken no request. -/
structure Calm : Prop where
  (root : Root T N t D j q) (start : q.start = ⟨j, σ j, t⟩) (quiet : ∀ e ∈ q.past, ∀ S rid I m, e.input ≠ .sign S rid I m)
theorem Calm.after (h : Calm T N t σ D j q) (f : Frame q.state 0 y) (no : ∀ S rid I m, i ≠ .sign S rid I m) :
    Calm T N t σ D j (q.after 0 i y) := by
  refine ⟨h.root.after f, (after_start ..).trans h.start, fun e m => ?_⟩
  rcases after_past q 0 i y with v | v <;> rw [v] at m
  exacts [h.quiet e m, (List.mem_cons.1 m).elim (fun e => e ▸ no) (h.quiet e)]
variable (T N t σ D j q rid x) in
/-- The process has committed, and the bodies x pass its test. -/
structure Waits : Prop where
  (calm : Calm T N t σ D j q) (run : q.state.run 0 = .bound rid)
  (batch : ∃ kept, q.state.batch rid = some (.committed t kept) ∧ (∀ a, t.Has a → (kept a).isSome) ∧
    ∀ a, On (fun j => j ∈ t.signers ∧ t.Has a) (x a).2 ∧ (kept a).elim ((x a).1 = 0) fun v => (x a).2 j = some v.2)
theorem Waits.bump (h : Waits T N t σ D j q rid x) : Waits T N t σ D j q rid (bump x) := by
  obtain ⟨kept, e, has, ok⟩ := h.batch
  refine ⟨h.calm, h.run, kept, e, has, fun a => ?_⟩
  by_cases z : a = 0
  · subst z
    obtain ⟨v, e⟩ := Option.isSome_iff_exists.1 (has 0 (by simp [Task.Has]))
    have := ok 0
    rw [e] at this ⊢
    exact this
  · rw [Counts.bump, update_of_ne z]; exact ok a
variable (T N t σ D j q rid view) in
/-- The process holds the batch on the view, with all its attempts. -/
structure Holds : Prop where
  (calm : Calm T N t σ D j q) (batch : ∃ x kept, q.state.batch rid = some (.ready t view x kept) ∧ ∀ a, t.Has a → (kept a).isSome)
theorem Waits.step (h : Waits T N t σ D j q rid x) : Takes (q.past.map (·.run)) 0 (.bodies x) ∧
    Sure (answers F g q.state.secrets.keys) (step q.state 0 (.bodies x))
      fun y => Holds T N t σ D j (q.after 0 (.bodies x) y) rid (F.hash (.bodies rid x)) := by
  obtain ⟨kept, e, has, ok⟩ := h.batch
  refine ⟨trivial, ((step_frame ..).and (step_bodies h.run e (by rw [h.calm.root.secrets]; exact ok))).mono fun y u =>
    ⟨h.calm.after u.1 nofun, x, fun a => (kept a).map (·.1), ?_, fun a v => by simpa using has a v⟩⟩
  rw [after_state u.1.refused, u.2]
  exact update_self ..
variable (F g D t rid I msg view q) in
/-- The process q' is q after it opened on the request for msg in run 1. -/
def Asked (q' : Process E) : Prop := q'.start = q.start ∧ ∃ e, q'.past = e :: q.past ∧ e.run = 1 ∧
  e.input = .sign t.signers rid I msg ∧ ∃ u v, e.output = .openers (F.hash (.request view I (digestOf g D.table.pk msg))) u v
theorem Holds.step (h : Holds T N t σ D j q rid view) (any : I.Nonempty) (has : ∀ a ∈ I, t.Has a) :
    Takes (q.past.map (·.run)) 1 (.sign t.signers rid I msg) ∧ Sure (answers F g q.state.secrets.keys)
      (step q.state 1 (.sign t.signers rid I msg)) fun y => Asked F g t D q rid view I msg (q.after 1 (.sign t.signers rid I msg) y) := by
  obtain ⟨x, kept, e, all⟩ := h.batch
  refine ⟨h.calm.root.takes one_ne_zero, (step_sign (μ := digestOf g D.table.pk msg) (h.calm.root.idle 1 one_ne_zero) e
    ⟨any, fun a u => all a (has a u)⟩ (by rw [h.calm.root.secrets]; rfl) rfl).mono ?_⟩
  rintro _ rfl
  rw [after_eq (by nofun)]
  exact ⟨rfl, _, rfl, rfl, rfl, _, _, rfl⟩

/-! ## Steps B1 to B4 -/
theorem acts_commit (passes : ∀ id, E.passes (E.eval D.table (g (.streams id)))) (few : #C < T) (many : T ≤ #t.signers)
    (good : ∀ j ∈ t.signers, j.val < N ∧ j ∉ C) : Acts F C g (commit t σ) (first E T N D) fun z =>
      ∃ b, z.2.procs = t.signers.toList.map b ++ [] ∧ ∀ j ∈ t.signers, Waits T N t σ D j (b j) z.1.1 z.1.2 := by
  obtain ⟨j₀, m₀, head⟩ : ∃ j ∈ t.signers, t.signers.toList.head? = some j := by
    cases e : t.signers.toList with
    | nil => simp [toList_eq_nil.1 e] at many; omega
    | cons j l => exact ⟨j, mem_toList.1 (e ▸ .head _), rfl⟩
  unfold commit
  refine (acts_starts (ok := fun j s => s = σ j) D many good fun _ _ _ h => h _ rfl).bind ?_
  rintro _ ⟨u, hu, rfl⟩
  dsimp only
  generalize eL : (fun j => commitmentIn _) = L
  have hL j (m : j ∈ t.signers) : L j = some (g (.coinCommit (F.hash (.task D.handle t)) j (u j).2)).1 := by
    rw [← eL]; dsimp only; rw [if_pos m]; rfl
  have onL : On (· ∈ t.signers) L := on_of (fun j m => by rw [hL j m]; rfl) fun j m => by rw [← eL]; dsimp only; rw [if_neg m]; rfl
  refine (acts_round (Q := fun j o q => o = .coinOpener (u j).2 ∧ Calm T N t σ D j q ∧ q.state = (begun F T N g D t j (u j)).state.put 0
    (.coinOpened t (u j).1 (F.hash (.task D.handle t)) (u j).2 L)) (List.append_nil _).symm subset_rfl fun j m =>
    ⟨by exact trivial, ((step_frame ..).and (step_commitments rfl ⟨onL, hL j m⟩)).mono fun y v => ⟨congrArg (·.1) v.2,
      Calm.after ⟨root_begun _, hu j m ▸ rfl, nofun⟩ v.1 nofun, (after_state v.1.refused).trans (congrArg (·.2) v.2)⟩⟩).bind ?_
  rintro ⟨r, w⟩ ⟨b, e, yes, no⟩
  have hr j (m : j ∈ t.signers) : r j = some (.coinOpener (u j).2) := (yes j m).elim fun _ v => v.1.trans (congrArg some v.2.1)
  have calm j (m : j ∈ t.signers) := (yes j m).elim fun _ v => v.2.2.1
  have hb j (m : j ∈ t.signers) := (yes j m).elim fun _ v => v.2.2.2
  dsimp only at e no ⊢
  generalize eo : (fun j => openerIn (r j)) = o
  have ho j (m : j ∈ t.signers) : o j = some (u j).2 := by rw [← eo]; exact congrArg openerIn (hr j m)
  have ono : On (· ∈ t.signers) o := on_of (fun j m => by rw [ho j m]; rfl) fun j m => by rw [← eo]; exact congrArg openerIn (no j m).1
  generalize erid : batchId F g D.table t (F.hash (.task D.handle t)) L o = rid
  refine (acts_round (Q := fun j o q => Calm T N t σ D j q ∧ ∃ k : ByAttempt (Kept E × Digest × Rounded),
    o = .commitments rid (fun a => (k a).map (·.2)) ∧ q.state.run 0 = .bound rid ∧
      q.state.batch rid = some (.committed t fun a => (k a).map fun v => (v.1, v.2.1)) ∧ ∀ a, (k a).isSome ↔ t.Has a)
    e subset_rfl fun j m => ⟨by exact trivial, ((step_frame ..).and (step_openers (rid := rid) (by rw [hb j m]; rfl)
      ⟨ono, by rw [(calm j m).root.secrets]; exact ho j m⟩ (fun i n => by rw [ho i n]; exact hL i n)
      (by rw [(calm j m).root.secrets]; exact passes) (fun _ => by rw [hb j m]; rfl)
      (by rw [(calm j m).root.secrets]; exact erid.symm))).mono ?_⟩).bind ?_
  · rintro _ ⟨f, k, rfl, hk⟩
    refine ⟨(calm j m).after f nofun, k, rfl, ?_, ?_, fun a => (hk a).1⟩ <;> rw [after_state f.refused]
    exacts [rfl, update_self ..]
  rintro ⟨r, w⟩ ⟨b, e, yes, no⟩
  have one j (m : j ∈ t.signers) : ∃ k : ByAttempt (Kept E × Digest × Rounded), Calm T N t σ D j (b j) ∧
      r j = some (.commitments rid fun a => (k a).map (·.2)) ∧ (b j).state.run 0 = .bound rid ∧
      (b j).state.batch rid = some (.committed t fun a => (k a).map fun v => (v.1, v.2.1)) ∧ ∀ a, (k a).isSome ↔ t.Has a :=
    (yes j m).elim fun _ v => v.2.2.imp fun _ u => ⟨v.2.1, v.1.trans (congrArg some u.1), u.2⟩
  choose! k calm hr run batch hk using one
  have hy j (m : j ∈ t.signers) : batchIn (r j) = (rid, fun a => (k j a).map (·.2)) := congrArg batchIn (hr j m)
  have hn j (m : j ∉ t.signers) : batchIn (r j) = (0, fun _ => none) := congrArg batchIn (no j m).1
  refine ⟨b, e, fun j m => ?_⟩
  dsimp only
  rw [head, Option.bind_some, hy j₀ m₀]
  refine ⟨calm j m, run j m, _, batch j m, fun a v => by simpa using (hk j m a).2 v, fun a => ⟨fun i => ?_, ?_⟩⟩
  · by_cases n : i ∈ t.signers
    · simp [hy i n, hk i n a, n]
    · simp [hn i n, n]
  · cases e : k j a with
    | some v => simp [hy j m, e]
    | none =>
      have out : ¬ t.Has a := fun h => by simpa [e] using (hk j m a).2 h
      simp only [Option.map_none, Option.elim_none]
      refine sum_eq_zero fun i _ => ?_
      by_cases n : i ∈ t.signers
      · simp [hy i n, Option.not_isSome_iff_eq_none.1 (mt (hk i n a).1 out)]
      · simp [hn i n]
theorem acts_bodies (e : w.procs = t.signers.toList.map b ++ extra) (h : ∀ j ∈ t.signers, Waits T N t σ D j (b j) rid x) :
    Acts F C g (round t 0 (.bodies x) t.signers) w fun z => ∃ b', z.2.procs = t.signers.toList.map b' ++ extra ∧
      ∀ j ∈ t.signers, Holds T N t σ D j (b' j) rid (F.hash (.bodies rid x)) :=
  Sure.mono (acts_round (Q := fun j _ q => Holds T N t σ D j q rid (F.hash (.bodies rid x))) e subset_rfl fun j m => (h j m).step)
    fun _ ⟨b', e, yes, _⟩ => ⟨b', e, fun j m => (yes j m).elim fun _ u => u.2⟩
theorem acts_asked (e : w.procs = t.signers.toList.map b ++ extra) (sub : S ⊆ t.signers) (any : I.Nonempty) (has : ∀ a ∈ I, t.Has a)
    (h : ∀ j ∈ S, Holds T N t σ D j (b j) rid view) :
    Acts F C g (round t 1 (.sign t.signers rid I msg) S) w fun z => ∃ b', z.2.procs = t.signers.toList.map b' ++ extra ∧
      (∀ j ∈ S, Asked F g t D (b j) rid view I msg (b' j)) ∧ ∀ j ∉ S, b' j = b j :=
  Sure.mono (acts_round (Q := fun j _ q => Asked F g t D (b j) rid view I msg q) e sub fun j m => (h j m).step any has)
    fun _ ⟨b', e, yes, no⟩ => ⟨b', e, fun j m => (yes j m).elim fun _ u => u.2, fun j m => (no j m).2⟩
end Graupel.Resets.Counts
