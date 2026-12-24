import Graupel.Resets.Witness.CopyRounds
/-! # Graupel under copies: the adversary that copies all signers never wins the real game -/
noncomputable section
namespace Graupel.Resets.Copy
open Classical Finset Function Common Graupel.Control Graupel.Resets.Counts
open Graupel.Live (Stuck step_stuck)
open Graupel.Reuse (PlayerOf roundOf asksOf openRun closeRun prepareOf steal reuse stepCut Answered Signers void void_rejected)
variable {E : Evaluator} {F : Primitives E} {T N ρ : ℕ} {C S : Finset Party} {g : (z : Oracle) → z.Ans} {α : Type}
  {w w' : World E} {t : Task} {D : Dealt} {j : Party} {q : Process E} {b : Party → Process E} {L : ByParty Digest}
  {rid : Digest} {I : Finset Attempt} {msg : Bytes} {x : Input} {y : Output × State E}

/-! ## The first process of a signer -/
variable (T N D t j q) in
/-- The process belongs to signer j and the task t, and it has taken steps in run 0 alone. -/
structure Root : Prop where
  (party : q.start.party = j) (task : q.start.task = t) (runs : ∀ e ∈ q.past, e.run = 0)
  (secrets : q.state.secrets = (D.state E T N j).secrets) (idle : ∀ r ≠ 0, q.state.run r = .idle)
theorem root_begun (u) : Root T N t D j (begun F T N g D t j u) := ⟨rfl, rfl, nofun, rfl, fun _ e => update_of_ne e ..⟩
theorem Root.after (h : Root T N t D j q) (f : Frame q.state 0 y) : Root T N t D j (q.after 0 x y) := by
  refine ⟨after_start q .. ▸ h.party, after_start q .. ▸ h.task, fun e m => ?_, ?_, fun r e => ?_⟩
  · rcases after_past q 0 x y with v | v <;> rw [v] at m
    exacts [h.runs e m, (List.mem_cons.1 m).elim (fun e => e ▸ rfl) (h.runs e)]
  all_goals rw [after_state f.refused]
  exacts [f.secrets.trans h.secrets, (f.runs r e).trans (h.idle r e)]
theorem Root.takes (h : Root T N t D j q) (hρ : ρ ≠ 0) : Takes (q.past.map (·.run)) ρ (.sign S rid I msg) :=
  ⟨hρ, fun m => by obtain ⟨e, u, v⟩ := List.mem_map.1 m; exact hρ (v.symm.trans (h.runs e u))⟩
/-- A round of messages in run 0. -/
theorem acts_zero {P P' : Party → Process E → Prop} (tk : ∀ used, Takes used 0 x) (h : ∀ j q, P j q →
      Sure (answers F g q.state.secrets.keys) (step q.state 0 x) fun y => P' j (q.after 0 x y))
    (e : w.procs = t.signers.toList.map b) (hb : ∀ j ∈ t.signers, P j (b j)) :
    Runs C g t (roundOf F T N stepCut 0 (.inr x) t.signers.toList) w fun z =>
      ∃ b', z.2.procs = t.signers.toList.map b' ∧ ∀ j ∈ t.signers, P' j (b' j) := by
  rw [Runs, round_via]
  refine Sure.mono (acts_feeds t.signers.nodup_toList (pre := []) (post := []) (slot_zero t) t.signers.nodup_toList (fun _ => id)
    (by simpa using e) fun j m => ⟨tk _, h j _ (hb j (mem_toList.1 m))⟩) ?_
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨_, List.append_nil _, fun j m => by rw [if_pos (mem_toList.2 m)]; exact hy j (mem_toList.2 m)⟩
/-- The process keeps the list L, or it will hold no batch. -/
def Fit (L : ByParty Digest) (q : Process E) : Prop := q.Keeps L ∨ Stuck q.state
theorem step_fit (h : Root T N t D j q ∧ Fit L q) (hx : ∀ t, x ≠ .start t) : Sure (answers F g q.state.secrets.keys) (step q.state 0 x)
    fun y => Root T N t D j (q.after 0 x y) ∧ Fit L (q.after 0 x y) := by
  rcases h.2 with ⟨e, m, u⟩ | stuck
  · refine (step_frame ..).mono fun y f => ⟨h.1.after f, .inl ⟨e, ?_, u⟩⟩
    rcases after_past q 0 x y with v | v <;> rw [v]
    exacts [m, .tail _ m]
  · exact ((step_frame ..).and (step_stuck stuck stuck.1 hx)).mono fun y f =>
      ⟨h.1.after f.1, .inr (by rw [after_state f.1.refused, f.2]; exact stuck)⟩
theorem step_list {s : State E} {keys u tid o c} (run : s.run 0 = .coinCommitted t u tid o c) (one : s.run 1 = .idle)
    (none : ∀ d, s.batch d = none) :
    Sure (answers F g keys) (step s 0 (.coinCommitments L)) fun y => (∃ o, y.1 = .coinOpener o) ∨ Stuck y.2 := by
  unfold step
  simp only [run]
  split_ifs
  exacts [Or.inl ⟨_, rfl⟩, Or.inr ⟨rfl, one, none⟩]
theorem runs_prepare (many : T ≤ #t.signers) (good : ∀ j ∈ t.signers, j.val < N ∧ j ∉ C) :
    Runs C g t (prepareOf F T N stepCut t) (first E T N D) fun z =>
      ∃ L b, z.2.procs = t.signers.toList.map b ∧ ∀ j ∈ t.signers, Root T N t D j (b j) ∧ Fit L (b j) := by
  unfold prepareOf
  refine Runs.bind (by rw [Runs, round_via]; exact acts_starts (ok := fun _ _ => True) D many good fun _ _ _ h s _ => h s trivial) ?_
  rintro _ ⟨u, -, rfl⟩
  dsimp only
  generalize (fun j => commitmentIn _) = L
  refine (acts_zero (P := fun j q => ∃ u, q = begun F T N g D t j u) (P' := fun j q => Root T N t D j q ∧ Fit L q)
    (fun _ => by exact trivial) ?_ rfl fun _ _ => ⟨_, rfl⟩).bind ?_
  · rintro j _ ⟨u, rfl⟩
    refine ((step_frame ..).and (step_list rfl rfl fun _ => rfl)).mono fun y f =>
      ⟨(root_begun u).after f.1, f.2.imp (fun ⟨o, e⟩ => ?_) fun v => by rwa [after_state f.1.refused]⟩
    rw [after_eq (by rw [e]; nofun)]
    exact ⟨_, .head _, rfl, o, e⟩
  rintro _ ⟨b, e, h⟩
  refine (acts_zero (P := fun j q => Root T N t D j q ∧ Fit L q) (P' := fun j q => Root T N t D j q ∧ Fit L q)
    (fun _ => by exact trivial) (fun _ _ h => step_fit h fun _ e => by cases e) e h).bind ?_
  rintro _ ⟨b, e, h⟩
  exact (acts_zero (P := fun j q => Root T N t D j q ∧ Fit L q) (P' := fun j q => Root T N t D j q ∧ Fit L q)
    (fun _ => by exact trivial) (fun _ _ h => step_fit h fun _ e => by cases e) e h).bind fun _ ⟨b, e, h⟩ => ⟨L, b, e, h⟩

/-! ## Requests to copies -/
/-- The state would answer the request in an idle run. -/
def Signs (s : State E) (S : Finset Party) (rid : Digest) (I : Finset Attempt) : Prop :=
  ∃ t view x kept, s.batch rid = some (.ready t view x kept) ∧ S = t.signers ∧ I.Nonempty ∧ ∀ a ∈ I, (kept a).isSome
theorem step_signs {s : State E} {keys} (run : s.run ρ = .idle) :
    Sure (answers F g keys) (step s ρ (.sign S rid I msg)) fun y => Signs s S rid I ↔ y.1 ≠ .refused := by
  by_cases h : Signs s S rid I
  · obtain ⟨t, view, x, kept, e, rfl, ok⟩ := id h
    exact (step_sign run e ok rfl rfl).mono fun _ e => iff_of_true h (by rw [e]; nofun)
  · unfold step
    simp only [run]
    split
    · rw [if_neg fun ok => h ⟨_, _, _, _, ‹_›, ok⟩]; exact iff_of_false h fun u => u rfl
    · exact iff_of_false h fun u => u rfl
/-- A request behind the relay is a step on a copy of the first process. -/
theorem serve_sign {h} (m : j ∈ t.signers) (root : Root T N t D j (b j)) (hρ : ρ ≠ 0) (base : t.signers.toList.map b <+: w.procs)
    (len : w.procs.length = slot t ρ j) : (hand t ρ (.inl (.sign ⟨h, S, msg, .inr (rid, I)⟩)) j).serve (answer F C) w =
      (fun y => (y.1, { w with procs := w.procs ++ [(b j).after ρ (.sign S rid I msg) y] })) <$>
        (step (b j).state ρ (.sign S rid I msg)).via (primitives F (b j).state.secrets.keys) := by
  obtain ⟨post, e⟩ := base
  have get : w.procs[slot t 0 j]? = some (b j) := by
    rw [← e, slot_zero (α := Process E)]; exact laid_get [] post b (mem_toList.2 m)
  simp only [hand, Common.serve_seq, Common.serve_call]
  rw [answer_copy get, pure_bind, answer_feed (q := b j) (by simp [← len]) (root.takes hρ)]
  simp [← len]
variable (t b ρ w) in
/-- The first processes are those of b, the runs below ρ have their processes, and each process has the start of a first
process. -/
structure Later : Prop where
  (base : t.signers.toList.map b <+: w.procs) (length : w.procs.length = ρ * #t.signers)
  (starts : ∀ p ∈ w.procs, ∃ j ∈ t.signers, p.start = (b j).start)
variable (t b rid I ρ w) in
/-- A copy of each first process that would answer the request went on in run ρ. -/
def Took : Prop := ∀ j ∈ t.signers, Signs (b j).state t.signers rid I → ∃ e, e.run = ρ ∧ Has w (b j).start (e :: (b j).past)
theorem Took.next {x} (h : Took ρ w t b rid I) (n : Next w x w') : Took ρ w' t b rid I := fun j m u =>
  (h j m u).imp fun _ v => ⟨v.1, v.2.next n⟩
/-- Oracle calls, and inputs to processes from number n on. -/
def Late (n : ℕ) : Move → Prop | .oracle _ => True | .feed p .. => n ≤ p | _ => False
theorem Later.next {x} (h : Later ρ w t b) (n : Next w x w') (k : Late #t.signers x) : Later ρ w' t b := by
  have starts p (m : p ∈ w'.procs) : ∃ j ∈ t.signers, p.start = (b j).start := by
    rcases n.old m with ⟨_, rfl, -⟩ | ⟨q, m, e, -⟩
    exacts [k.elim, e ▸ h.starts q m]
  cases n with
  | same => exact h
  | start | copy => exact k.elim
  | feed p r x q y e =>
    obtain ⟨post, e⟩ := h.base
    refine ⟨?_, List.length_set.trans h.length, starts⟩
    rw [← e, List.set_append_right _ _ (by simpa [Late] using k)]
    exact List.prefix_append ..
theorem late_slot (hρ : ρ ≠ 0) (j r x) : Late #t.signers (.feed (slot t ρ j) r x) :=
  (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hρ)).trans (Nat.le_add_right ..)
theorem acts_request {h} (hρ : ρ ≠ 0) (root : ∀ j ∈ t.signers, Root T N t D j (b j)) (now : Later ρ w t b) :
    Acts F C g (gather (hand t ρ (.inl (.sign ⟨h, t.signers, msg, .inr (rid, I)⟩))) t.signers.toList) w fun z =>
      (Later (ρ + 1) z.2 t b ∧ Took ρ z.2 t b rid I) ∧ (Answered t.signers z.1 → ∀ j ∈ t.signers, Signs (b j).state t.signers rid I) := by
  refine Sure.mono (acts_grow (s := slot t ρ) (Q := fun j o q => ∃ y : Output × State E, (Signs (b j).state t.signers rid I ↔ y.1 ≠ .refused) ∧
    o = y.1 ∧ q = (b j).after ρ (.sign t.signers rid I msg) y) t.signers.nodup_toList (fun j m v _ base len => ?_) rfl now.base
    fun i h => now.length ▸ slot_get t ρ i h) ?_
  · have r := root j (mem_toList.1 m)
    rw [Acts, serve_sign (mem_toList.1 m) r hρ base len]
    exact sure_map.2 ((sure_code (step_signs (r.idle ρ hρ))).mono fun y u => ⟨_, ⟨y, u, rfl, rfl⟩, rfl⟩)
  rintro _ ⟨o, q, h, rfl⟩
  refine ⟨⟨⟨now.base.trans (List.prefix_append ..), by simp [now.length, add_mul], fun p m => ?_⟩, fun j m u => ?_⟩, fun all j m => ?_⟩
  · rcases List.mem_append.1 m with m | m
    · exact now.starts p m
    · obtain ⟨j, n, rfl⟩ := List.mem_map.1 m
      obtain ⟨y, -, -, e⟩ := h j n
      exact ⟨j, mem_toList.1 n, e ▸ after_start ..⟩
  · obtain ⟨y, v, -, e⟩ := h j (mem_toList.2 m)
    rw [after_eq (v.1 u)] at e
    exact ⟨_, rfl, q j, List.mem_append_right _ (List.mem_map_of_mem (mem_toList.2 m)), by rw [e], by rw [e]⟩
  · obtain ⟨y, v, e, -⟩ := h j (mem_toList.2 m)
    obtain ⟨_, _, _, e'⟩ := all j m
    dsimp only at e'
    rw [if_pos (mem_toList.2 m), e] at e'
    exact v.2 (by rw [Option.some.inj e']; nofun)

/-! ## The budget is broken -/
theorem broken (h : ∀ j ∈ t.signers, Root T N t D j (b j) ∧ Fit L (b j)) (some : (t.signers \ C).Nonempty) (now : Later ρ w t b)
    (one : Took 1 w t b rid I) (two : Took 2 w t b rid I) (all : ∀ j ∈ t.signers, Signs (b j).state t.signers rid I) :
    ¬ w.Budget C := fun budget => by
  obtain ⟨i, m, s, ⟨p, u, e, -⟩, chain⟩ := budget t L ⟨some, fun j m => by
    have m := (mem_sdiff.1 m).1
    refine ⟨(b j).start.string, b j, now.base.subset (List.mem_map_of_mem (mem_toList.2 m)), ?_, (h j m).2.resolve_right fun stuck => ?_⟩
    · rw [← (h j m).1.task]; exact congrArg (Start.mk · _ _) (h j m).1.party
    · obtain ⟨_, _, _, _, e, -⟩ := all j m
      cases (stuck.2.2 rid).symm.trans e⟩
  obtain ⟨j, m, e'⟩ := now.starts p u
  obtain ⟨x, ex, hx⟩ := one j m (all j m)
  obtain ⟨y, ey, hy⟩ := two j m (all j m)
  exact hx.fork hy (fun c => by cases ex.symm.trans ((congrArg Prod.fst c).trans ey)) (e' ▸ e ▸ chain)
theorem runs_steal {a m1 m2 pk} (h : Signers T N C t a) :
    Runs C g t (steal F T N stepCut pk t a m1 m2) (first E T N D) fun z => z.1 = none ∨ ¬ z.2.Budget C := by
  obtain ⟨few, many, good, -⟩ := h
  obtain ⟨j, m⟩ : t.signers.Nonempty := card_pos.1 (by omega)
  unfold steal
  refine (runs_prepare many good).bind ?_
  rintro ⟨⟨rid, x⟩, w⟩ ⟨L, b, e, h⟩
  have now : Later 1 w t b := ⟨e ▸ List.prefix_rfl, by simp [show w.procs = _ from e], fun p m => by
    obtain ⟨j, n, rfl⟩ := List.mem_map.1 (e ▸ m); exact ⟨j, mem_toList.1 n, rfl⟩⟩
  have keep x w w' (k : Late #t.signers x) (i : Later 2 w t b ∧ Took 1 w t b rid {a}) (n : Next w x w') :
    Later 2 w' t b ∧ Took 1 w' t b rid {a} := ⟨i.1.next n k, i.2.next n⟩
  have keep' x w w' (k : Late #t.signers x) (i : (Later 3 w t b ∧ Took 2 w t b rid {a}) ∧ Took 1 w t b rid {a}) (n : Next w x w') :
    (Later 3 w' t b ∧ Took 2 w' t b rid {a}) ∧ Took 1 w' t b rid {a} := ⟨⟨i.1.1.next n k, i.1.2.next n⟩, i.2.next n⟩
  refine (runs_open keep (fun _ => trivial) (fun _ _ => late_slot one_ne_zero ..)
    (P := fun _ => True) (Sure.mono (acts_request one_ne_zero (fun j m => (h j m).1) now) fun _ v => ⟨v.1, trivial⟩)).bind fun _ u => Runs.bind (acts_only keep
    (via_close (fun _ => trivial) (fun _ _ => late_slot one_ne_zero ..) _) u.1) fun _ u => ?_
  refine (runs_open keep' (fun _ => trivial) (fun _ _ => late_slot two_ne_zero ..)
    (P := fun y => Answered t.signers y → ∀ j ∈ t.signers, Signs (b j).state t.signers rid {a})
    (Sure.mono (Sure.and (acts_request two_ne_zero (fun j m => (h j m).1) u.1) (acts_only (K := fun _ => True)
      (fun _ _ _ _ i n => Took.next i n) (only_all _) u.2)) fun _ v => ⟨⟨v.1.1, v.2⟩, v.1.2⟩)).bind fun r u => Runs.bind
    (acts_only keep' (via_close (fun _ => trivial) (fun _ _ => late_slot two_ne_zero ..) _) u.1) fun _ v => ?_
  by_cases all : Answered t.signers r.1.1
  · exact .inr (broken h ⟨j, mem_sdiff.2 ⟨m, (good j m).2⟩⟩ v.1.1 v.2 v.1.2 (u.2 all))
  · exact .inl (if_neg all)
theorem refused : Refused := fun E F T N C t a m1 m2 m3 k h => by
  rw [forge, ← same, chance_eq]
  refine chance_zero _ fun g => sure_played fun D _ _ => Acts.map (Runs.bind (runs_steal h) ?_)
  rintro ⟨s, w⟩ u
  rw [Runs, Common.via_map, asks_via]
  refine Acts.map ?_
  rw [Acts, serve_asks]
  rcases u with rfl | u
  · exact sure_map.2 (sure_pure.2 (sure_map.2 (void_rejected.mono fun _ v u => v u.1)))
  · exact sure_map.2 (sure_all _ fun _ => sure_map.2 (sure_all _ fun _ v => u v.2.2.1))
end Graupel.Resets.Copy
