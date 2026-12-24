import MoulinMajority.Sealed.Adaptive.Proof.Inner.ThresholdKeep
/-! # The invariant that the sealed layer reads, under moves -/
open MoulinMajority.Adaptive.Approvals
noncomputable section
namespace MoulinMajority.Adaptive.Sessions
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority.Adaptive.Approvals.Core MoulinMajority.Linking.Mch
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {o : Oracles} {z z' : GameState G}
def Batched (t : Task G) : Prop := ∃ S key K, t = .batch S key K
def isWave : Move G → Bool | .online (.sign ..) => true | _ => false
def isStart : Move G → Bool | .start .. => true | _ => false
def Below (n : ℕ) (I : SessionId G) : Prop := ∀ j c, I.2.1 j = some (.inl c) → c < n
def Shut (d : Transcript G) : Prop := Batched d.task → ∀ r ∈ d.past.head?, r.request.1 = []
def NoBatch (z : GameState G) : Prop := (∀ a ∈ early z, ¬ Batched a.2.task) ∧ ∀ a ∈ late z, ¬ Batched a.2.task
/-- The runs of kind k at the least party of the run outside F. -/
def ledAt (F : Finset (Party G)) (k : ℕ) (w : World G) : ℕ := letI := Bad.of F
  w.runs.countP fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = k
theorem led_eq (F k) (z : GameState G) : ledAt F k z.1 = (early z).countP fun a => @Task.IsLeader (Bad.of F) G a.2.task a.1 ∧ a.2.task.cap.1 = k := by
  rw [early, List.countP_map]; rfl
theorem NoBatch.led (h : NoBatch z) (F) : ledAt F 1 z.1 = 0 := by
  rw [led_eq, List.countP_eq_zero]
  intro a m u
  have := h.1 a m
  rcases e : a.2.task with _ | _ | _ <;> simp [e, Task.cap, Batched] at u this
variable [Bad]
/-- In a batch a standing party has named streams toward fallen parties alone. Nonces of sessions are numbers of runs, and a commit adds nothing. -/
structure Base (w : World G) : Prop where
  unnamed : ∀ a ∈ w.runs, a.party ∉ G.corrupt → Batched a.transcript.task → ∀ j ∉ G.corrupt, a.own.1.named j = none
  (rids : ∀ a ∈ w.runs, ∀ I ∈ a.transcript.sid, Below w.runs.length I) (tables : ∀ x ∈ w.tables, Below w.runs.length x.1)
  passed : ∀ x ∈ w.committed, x.2 = 0
theorem Base.set {w : World G} (h : Base w) (c : ℕ) {a : PrepRun G}
    (u : a.party ∉ G.corrupt → Batched a.transcript.task → ∀ j ∉ G.corrupt, a.own.1.named j = none)
    (v : ∀ I ∈ a.transcript.sid, Below w.runs.length I) (tags) : Base { w with runs := w.runs.set c a, tags := tags } :=
  ⟨fun b m => (List.mem_or_eq_of_mem_set m).elim (h.unnamed b) fun e => e ▸ u,
    fun b m => by rw [List.length_set]; exact (List.mem_or_eq_of_mem_set m).elim (h.rids b) fun e => e ▸ v,
    by rw [List.length_set]; exact h.tables, h.passed⟩
theorem settle_base {w : World G} (h : Base w) (s : State G) (c : ℕ) {a : PrepRun G}
    (u : a.party ∉ G.corrupt → Batched a.transcript.task → ∀ j ∉ G.corrupt, a.own.1.named j = none) (v : ∀ I ∈ a.transcript.sid, Below w.runs.length I) (q) :
    At o (fun y => Base y.1.2) (w.settle μ₀ c a q s) := by
  cases q with
  | ask x _ => exact x.elim
  | fail => exact at_pure (h.set c u v _)
  | send m k => exact at_pure (h.set c (by exact u) (by exact v) _)
  | done κ =>
    rw [settle_done]
    have b := h.set c (a := { a with result := some κ }) u v w.tags
    rcases hI : ({ a with result := some κ } : PrepRun G).transcript.sid with _ | I
    · rw [pass_none (h := hI)]; exact at_pure b
    rw [pass_eq (h := hI)]
    refine at_then o (P := fun y => Base y.1) ?_ fun w' s' u => at_map (at_any fun _ => u)
    unfold World.firstAt; split_ifs
    · exact at_pure b
    · exact at_map (at_map (at_pure ⟨b.unnamed, b.rids, b.tables, fun x m => (List.mem_append.1 m).elim (b.passed x) fun m => by
        rw [List.mem_singleton.1 m]⟩))
theorem reply_base {w : World G} (h : Base w) (s : State G) (e r p) : At o (fun y => Base y.1.2) (Adaptive.answer Task.plan μ₀ (.reply e r p) w s) := by
  rcases hh : w.hears e r p with _ | y
  · rw [answer_reply_none _ _ _ hh]; exact at_pure h
  rcases ha : w.runs[e]? with _ | a
  · simp [World.hears, ha] at hh
  have m := List.mem_of_getElem? ha
  rcases y with x | k
  · rw [answer_reply_word _ _ _ ha hh]; exact at_pure (h.set e (by exact h.unnamed a m) (by exact h.rids a m) _)
  have v : ∀ I ∈ (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid, Below w.runs.length I := fun I u => by
    by_cases n : a.transcript.past = []
    · have : ∀ j i, r.nonces j = .inl i → i < w.runs.length := by
        by_contra c
        simp only [World.hears, ha, n, Option.bind_eq_bind, Option.bind_some, List.length_nil, true_and, not_and,
          Option.bind_eq_some_iff] at hh
        obtain ⟨_, -, hh⟩ := hh
        rw [if_pos fun _ => c] at hh; cases hh
      simp only [Transcript.sid, n, List.getLast?_singleton, Option.map_some, Option.mem_def, Option.some.injEq] at u
      subst u; intro j c u; dsimp only at u; split_ifs at u; exact this j c (Option.some.inj u)
    · exact h.rids a m I (by rwa [Option.mem_def, Transcript.sid, List.getLast?_cons_of_ne_nil n] at u)
  rw [answer_reply _ _ _ ha hh]
  refine at_then o (P := fun y => Base y.1 ∧ y.1.runs = w.runs) ?_ fun w₁ s₁ ⟨b, e₁⟩ => at_then o (at_true _) fun dv s₂ _ => ?_
  · unfold World.drawn
    rcases hI : (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid with _ | I
    · exact at_pure ⟨h, rfl⟩
    · dsimp only; split_ifs
      exacts [at_pure ⟨h, rfl⟩, at_map (at_map (at_any fun _ => ⟨⟨h.unnamed, h.rids, fun x m =>
        (List.mem_cons.1 m).elim (fun e => e ▸ v I hI) (h.tables x), h.passed⟩, rfl⟩))]
  refine settle_base b _ e (a := heard a r p dv) (fun st bt j n => ?_) (e₁ ▸ v) k
  simp only [heard]; split_ifs with c
  · obtain ⟨S, key, K, ht⟩ := bt
    simp [show a.transcript.task = _ from ht, Task.receivers, n]
  · exact h.unnamed a m st bt j n
theorem base_step (x : Move G) {y} (h : Base z.1) (d : Does o x z y z') : Base z'.1 := by
  obtain ⟨w, s⟩ := z
  cases x with
  | look => exact does_host (U := fun r => Base r.1.2) d trivial (at_pure h)
  | abort e =>
    refine does_host (U := fun r => Base r.1.2) d trivial ?_
    rw [answer_stop]
    rcases ha : w.runs[e]? with _ | a
    · exact at_pure h
    · have m := List.mem_of_getElem? ha
      exact at_pure (h.set e (by exact h.unnamed a m) (by exact h.rids a m) _)
  | start j t =>
    refine does_start (U := fun r => Base r.1.2) d ?_
    rw [begin_eq]
    refine at_then o (at_true _) fun b s' _ => ?_
    split_ifs
    swap; · exact at_pure h
    have up {I : SessionId G} (u : Below w.runs.length I) : Below (w.begun Task.plan j t).runs.length I := fun j c e =>
      (u j c e).trans_le (by simp [World.begun])
    refine at_pure ⟨fun a m => ?_, fun a m I e => ?_, fun x m => up (h.tables x m), h.passed⟩
    · rcases List.mem_append.1 m with m | m
      exacts [h.unnamed a m, by rw [List.mem_singleton.1 m]; exact fun _ _ _ _ => rfl]
    · rcases List.mem_append.1 m with m | m
      exacts [up (h.rids a m I e), by rw [List.mem_singleton.1 m] at e; cases e]
  | reply e r p => exact does_reply (U := fun r => Base r.1.2) d (reply_base h _ _ _ _)
  | online x =>
    cases x with
    | ora => exact does_host (U := fun r => Base r.1.2) d trivial (at_map (at_any fun _ => h))
    | look => exact does_host (U := fun r => Base r.1.2) d trivial (at_map (at_any fun _ => h))
    | sign => exact (does_sign (U := fun _ => True) d (at_true _)).1 ▸ h
    | next e r p => exact (does_next (U := fun _ => True) d (at_true _)).1 ▸ h
structure Good (z : GameState G) : Prop where
  (duty : Core.Inv z) (base : Base z.1) (early : ∀ a ∈ early z, Batched a.2.task → ∀ r ∈ a.2.past, r.request.1 = [])
theorem good_init : Good (.init : GameState G) := ⟨⟨nofun, nofun, nofun, nofun, nofun⟩, ⟨nofun, nofun, nofun, nofun⟩, nofun⟩
/-- The runs of a fallen party do not wait. -/
theorem Good.idle (h : Good z) : ∀ a ∈ z.1.runs, a.party ∈ G.corrupt → a.wait = none := h.duty.waits
theorem Good.ended (h : Good z) : ∀ a ∈ z.2.runs, a.party ∈ G.corrupt → a.wait = none ∧ a.result = none := fun a m => (h.duty.runs a m).ended
theorem batched_after {d : Transcript G} (h : Batched d.afterCommit.task) : Batched d.task := by
  obtain ⟨S, key, K, e⟩ := h
  obtain ⟨_, _, e⟩ := after_batch (Transcript.after_t d ▸ e); exact ⟨_, _, _, e⟩
theorem shut_after {d : Transcript G} (h : Batched d.task → ∀ r ∈ d.past, r.request.1 = []) : Shut d.afterCommit := fun bt r m => by
  replace h := h (batched_after bt)
  have m := List.mem_of_mem_head? m
  unfold Transcript.afterCommit at m; split_ifs at m
  · exact h r m
  simp only [List.mem_reverse, List.mem_append, List.mem_cons] at m
  rcases m with m | rfl | m
  · exact h r (List.mem_reverse.1 (List.mem_of_mem_take m))
  · rw [Transcript.reply, List.getD_eq_getElem?_getD]
    rcases e : d.past.reverse[7 - 1]? with _ | r
    exacts [rfl, h r (List.mem_reverse.1 (List.mem_of_getElem? e))]
  · exact h r (List.mem_reverse.1 (List.mem_of_mem_drop m))
/-- A move adds a led run only if it starts one. -/
theorem led_step (hG : G.Ok) (x : Move G) {y} (h : Good z) (d : Does o x z y z') (F k) :
    ledAt F k z'.1 ≤ ledAt F k z.1 + (leadsAt F k (.move x)).toNat := by
  obtain ⟨-, mv⟩ := Core.step hG x z y z' h.duty d
  rw [led_eq, led_eq]
  rcases x with ⟨j, t⟩ | ⟨e, r, p⟩ | _ | _ | _ | _ | _ | _
  · rcases mv.2 with v | v
    · rw [v]; omega
    · rw [v.1, List.countP_append, List.countP_singleton, leadsAt]
      split_ifs with c <;> simp only [c, Bool.toNat_true, Bool.toNat_false, le_refl]
  · rcases mv with v | ⟨j, d, v, -, w, -⟩
    · rw [v.1]; omega
    obtain ⟨lt, ea⟩ := List.getElem?_eq_some_iff.1 v
    rw [w, List.countP_set lt, ea]; dsimp only
    split_ifs with c
    · have := (List.countP_pos_iff (p := fun a : Party G × Transcript G => decide (@Task.IsLeader (Bad.of F) G a.2.task a.1 ∧ a.2.task.cap.1 = k))).2
        ⟨_, List.mem_of_getElem? v, c⟩
      omega
    · omega
  · rw [mv.1]; omega
  · rw [show z' = z from mv]; omega
  · rw [show z' = z from mv]; omega
  · rw [early, mv.1, early]; omega
  · rw [early, mv.1, early]; omega
  · rw [show z' = z from mv]; omega
theorem good_step (hG : G.Ok) (x : Move G) (q : Lineage.Quiet x ∨ NoBatch z) {y} (h : Good z) (d : Does o x z y z') : Good z' ∧
    z'.1.runs.length ≤ z.1.runs.length + (isStart x).toNat ∧
    ∀ τ ∈ z'.2.tags, τ ∈ z.2.tags ∨ Shut τ.2.1 ∨ ∃ e ts m d, x = .online (.sign e ts m) ∧ (late z)[e]? = some (τ.1, d) ∧
      τ.2.1 = ⟨d.task, { request := (ts, m) } :: d.past⟩ := by
  obtain ⟨i, mv⟩ := Core.step hG x z y z' h.duty d
  have b := base_step x h.base d
  have len {u : GameState G} : u.1.runs.length = (early u).length := (List.length_map _).symm
  have same (e : early z' = early z) {P : Prop} (p : P) (n) : Good z' ∧ z'.1.runs.length ≤ z.1.runs.length + n ∧ P :=
    ⟨⟨i, b, e ▸ h.early⟩, by rw [len, len, e]; omega, p⟩
  cases x with
  | look => exact same (congrArg _ mv) (fun τ m => .inl ((show z' = z from mv) ▸ m)) _
  | abort e => exact same mv.1 (fun τ m => .inl (mv.2 ▸ m)) _
  | start j t =>
    rcases mv.2 with u | u
    · exact same u (fun τ m => .inl (mv.1 ▸ m)) _
    refine ⟨⟨i, b, fun a m => ?_⟩, by rw [len, len, u.1]; simp [isStart], fun τ m => .inl (mv.1 ▸ m)⟩
    rcases List.mem_append.1 (u.1 ▸ m) with m | m
    exacts [h.early a m, by rw [List.mem_singleton.1 m]; exact fun _ => nofun]
  | reply e r p =>
    rcases mv with u | ⟨j, d, u, -, v, w⟩
    · exact same u.1 (fun τ m => .inl (u.2 ▸ m)) _
    have new : Batched d.task → ∀ r' ∈ r :: d.past, r'.request.1 = [] := fun bt r' m => (List.mem_cons.1 m).elim
      (fun e => e ▸ q.resolve_right fun n => n.1 _ (List.mem_of_getElem? u) bt) (h.early _ (List.mem_of_getElem? u) bt r')
    refine ⟨⟨i, b, fun a m => (List.mem_or_eq_of_mem_set (by rwa [v] at m)).elim (h.early a) fun e => by rw [e]; exact new⟩,
      by rw [len, len, v]; simp, fun τ m => w.elim (fun w => .inl (w ▸ m)) fun w => (w.2 τ m).imp_right fun u => .inl ?_⟩
    rw [show τ.2.1 = _ from congrArg Prod.snd u]; exact shut_after new
  | online x => cases x with
    | ora | look => exact same (congrArg _ mv) (fun τ m => .inl ((show z' = z from mv) ▸ m)) _
    | next e r p =>
      refine same (by rw [early, mv.1, early]) (fun τ m => ?_) _
      rcases mv.2 with u | ⟨j, d, u, -, -, w⟩
      · exact .inl (u ▸ m)
      refine (w τ m).imp_right fun c => .inl ?_
      rw [show τ.2.1 = _ from congrArg Prod.snd c]; intro bt r' m; cases m; exact q.resolve_right fun n => n.2 _ (List.mem_of_getElem? u) bt
    | sign e ts m =>
      refine same (by rw [early, mv.1, early]) (fun τ m' => ?_) _
      rcases mv.2 with u | ⟨j, d, u, -, -, -, w⟩
      · exact .inl (u ▸ m')
      exact (w τ m').imp_right fun c => .inr ⟨e, ts, m, d, rfl, by rw [show τ.1 = j from congrArg Prod.fst c]; exact u, congrArg Prod.snd c⟩
theorem nobatch_step (hG : G.Ok) (x : Move G) {y} (h : Good z) (n : NoBatch z) (d : Does o x z y z') (u : ∀ j S key K, x ≠ .start j (.batch S key K)) :
    NoBatch z' ∧ (isWave x → z' = z) := by
  obtain ⟨-, mv⟩ := Core.step hG x z y z' h.duty d
  have set {l : List (Party G × Transcript G)} {e : ℕ} {j d r} (v : l[e]? = some (j, d)) (w : ∀ a ∈ l, ¬ Batched a.2.task) :
      ∀ a ∈ l.set e (j, ⟨d.task, r :: d.past⟩), ¬ Batched a.2.task := fun a m =>
    (List.mem_or_eq_of_mem_set m).elim (w a) fun c => by rw [c]; exact w (j, d) (List.mem_of_getElem? v)
  have same (e : early z' = early z) (e' : z'.2 = z.2) : NoBatch z' := ⟨e ▸ n.1, by unfold late; rw [e']; exact n.2⟩
  rcases x with ⟨j, t⟩ | ⟨e, r, p⟩ | _ | _ | _ | ⟨e, r, p⟩ | _ | _
  · refine ⟨mv.2.elim (same · mv.1) fun v => ⟨fun a m => ?_, by unfold late; rw [mv.1]; exact n.2⟩, nofun⟩
    rcases List.mem_append.1 (v.1 ▸ m) with m | m
    exacts [n.1 a m, by rw [List.mem_singleton.1 m]; exact fun ⟨S, key, K, e⟩ => u j S key K (by rw [← e])]
  · refine ⟨?_, nofun⟩
    rcases mv with v | ⟨j, d, v, -, w, k⟩
    · exact same v.1 v.2
    refine ⟨w ▸ set v n.1, k.elim (fun k => by unfold late; rw [k]; exact n.2) fun k a m => ?_⟩
    rcases List.mem_append.1 (k.1 ▸ m) with m | m
    exacts [n.2 a m, by rw [List.mem_singleton.1 m]; exact fun bt => n.1 (j, d) (List.mem_of_getElem? v) (batched_after (d := ⟨d.task, r :: d.past⟩) bt)]
  · exact ⟨same mv.1 mv.2, nofun⟩
  · exact ⟨(show z' = z from mv) ▸ n, nofun⟩
  · exact ⟨(show z' = z from mv) ▸ n, nofun⟩
  · exact ⟨mv.2.elim (fun v => v ▸ n) fun ⟨_, _, v, _, w, _⟩ => ⟨by rw [early, mv.1]; exact n.1, w ▸ set v n.2⟩, nofun⟩
  · rcases mv.2 with v | ⟨j, d, v, -, bt, -⟩
    exacts [⟨v ▸ n, fun _ => v⟩, (n.2 _ (List.mem_of_getElem? v) bt).elim]
  · exact ⟨(show z' = z from mv) ▸ n, nofun⟩
/-- A move logs an entry only where a standing party opens a signing session of a batch. -/
theorem entries (h : Good z) (x : Move G) : At o (fun r => r.1.2 = [] ∨ ∃ e ts m j d, x = .online (.sign e ts m) ∧ (late z)[e]? = some (j, d) ∧
    j ∉ G.corrupt ∧ Batched d.task ∧ r.1.2 = [(j, d.task, ts.length)]) (moveAt realHooks μ₀ x z) := by
  rcases x with _ | _ | _ | _ | (_ | _ | ⟨e, ts, m⟩ | _)
  any_goals exact at_map (at_any fun _ => .inl rfl)
  exact at_map ((at_wave o h.duty.runs e ts m).mono fun _ u => u.imp And.left fun ⟨j, S, key, K, past, _, u⟩ =>
    ⟨e, ts, m, j, _, rfl, u.1, u.2.1, ⟨S, key, K, rfl⟩, u.2.2.2.2.2⟩)
end MoulinMajority.Adaptive.Sessions
