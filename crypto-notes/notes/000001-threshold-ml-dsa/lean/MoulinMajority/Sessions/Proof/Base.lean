import MoulinMajority.Threshold.Proof.Lineage.Core
open MoulinMajority.Approvals
noncomputable section
namespace MoulinMajority.Sessions
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority.Approvals.Core MoulinMajority.Linking.Mch
open MoulinMajority.Approvals (honest Does Moved early late pubs Flew)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {o : Oracles} {z z' : GameState G}

def Batched (t : Task G) : Prop := ∃ S key K, t = .batch S key K
def isWave : Move G → Bool | .online (.sign ..) => true | _ => false
def Below (n : ℕ) (I : SessionId G) : Prop := ∀ j c, I.2.1 j = some (.inl c) → c < n
structure Base (w : World G) : Prop where
  unnamed : ∀ a ∈ w.runs, Batched a.transcript.task → ∀ j ∉ G.corrupt, a.own.1.named j = none
  (rids : ∀ a ∈ w.runs, ∀ I ∈ a.transcript.sid, Below w.runs.length I) (tables : ∀ x ∈ w.tables, Below w.runs.length x.1)
  passed : ∀ x ∈ w.committed, x.2 = 0
theorem Base.set {w : World G} (h : Base w) (c : ℕ) {a : PrepRun G} (u : Batched a.transcript.task → ∀ j ∉ G.corrupt, a.own.1.named j = none)
    (v : ∀ I ∈ a.transcript.sid, Below w.runs.length I) (tags) : Base { w with runs := w.runs.set c a, tags := tags } :=
  ⟨fun b m => (List.mem_or_eq_of_mem_set m).elim (h.unnamed b) fun e => e ▸ u,
    fun b m => by rw [List.length_set]; exact (List.mem_or_eq_of_mem_set m).elim (h.rids b) fun e => e ▸ v,
    by rw [List.length_set]; exact h.tables, h.passed⟩
theorem settle_met (c : ℕ) (p : PostCommit G (Option ReadyBatch)) (s : State G) : At o (·.2.attemptsSpent = s.attemptsSpent) (State.settle realHooks c p s) := by
  induction p generalizing s with
  | ask x k ih =>
    rw [State.settle]; cases s.runs[c]?
    · exact at_pure rfl
    refine at_bind (P := (·.2.attemptsSpent = s.attemptsSpent)) ?_ fun r u => u ▸ ih r.1 r.2
    cases x <;> first | exact at_map (at_any fun _ => rfl) | exact at_pure rfl
  | send f k => rw [State.settle]; cases s.runs[c]? <;> exact at_pure rfl
  | done | fail => exact at_pure rfl
theorem enter_met (e : Entry G) (s : State G) : At o (·.2.attemptsSpent = s.attemptsSpent) (State.enter realHooks e s) := by
  unfold State.enter; dsimp only
  split
  · exact at_bind (at_true _) fun _ _ => settle_met _ _ _
  all_goals exact settle_met _ _ _
theorem settle_base {w : World G} (h : Base w) (s : State G) (c : ℕ) {a : PrepRun G}
    (u : Batched a.transcript.task → ∀ j ∉ G.corrupt, a.own.1.named j = none) (v : ∀ I ∈ a.transcript.sid, Below w.runs.length I) (q) :
    At o (fun y => Base y.1.2 ∧ y.2.attemptsSpent = s.attemptsSpent) (w.settle μ₀ c a q s) := by
  cases q with
  | ask x _ => exact x.elim
  | fail => exact at_pure ⟨h.set c u v _, rfl⟩
  | send m k => exact at_pure ⟨h.set c (by exact u) (by exact v) _, rfl⟩
  | done κ =>
    rw [settle_done]
    have b := h.set c (a := { a with result := some κ }) u v w.tags
    rcases hI : ({ a with result := some κ } : PrepRun G).transcript.sid with _ | I
    · rw [pass_none (h := hI)]; exact at_pure ⟨b, rfl⟩
    rw [pass_eq (h := hI)]
    refine at_then o (P := fun y => Base y.1 ∧ y.2 = s) ?_ fun w' s' u => ?_
    · unfold World.firstAt; split_ifs
      · exact at_pure ⟨b, rfl⟩
      · exact at_map (at_map (at_pure ⟨⟨b.unnamed, b.rids, b.tables, fun x m => (List.mem_append.1 m).elim (b.passed x) fun m => by
          rw [List.mem_singleton.1 m]⟩, rfl⟩))
    · obtain ⟨e, rfl⟩ := u
      exact at_map ((enter_met _ _).mono fun y u => ⟨e, u⟩)
theorem base_step (x : Move G) {y} (h : Base z.1) (d : Does o x z y z') :
    Base z'.1 ∧ (¬ isWave x → z'.2.attemptsSpent = z.2.attemptsSpent) := by
  obtain ⟨w, s⟩ := z
  cases x with
  | look => exact does_at (U := fun r => Base r.1.2 ∧ (_ → r.2.attemptsSpent = s.attemptsSpent)) d (at_pure ⟨h, fun _ => rfl⟩)
  | abort e =>
    refine does_at (U := fun r => Base r.1.2 ∧ (_ → r.2.attemptsSpent = s.attemptsSpent)) d ?_
    rw [answer_stop]
    rcases ha : w.runs[e]? with _ | a
    · exact at_pure ⟨h, fun _ => rfl⟩
    · have m := List.mem_of_getElem? ha
      exact at_pure ⟨h.set e (by exact h.unnamed a m) (by exact h.rids a m) _, fun _ => rfl⟩
  | start j t =>
    refine does_at (U := fun r => Base r.1.2 ∧ (_ → r.2.attemptsSpent = s.attemptsSpent)) d ?_
    rw [answer_start]
    refine at_then o (at_pure (P := (·.2 = s)) rfl) fun b s' u => ?_
    cases u
    split_ifs
    swap; · exact at_pure ⟨h, fun _ => rfl⟩
    have up {I : SessionId G} (u : Below w.runs.length I) : Below (w.begun Task.plan j t).runs.length I := fun j c e =>
      (u j c e).trans_le (by simp [World.begun])
    refine at_pure ⟨⟨fun a m => ?_, fun a m I e => ?_, fun x m => up (h.tables x m), h.passed⟩, fun _ => rfl⟩
    · rcases List.mem_append.1 m with m | m
      exacts [h.unnamed a m, by rw [List.mem_singleton.1 m]; exact fun _ _ _ => rfl]
    · rcases List.mem_append.1 m with m | m
      exacts [up (h.rids a m I e), by rw [List.mem_singleton.1 m] at e; cases e]
  | reply e r p =>
    refine does_at (U := fun r => Base r.1.2 ∧ (_ → r.2.attemptsSpent = s.attemptsSpent)) d ?_
    rcases hh : w.hears e r p with _ | y
    · rw [answer_reply_none _ _ _ hh]; exact at_pure ⟨h, fun _ => rfl⟩
    rcases ha : w.runs[e]? with _ | a
    · simp [World.hears, ha] at hh
    have m := List.mem_of_getElem? ha
    rcases y with x | k
    · rw [answer_reply_word _ _ _ ha hh]; exact at_pure ⟨h.set e (by exact h.unnamed a m) (by exact h.rids a m) _, fun _ => rfl⟩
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
    refine at_then o (P := fun y => Base y.1 ∧ y.1.runs = w.runs ∧ y.2 = s) ?_ fun w₁ s₁ u => ?_
    · unfold World.drawn
      rcases hI : (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid with _ | I
      · exact at_pure ⟨h, rfl, rfl⟩
      · dsimp only; split_ifs
        exacts [at_pure ⟨h, rfl, rfl⟩, at_map (at_map (at_any fun _ => ⟨⟨h.unnamed, h.rids, fun x m =>
          (List.mem_cons.1 m).elim (fun e => e ▸ v I hI) (h.tables x), h.passed⟩, rfl, rfl⟩))]
    obtain ⟨b, e₁, rfl⟩ := u
    refine at_then o (P := fun y => y.2 = s₁) ?_ fun dv s₂ u => ?_
    · split_ifs
      exacts [at_map (at_any fun _ => rfl), at_pure rfl]
    obtain rfl : s₂ = s₁ := u
    refine (settle_base b _ e (a := heard a r p dv) (fun bt j n => ?_) (e₁ ▸ v) k).mono fun y u => ⟨u.1, fun _ => u.2⟩
    simp only [heard]; split_ifs with c
    · obtain ⟨S, key, K, ht⟩ := bt
      simp [show a.transcript.task = _ from ht, Task.receivers, n]
    · exact h.unnamed a m bt j n
  | online x =>
    cases x with
    | ora => exact does_at (U := fun r => Base r.1.2 ∧ (_ → r.2.attemptsSpent = s.attemptsSpent)) d (at_map (at_map (at_any fun _ => ⟨h, fun _ => rfl⟩)))
    | look => exact does_at (U := fun r => Base r.1.2 ∧ (_ → r.2.attemptsSpent = s.attemptsSpent)) d (at_map (at_pure ⟨h, fun _ => rfl⟩))
    | sign => exact ⟨(does_after (U := fun _ => True) d (at_true _)).1 ▸ h, fun n => (n rfl).elim⟩
    | next e r p =>
      have := does_after (U := fun r => r.2.attemptsSpent = s.attemptsSpent) d (by
        rcases ha : s.runs[e]? with _ | a
        · simp only [State.answer, ha]; exact at_pure rfl
        rcases hy : a.take s.tags (fun _ => False) r p with _ | y | y <;> simp only [State.answer, ha, hy]
        exacts [at_pure rfl, at_pure rfl, settle_met _ _ _])
      exact ⟨this.1 ▸ h, fun _ => this.2⟩
def Shut (d : Transcript G) : Prop := Batched d.task → ∀ r ∈ d.past.head?, r.request.1 = []
structure Good (z : GameState G) : Prop where
  (duty : Core.Inv z) (base : Base z.1) (early : ∀ a ∈ early z, a.1 ∉ G.corrupt ∧ (Batched a.2.task → ∀ r ∈ a.2.past, r.request.1 = []))
  (late : ∀ a ∈ late z, a.1 ∉ G.corrupt) (pubs : ∀ a ∈ pubs z, a.1 ∉ G.corrupt)
theorem good_init : Good (.init : GameState G) :=
  ⟨⟨nofun, nofun, nofun, nofun, nofun, nofun, nofun⟩, ⟨nofun, nofun, nofun, nofun⟩, nofun, nofun, nofun⟩
def NoBatch (z : GameState G) : Prop := (∀ a ∈ early z, ¬ Batched a.2.task) ∧ ∀ a ∈ late z, ¬ Batched a.2.task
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
def leads (w : World G) : ℕ := w.runs.countP fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = 1
def isStart : Move G → Bool | .start .. => true | _ => false
theorem leads_eq (z : GameState G) : leads z.1 = (early z).countP fun a => a.2.task.IsLeader a.1 ∧ a.2.task.cap.1 = 1 := by
  rw [early, List.countP_map]; rfl
theorem leads_step (hG : G.Ok) (x : Move G) {y} (h : Good z) (d : Does o x z y z') (u : ∀ j S key K, x ≠ .start j (.batch S key K)) :
    leads z'.1 ≤ leads z.1 := by
  obtain ⟨-, mv⟩ := Core.step hG x z y z' h.duty d
  rw [leads_eq, leads_eq]
  rcases x with ⟨j, t⟩ | ⟨e, r, p⟩ | _ | _ | _ | _ | _ | _
  · rcases mv.2 with v | v
    · rw [v.2]
    · rw [v.2.1, List.countP_append]
      rcases t with _ | _ | _
      exacts [by simp [Task.cap], (u _ _ _ _ rfl).elim, by simp [Task.cap]]
  · rcases mv with v | ⟨j, d, v, w, -⟩
    · rw [v.2.1]
    obtain ⟨lt, ea⟩ := List.getElem?_eq_some_iff.1 v
    rw [w, List.countP_set lt, ea]; dsimp only
    split_ifs with c
    · have := (List.countP_pos_iff (p := fun a : Party G × Transcript G => decide (a.2.task.IsLeader a.1 ∧ a.2.task.cap.1 = 1))).2 ⟨_, List.mem_of_getElem? v, c⟩; omega
    · omega
  all_goals first | rw [mv.1] | rw [show z' = z from mv]
theorem good_step (hG : G.Ok) (x : Move G) (q : Lineage.Quiet x ∨ NoBatch z) {y} (h : Good z) (d : Does o x z y z') : Good z' ∧
    z'.1.runs.length ≤ z.1.runs.length + (isStart x).toNat ∧ (¬ isWave x → z'.2.attemptsSpent = z.2.attemptsSpent) ∧
    ∀ τ ∈ z'.2.tags, τ ∈ z.2.tags ∨ Shut τ.2.1 ∨ ∃ e ts m d, x = .online (.sign e ts m) ∧ (late z)[e]? = some (τ.1, d) ∧
      τ.2.1 = ⟨d.task, { request := (ts, m) } :: d.past⟩ := by
  obtain ⟨i, mv⟩ := Core.step hG x z y z' h.duty d
  obtain ⟨b, met⟩ := base_step x h.base d
  have len {u : GameState G} : u.1.runs.length = (early u).length := (List.length_map _).symm
  have same (e : early z' = early z) (e' : z'.2 = z.2) (n) : Good z' ∧ z'.1.runs.length ≤ z.1.runs.length + n ∧
      (¬ isWave x → z'.2.attemptsSpent = z.2.attemptsSpent) ∧ ∀ τ ∈ z'.2.tags, τ ∈ z.2.tags ∨ Shut τ.2.1 ∨ ∃ e ts m d,
        x = .online (.sign e ts m) ∧ (late z)[e]? = some (τ.1, d) ∧ τ.2.1 = ⟨d.task, { request := (ts, m) } :: d.past⟩ :=
    ⟨⟨i, b, e ▸ h.early, by unfold late; rw [e']; exact h.late, by unfold pubs; rw [e']; exact h.pubs⟩,
      by rw [len, len, e]; omega, met, fun τ m => .inl (e' ▸ m)⟩
  cases x with
  | look => exact same (congrArg _ mv) (congrArg _ mv) _
  | abort e => exact same mv.1 mv.2 _
  | start j t =>
    rcases mv.2 with u | u
    · exact same u.2 mv.1 _
    refine ⟨⟨i, b, fun a m => ?_, by unfold late; rw [mv.1]; exact h.late, by unfold pubs; rw [mv.1]; exact h.pubs⟩,
      by rw [len, len, u.2.1]; simp [isStart], met, fun τ m => .inl (mv.1 ▸ m)⟩
    rcases List.mem_append.1 (u.2.1 ▸ m) with m | m
    exacts [h.early a m, by rw [List.mem_singleton.1 m]; exact ⟨(mem_sdiff.1 u.2.2.2).2, fun _ => nofun⟩]
  | reply e r p =>
    rcases mv with u | ⟨j, d, u, v, w⟩
    · exact same u.2.1 u.2.2 _
    have old := h.early _ (List.mem_of_getElem? u)
    have new : Batched d.task → ∀ r' ∈ r :: d.past, r'.request.1 = [] := fun bt r' m => (List.mem_cons.1 m).elim
      (fun e => e ▸ q.resolve_right fun n => n.1 _ (List.mem_of_getElem? u) bt) (old.2 bt r')
    have ea : ∀ a ∈ early z', a.1 ∉ G.corrupt ∧ (Batched a.2.task → ∀ r ∈ a.2.past, r.request.1 = []) := fun a m =>
      (List.mem_or_eq_of_mem_set (by rwa [v] at m)).elim (h.early a) fun e => by rw [e]; exact ⟨old.1, new⟩
    have ln : z'.1.runs.length ≤ z.1.runs.length + (isStart (.reply e r p)).toNat := by rw [len, len, v]; simp
    rcases w with w | w
    · exact ⟨⟨i, b, ea, by unfold late; rw [w.1]; exact h.late, by unfold pubs; rw [w.1]; exact h.pubs⟩, ln, met,
        fun τ m => .inl (w.1 ▸ m)⟩
    refine ⟨⟨i, b, ea, fun a m => ?_, w.2.2.2.1 ▸ h.pubs⟩, ln, met, fun τ m => (w.2.2.2.2 τ m).imp_right fun u => .inl ?_⟩
    · rcases List.mem_append.1 (w.2.2.1 ▸ m) with m | m
      exacts [h.late a m, by rw [List.mem_singleton.1 m]; exact old.1]
    · rw [show τ.2.1 = _ from congrArg Prod.snd u]; exact shut_after new
  | online x => cases x with
    | ora | look => exact same (congrArg _ mv) (congrArg _ mv) _
    | next e r p =>
      rcases mv.2 with u | ⟨j, d, u, v, w, k⟩
      · exact same mv.1 (congrArg _ u.2) _
      have lm := List.mem_of_getElem? u
      have old := h.late _ lm
      refine ⟨⟨i, b, mv.1 ▸ h.early, fun a m => (List.mem_or_eq_of_mem_set (by rwa [v] at m)).elim (h.late a) fun e => by rw [e]; exact old, ?_⟩,
        by rw [len, len, mv.1]; omega, met, fun τ m => (w τ m).imp_right fun u => .inl ?_⟩
      · split_ifs at k
        · obtain ⟨key, k, -⟩ := k
          exact fun a m => (List.mem_cons.1 (by rwa [k] at m)).elim (fun e => by rw [e]; exact old) (h.pubs a)
        · exact k ▸ h.pubs
      · rw [show τ.2.1 = _ from congrArg Prod.snd u]; intro bt r' m; cases m; exact q.resolve_right fun n => n.2 _ lm bt
    | sign e ts m =>
      rcases mv.2.2 with u | ⟨-, j, d, u, -, v, w⟩
      · exact same mv.1 (congrArg _ u.2) _
      refine ⟨⟨i, b, mv.1 ▸ h.early, fun a m => ?_, mv.2.1 ▸ h.pubs⟩, by rw [len, len, mv.1]; omega, met,
        fun τ m' => (w τ m').imp_right fun c => .inr ⟨e, ts, m, d, rfl, by rw [show τ.1 = j from congrArg Prod.fst c]; exact u,
          congrArg Prod.snd c⟩⟩
      rcases List.mem_append.1 (v ▸ m) with m | m
      exacts [h.late a m, by rw [List.mem_singleton.1 m]; exact h.late (j, d) (List.mem_of_getElem? u)]
theorem nobatch_step (hG : G.Ok) (x : Move G) {y} (h : Good z) (n : NoBatch z) (d : Does o x z y z') (u : ∀ j S key K, x ≠ .start j (.batch S key K)) :
    NoBatch z' ∧ (isWave x → z' = z) := by
  obtain ⟨-, mv⟩ := Core.step hG x z y z' h.duty d
  have set {l : List (Party G × Transcript G)} {e : ℕ} {j d r} (v : l[e]? = some (j, d)) (w : ∀ a ∈ l, ¬ Batched a.2.task) :
      ∀ a ∈ l.set e (j, ⟨d.task, r :: d.past⟩), ¬ Batched a.2.task := fun a m =>
    (List.mem_or_eq_of_mem_set m).elim (w a) fun c => by rw [c]; exact w (j, d) (List.mem_of_getElem? v)
  have same (e : early z' = early z) (e' : z'.2 = z.2) : NoBatch z' := ⟨e ▸ n.1, by unfold late; rw [e']; exact n.2⟩
  rcases x with ⟨j, t⟩ | ⟨e, r, p⟩ | _ | _ | _ | ⟨e, r, p⟩ | _ | _
  · refine ⟨mv.2.elim (fun v => same v.2 mv.1) fun v => ⟨fun a m => ?_, by unfold late; rw [mv.1]; exact n.2⟩, nofun⟩
    rcases List.mem_append.1 (v.2.1 ▸ m) with m | m
    exacts [n.1 a m, by rw [List.mem_singleton.1 m]; exact fun ⟨S, key, K, e⟩ => u j S key K (by rw [← e])]
  · refine ⟨?_, nofun⟩
    rcases mv with v | ⟨j, d, v, w, k⟩
    · exact same v.2.1 v.2.2
    refine ⟨w ▸ set v n.1, k.elim (fun k => by unfold late; rw [k.1]; exact n.2) fun k a m => ?_⟩
    rcases List.mem_append.1 (k.2.2.1 ▸ m) with m | m
    exacts [n.2 a m, by rw [List.mem_singleton.1 m]; exact fun bt => n.1 (j, d) (List.mem_of_getElem? v) (batched_after (d := ⟨d.task, r :: d.past⟩) bt)]
  · exact ⟨same mv.1 mv.2, nofun⟩
  · exact ⟨(show z' = z from mv) ▸ n, nofun⟩
  · exact ⟨(show z' = z from mv) ▸ n, nofun⟩
  · exact ⟨mv.2.elim (fun v => v.2 ▸ n) fun ⟨_, _, v, w, _⟩ => ⟨mv.1 ▸ n.1, w ▸ set v n.2⟩, nofun⟩
  · rcases mv.2.2 with v | ⟨-, j, d, v, bt, -⟩
    · exact ⟨v.2 ▸ n, fun _ => v.2⟩
    · refine (n.2 _ (List.mem_of_getElem? v) ?_).elim
      rcases ht : d.task with _ | _ | _ <;> simp only [ht] at bt <;> first | exact ⟨_, _, _, rfl⟩ | cases bt
  · exact ⟨(show z' = z from mv) ▸ n, nofun⟩
end MoulinMajority.Sessions
