import MoulinHelped.Threshold.Proof.Lineage.Core
open Common.Hop MoulinMajority MoulinHelped.ByteMove.Tie
noncomputable section
namespace MoulinHelped.Lineage
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped MoulinHelped.Approvals.Core MoulinHelped.Linking MoulinHelped.Linking.Core MoulinHelped.ByteMove.Tie MoulinHelped.Linking.Mch
open MoulinHelped.Approvals (Does Flew)
open Common.Hop (leaves_bind leaves_map)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {o : Oracles} {z z' : GameState G} {w : World G} {s : State G}

theorem set_same {A : Type} {l : List A} {c : ℕ} {a} (h : l[c]? = some a) : l.set c a = l := by
  obtain ⟨u, rfl⟩ := List.getElem?_eq_some_iff.1 h; exact List.set_getElem_self u
theorem start_idle {j t y} (d : Does o (.start j t) z y z') (n : ¬ Flew y) : z' = z := by
  have : At o (fun r => ¬ Flew r.1.1 → (r.1.2, r.2) = z) (answer Task.plan μ₀ (.start j t) z.1 z.2) := by
    rw [answer_start]
    refine at_then o (at_pure (P := (· = ((z.2.share t j).isSome, z.2))) rfl) fun b s' u => ?_
    cases u
    split_ifs
    exacts [at_pure fun n => (n ⟨_, rfl⟩).elim, at_pure fun _ => rfl]
  exact does_at d this n
theorem start_runs {j t y} (d : Does o (.start j t) z y z') : z'.1.runs = z.1.runs ∨ ∃ a, z'.1.runs = z.1.runs ++ [a] := by
  have : At o (fun r => r.1.2.runs = z.1.runs ∨ ∃ a, r.1.2.runs = z.1.runs ++ [a]) (answer Task.plan μ₀ (.start j t) z.1 z.2) := by
    rw [answer_start]
    refine at_then o (at_pure (P := (· = ((z.2.share t j).isSome, z.2))) rfl) fun b s' u => ?_
    cases u
    split_ifs
    exacts [at_pure (.inr ⟨_, rfl⟩), at_pure (.inl rfl)]
  exact does_at d this
theorem reply_idle {e r p y} (d : Does o (.reply e r p) z y z') (n : ∀ a ∈ z.1.runs[e]?, a.wait = none) : z' = z := by
  have h : z.1.hears e r p = none := by
    rcases hh : z.1.hears e r p with _ | y
    · rfl
    rcases ha : z.1.runs[e]? with _ | a
    · simp [World.hears, ha] at hh
    · simp [World.hears, ha, Run.take, n a ha] at hh
  exact does_at (U := fun r => (r.1.2, r.2) = z) d (by rw [answer_reply_none _ _ _ h]; exact at_pure rfl)
theorem stop_runs {e y} (d : Does o (.abort e) z y z') : z' = z ∧ z.1.runs[e]? = none ∨
    ∃ a ∈ z.1.runs[e]?, z' = ({ z.1 with runs := z.1.runs.set e { a with wait := none } }, z.2) := by
  refine does_at (U := fun r => (r.1.2, r.2) = z ∧ z.1.runs[e]? = none ∨
    ∃ a ∈ z.1.runs[e]?, (r.1.2, r.2) = ({ z.1 with runs := z.1.runs.set e { a with wait := none } }, z.2)) d ?_
  rw [answer_stop]
  rcases ha : z.1.runs[e]? with _ | a
  exacts [at_pure (.inl ⟨rfl, rfl⟩), at_pure (.inr ⟨a, rfl, rfl⟩)]
theorem reply_runs {e r p y a} (d : Does o (.reply e r p) z y z') (ok : EarlyOk a) (ha : z.1.runs[e]? = some a) (wt : a.wait.isSome) :
    ∃ a', z'.1.runs = z.1.runs.set e a' ∧ (a'.wait.isSome → Flew y ∧ z'.2 = z.2) := by
  obtain ⟨w, s⟩ := z
  refine does_at (U := fun x => ∃ a', x.1.2.runs = w.runs.set e a' ∧ (a'.wait.isSome → Flew x.1.1 ∧ x.2 = s)) d ?_
  rcases hh : w.hears e r p with _ | x | q
  · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 wt
    obtain ⟨m, b, hm, -⟩ := ok k hk
    simp [World.hears, show w.runs[e]? = some a from ha, Run.take, hk, hm] at hh
  · rw [answer_reply_word _ _ _ ha hh]; exact at_pure ⟨_, rfl, nofun⟩
  rw [answer_reply _ _ _ ha hh]
  refine at_then o (P := fun y => y.1.runs = w.runs ∧ y.2 = s) ?_ fun w₁ s₁ u => ?_
  · unfold World.drawn
    rcases (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid with _ | I
    · exact at_pure ⟨rfl, rfl⟩
    · dsimp only; split_ifs
      exacts [at_pure ⟨rfl, rfl⟩, at_map (at_map (at_any fun _ => ⟨rfl, rfl⟩))]
  obtain ⟨e₁, rfl⟩ := u
  refine at_then o (P := fun y => y.2 = s₁) ?_ fun v s₂ u => ?_
  · split_ifs
    exacts [at_map (at_any fun _ => rfl), at_pure rfl]
  obtain rfl : s₂ = s₁ := u
  rw [← e₁]
  cases q with
  | ask x _ => exact x.elim
  | fail => exact at_pure ⟨_, rfl, nofun⟩
  | send m k => exact at_pure ⟨_, rfl, fun _ => ⟨⟨_, rfl⟩, rfl⟩⟩
  | done κ =>
    rw [settle_done]
    rcases hI : ({ heard a r p v with result := some κ } : PrepRun G).transcript.sid with _ | I
    · rw [pass_none (h := hI)]; exact at_pure ⟨_, rfl, nofun⟩
    rw [pass_eq (h := hI)]
    refine at_then o (P := fun y => y.1.runs = w₁.runs.set e { heard a r p v with result := some κ }) ?_ fun w' s' u =>
      at_map (at_any fun _ => ⟨_, u, nofun⟩)
    unfold World.firstAt; split_ifs
    exacts [at_pure rfl, at_map (at_map (at_pure rfl))]
theorem wave_ready {e ts m y} (d : Does o (.online (.sign e ts m)) z y z') (f : Flew y) :
    ts ≠ [] ∧ ∃ a ∈ z.2.runs[e]?, ∃ pool, a.result = some (some pool) := by
  refine (does_after (U := fun r => Flew r.1 → ts ≠ [] ∧ ∃ a ∈ z.2.runs[e]?, ∃ pool, a.result = some (some pool)) d ?_).2 f
  rcases ha : z.2.runs[e]? with _ | a
  · simp only [State.answer, ha]; exact at_pure fun u => (not_flew_quiet u).elim
  rcases hp : a.result with _ | _ | pool <;> simp only [State.answer, ha, hp]
  iterate 2 exact at_pure fun u => (not_flew_quiet u).elim
  generalize (z.2.attemptsSpent + if a.transcript.task.IsSpender a.party then ts.length else 0) = met
  split_ifs with c
  exacts [at_any fun _ _ => ⟨c.1, a, rfl, pool, hp⟩, at_pure fun u => (not_flew_quiet u).elim]

def Dry : PostCommit G (Option ReadyBatch) → Prop
  | .done b => b = none | .fail => True | .send _ k => ∀ r l, Dry (k r l) | .ask _ k => ∀ y, Dry (k y)
theorem dry_map {β : Type} (p : PostCommit G β) : Dry ((fun _ => none) <$> p) := by
  induction p with
  | done a => rfl
  | fail => trivial
  | send m k ih => exact ih
  | ask x k ih => exact ih
def Wet (s : State G) : Prop := ∀ a ∈ s.runs, ByteMove.Tie.Plain a.transcript ∨ (∀ p, a.result ≠ some (some p)) ∧ ∀ k ∈ a.wait, ∀ r l, Dry (k r l)
theorem settle_wet (wide : Bool → X Vals) {c : ℕ} {p : PostCommit G (Option ReadyBatch)} {a : OnlineRun G} (h : s.runs[c]? = some a) (ok : Wet s)
    (g : ByteMove.Tie.Plain a.transcript ∨ Dry p) : Leaves (fun r => Wet r.2) (State.settle (hooks wide) c p s) := by
  have A := ok a (List.mem_of_getElem? h)
  induction p generalizing s with
  | done x =>
    intro b m
    change b ∈ s.runs.modify c _ at m
    rw [List.modify_eq_set_getElem?, h] at m
    refine (List.mem_or_eq_of_mem_set m).elim (ok b) fun e => e ▸ g.elim .inl fun u => A.imp_right fun v => ⟨?_, v.2⟩
    cases (show x = none from u); nofun
  | fail => exact ok
  | send m k ih =>
    simp only [State.settle, h, Option.elim, pure_bind, Option.getD_some]
    exact fun b u => (List.mem_or_eq_of_mem_set u).elim (ok b) fun e => e ▸ g.elim .inl fun u =>
      A.imp_right fun v => ⟨v.1, fun k' e => by cases e; exact u⟩
  | ask x k ih =>
    simp only [State.settle, h, Option.elim]
    exact leaves_bind (p := s.serve a x) (serve_leaves s a x) fun r ⟨e₁, _⟩ =>
      ih r.1 (e₁ ▸ h) (fun b m => ok b (e₁ ▸ m)) (g.imp_right (· r.1))
theorem wet_next {e r p y} (d : Does o (.online (.next e r p)) z y z') (pl : r.request.1 = []) (ok : Wet z.2) : Wet z'.2 := by
  refine (does_after (U := fun r => Wet r.2) d (of_leaves o ?_)).2
  rcases ha : z.2.runs[e]? with _ | a
  · simp only [State.answer, ha]; exact ok
  rcases hu : a.take z.2.tags (fun _ => False) r p with _ | u <;> simp only [State.answer, ha, hu]
  · exact ok
  have A := ok a (List.mem_of_getElem? ha)
  have ok₁ : Wet { z.2 with runs := z.2.runs.set e { a with wait := none, transcript := ⟨a.transcript.task, r :: a.transcript.past⟩ } } := fun b m =>
    (List.mem_or_eq_of_mem_set m).elim (ok b) fun c => c ▸ A.imp (plain_cons pl) fun v => ⟨v.1, nofun⟩
  obtain ⟨k, m, b, hk, hm, ⟨_, rfl, -⟩ | ⟨rfl, -⟩⟩ := take_some hu
  · exact ok₁
  · exact settle_wet _ (List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha).1) ok₁ (A.imp (plain_cons pl) fun v => v.2 k hk r _)
theorem wet_wave {e ts m y} (d : Does o (.online (.sign e ts m)) z y z') (ok : Wet z.2) : Wet z'.2 := by
  refine (does_after (U := fun r => Wet r.2) d (of_leaves o ?_)).2
  rcases ha : z.2.runs[e]? with _ | a
  · simp only [State.answer, ha]; exact ok
  rcases hp : a.result with _ | _ | pool <;> simp only [State.answer, ha, hp]
  iterate 2 exact ok
  generalize (z.2.attemptsSpent + if a.transcript.task.IsSpender a.party then ts.length else 0) = met
  split_ifs
  swap; · exact ok
  refine settle_wet (fun _ => drawWideMask) (a := ⟨a.party, ⟨a.transcript.task, { request := (ts, m) } :: a.transcript.past⟩, a.own, [], none, none⟩)
    (by rw [← List.length_set (as := z.2.runs) (i := e)]; exact List.getElem?_concat_length) (fun b u => ?_) (.inr (dry_map _))
  rcases List.mem_append.1 u with u | u
  · exact (List.mem_or_eq_of_mem_set u).elim (ok b) fun c =>
      c ▸ .inl ((ok a (List.mem_of_getElem? ha)).resolve_right fun v => v.1 pool hp)
  · rw [List.mem_singleton.1 u]; exact .inr ⟨nofun, nofun⟩
theorem plain_after {d : Transcript G} (p : ByteMove.Tie.Plain d) : ByteMove.Tie.Plain d.afterCommit := fun r m => by
  unfold Transcript.afterCommit at m; split_ifs at m
  · exact p r m
  simp only [List.mem_reverse, List.mem_append, List.mem_cons] at m
  rcases m with m | rfl | m
  · exact p r (List.mem_reverse.1 (List.mem_of_mem_take m))
  · unfold Transcript.reply
    rcases u : d.past.reverse[7 - 1]? with _ | x
    · rw [List.getD_eq_getElem?_getD, u]; rfl
    · rw [List.getD_eq_getElem?_getD, u]; exact p x (List.mem_reverse.1 (List.mem_of_getElem? u))
  · exact p r (List.mem_reverse.1 (List.mem_of_mem_drop m))
theorem enter_wet (e : Entry G) (s : State G) (ok : Wet s) (pl : ByteMove.Tie.Plain e.transcript) : Leaves (fun r => Wet r.2) (State.enter realHooks e s) := by
  unfold State.enter
  have go (r : OutputShares × PostCommit G (Option ReadyBatch)) : Leaves (fun r => Wet r.2) (State.settle realHooks s.runs.length r.2
      { s with runs := s.runs ++ [⟨e.party, e.transcript, (e.runNo, r.1), [], none, none⟩] }) :=
    settle_wet (fun _ => drawWideMask) (a := ⟨e.party, e.transcript, (e.runNo, r.1), [], none, none⟩) (by simp)
      (fun b m => (List.mem_append.1 m).elim (ok b) fun m => List.mem_singleton.1 m ▸ .inl pl) (.inl pl)
  dsimp only
  split
  exacts [leaves_bind (leaves_true _) fun r _ => go r, go (_, _), go (_, _)]
theorem wet_reply {e r p y} (d : Does o (.reply e r p) z y z') (pl : r.request.1 = []) (early : ∀ a ∈ z.1.runs, ByteMove.Tie.Plain a.transcript) (ok : Wet z.2) :
    Wet z'.2 := by
  obtain ⟨w, s⟩ := z
  refine does_at (U := fun x => Wet x.2) d ?_
  rcases hh : w.hears e r p with _ | y
  · rw [answer_reply_none _ _ _ hh]; exact at_pure ok
  obtain ⟨a, ha, ⟨x, rfl, -⟩ | ⟨k, m, b, l, -, -, rfl, -⟩⟩ := hears_some hh
  · rw [answer_reply_word _ _ _ ha hh]; exact at_pure ok
  rw [answer_reply _ _ _ ha hh]
  refine at_then o (P := fun y => y.2 = s) ?_ fun w₁ s₁ u => ?_
  · unfold World.drawn
    rcases (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid with _ | I
    · exact at_pure rfl
    · dsimp only; split_ifs
      exacts [at_pure rfl, at_map (at_map (at_any fun _ => rfl))]
  obtain rfl : s₁ = s := u
  refine at_then o (P := fun y => y.2 = s₁) ?_ fun v s₂ u => ?_
  · split_ifs
    exacts [at_map (at_any fun _ => rfl), at_pure rfl]
  obtain rfl : s₂ = s₁ := u
  generalize k r l = q
  cases q with
  | ask x _ => exact x.elim
  | fail => exact at_pure ok
  | send m k => exact at_pure ok
  | done κ =>
    rw [settle_done]
    rcases hI : ({ heard a r p v with result := some κ } : PrepRun G).transcript.sid with _ | I
    · rw [pass_none (h := hI)]; exact at_pure ok
    rw [pass_eq (h := hI)]
    refine at_then o (P := fun y => y.2 = s₂) ?_ fun w' s' u => ?_
    · unfold World.firstAt; split_ifs
      exacts [at_pure rfl, at_map (at_map (at_pure rfl))]
    · obtain rfl : s' = s₂ := u
      exact at_map (of_leaves o (enter_wet _ _ ok (plain_after (plain_cons pl (early a (List.mem_of_getElem? ha))))))

theorem brief_ready {e ts m x y} (d : Does o (.online (.fastSign e ts m x)) z y z') (f : Flew y) :
    ts ≠ [] ∧ ∃ a ∈ z.2.runs[e]?, a.party ∈ a.transcript.task.signers ∧ ∃ pool, a.result = some (some pool) := by
  refine (does_after (U := fun r => Flew r.1 → ts ≠ [] ∧ ∃ a ∈ z.2.runs[e]?, a.party ∈ a.transcript.task.signers ∧ ∃ pool, a.result = some (some pool)) d ?_).2 f
  rcases ha : z.2.runs[e]? with _ | a
  · simp only [State.answer, ha]; exact at_pure fun u => (not_flew_quiet u).elim
  rcases hp : a.result with _ | _ | pool <;> simp only [State.answer, ha, hp]
  iterate 2 exact at_pure fun u => (not_flew_quiet u).elim
  generalize (z.2.attemptsSpent + if a.transcript.task.IsSpender a.party then ts.length else 0) = met
  split_ifs with c
  exacts [at_any fun _ _ => ⟨c.1, a, rfl, c.2.2.2.2, pool, hp⟩, at_pure fun u => (not_flew_quiet u).elim]
structure Calm (new : ℕ → Prop) (s s' : State G) : Prop where
  runs : ∀ (e : ℕ) a a', s.runs[e]? = some a → s'.runs[e]? = some a' → a.wait = none → a'.wait = none
  side : ∀ y ∈ s'.fast.waits, new y.1 ∨ y.1 ∈ s.fast.waits.map (·.1)
theorem Calm.refl (new) (s : State G) : Calm new s s := ⟨fun _ _ _ u v w => by cases u.symm.trans v; exact w, fun _ m => .inr (List.mem_map_of_mem m)⟩
theorem settle_calm (wide : Bool → X Vals) {c : ℕ} {p : PostCommit G (Option ReadyBatch)} : Leaves (fun r => r.2.fast = s.fast ∧
    ∀ e ≠ c, r.2.runs[e]? = s.runs[e]?) (State.settle (hooks wide) c p s) := by
  induction p generalizing s with
  | done x => exact ⟨rfl, fun e n => List.getElem?_modify_ne _ _ n.symm⟩
  | fail => exact ⟨rfl, fun _ _ => rfl⟩
  | send m k ih =>
    rcases h : s.runs[c]? with _ | a <;> simp only [State.settle, h, Option.elim, pure_bind, Option.getD_some]
    exacts [⟨rfl, fun _ _ => rfl⟩, ⟨rfl, fun e n => List.getElem?_set_ne n.symm⟩]
  | ask x k ih =>
    rcases h : s.runs[c]? with _ | a <;> simp only [State.settle, h, Option.elim]
    · exact ⟨rfl, fun _ _ => rfl⟩
    exact leaves_bind (p := s.serve a x) (serve_leaves s a x) fun r ⟨e₁, _, e₄, _⟩ =>
      leaves_mono (ih r.1) fun _ u => ⟨u.1.trans e₄, e₁ ▸ u.2⟩
theorem calm_new {s₀ s' : State G} {b} (h : Calm (fun _ => False) s₀ s) (l : s.runs.length = s₀.runs.length)
    (u : s'.fast = s.fast ∧ ∀ e ≠ s₀.runs.length, s'.runs[e]? = (s.runs ++ [b])[e]?) : Calm (fun _ => False) s₀ s' :=
  ⟨fun e a a' v v' w => by
    have lt := (List.getElem?_eq_some_iff.1 v).1
    rw [u.2 e lt.ne, List.getElem?_append_left (l ▸ lt)] at v'
    exact h.runs e a a' v v' w, u.1 ▸ h.side⟩
theorem calm_set {e a} (a') (ha : s.runs[e]? = some a) (u : a.wait = none → a'.wait = none) {s' : State G} (r : s'.runs = s.runs.set e a')
    (d : s'.fast = s.fast) : Calm (fun _ => False) s s' :=
  ⟨fun n b b' v v' w => by
    by_cases c : e = n
    · subst c; rw [r, List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha).1] at v'
      cases v'; cases ha.symm.trans v; exact u w
    · rw [r, List.getElem?_set_ne c] at v'; cases v.symm.trans v'; exact w,
    fun y m => .inr (List.mem_map_of_mem (d ▸ m))⟩
theorem next_idle {e r p y} (d : Does o (.online (.next e r p)) z y z') (n : ∀ a ∈ z.2.runs[e]?, a.wait = none) : z' = z := by
  obtain ⟨u, v⟩ := does_after (U := fun r => r.2 = z.2) d (by
    rcases ha : z.2.runs[e]? with _ | a
    · simp only [State.answer, ha]; exact at_pure rfl
    · simp only [State.answer, ha, Run.take, n a ha]; exact at_pure rfl)
  exact Prod.ext u v
theorem calm_next {e r p y} (d : Does o (.online (.next e r p)) z y z') : Calm (fun _ => False) z.2 z'.2 := by
  by_cases n : ∀ a ∈ z.2.runs[e]?, a.wait = none
  · rw [next_idle d n]; exact .refl ..
  push Not at n
  obtain ⟨a, ha, n⟩ := n
  refine (does_after (U := fun r => Calm (fun _ => False) z.2 r.2) d (of_leaves o ?_)).2
  rcases hu : a.take z.2.tags (fun _ => False) r p with _ | x | q <;> simp only [State.answer, Option.mem_def.1 ha, hu]
  · exact .refl ..
  · exact calm_set _ ha (fun _ => rfl) rfl rfl
  refine leaves_mono (settle_calm fun _ => drawWideMask) fun y u => ⟨fun k b b' v v' w => ?_, fun v m => .inr (List.mem_map_of_mem (u.1 ▸ m))⟩
  by_cases c : k = e
  · subst c; cases ha.symm.trans v; exact (n w).elim
  · rw [u.2 k c, List.getElem?_set_ne (Ne.symm c)] at v'; cases v.symm.trans v'; exact w
theorem calm_wave {e ts m y} (d : Does o (.online (.sign e ts m)) z y z') : Calm (fun _ => False) z.2 z'.2 := by
  refine (does_after (U := fun r => Calm (fun _ => False) z.2 r.2) d (of_leaves o ?_)).2
  rcases ha : z.2.runs[e]? with _ | a
  · simp only [State.answer, ha]; exact .refl ..
  rcases hp : a.result with _ | _ | pool <;> simp only [State.answer, ha, hp]
  iterate 2 exact .refl ..
  generalize (z.2.attemptsSpent + if a.transcript.task.IsSpender a.party then ts.length else 0) = met
  split_ifs
  swap; · exact .refl ..
  generalize ({ pool with image := fun τ => if τ ∈ ts then none else pool.image τ } : ReadyBatch) = left
  exact leaves_mono (settle_calm fun _ => drawWideMask) fun y u => calm_new (s := { z.2 with runs := z.2.runs.set e { a with result := some (some left) } })
    (calm_set { a with result := some (some left) } ha id rfl rfl) List.length_set u
theorem calm_reply {e r p y} (d : Does o (.reply e r p) z y z') : Calm (fun _ => False) z.2 z'.2 := by
  obtain ⟨w, s⟩ := z
  refine does_at (U := fun x => Calm (fun _ => False) s x.2) d ?_
  have ok := Calm.refl (fun _ => False) s
  rcases hh : w.hears e r p with _ | y
  · rw [answer_reply_none _ _ _ hh]; exact at_pure ok
  obtain ⟨a, ha, ⟨x, rfl, -⟩ | ⟨k, m, b, l, -, -, rfl, -⟩⟩ := hears_some hh
  · rw [answer_reply_word _ _ _ ha hh]; exact at_pure ok
  rw [answer_reply _ _ _ ha hh]
  refine at_then o (P := fun y => y.2 = s) ?_ fun w₁ s₁ u => ?_
  · unfold World.drawn
    rcases (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid with _ | I
    · exact at_pure rfl
    · dsimp only; split_ifs
      exacts [at_pure rfl, at_map (at_map (at_any fun _ => rfl))]
  obtain rfl : s₁ = s := u
  refine at_then o (P := fun y => y.2 = s₁) ?_ fun v s₂ u => ?_
  · split_ifs
    exacts [at_map (at_any fun _ => rfl), at_pure rfl]
  obtain rfl : s₂ = s₁ := u
  generalize k r l = q
  cases q with
  | ask x _ => exact x.elim
  | fail => exact at_pure ok
  | send m k => exact at_pure ok
  | done κ =>
    rw [settle_done]
    rcases hI : ({ heard a r p v with result := some κ } : PrepRun G).transcript.sid with _ | I
    · rw [pass_none (h := hI)]; exact at_pure ok
    rw [pass_eq (h := hI)]
    refine at_then o (P := fun y => y.2 = s₂) ?_ fun w' s' u => ?_
    · unfold World.firstAt; split_ifs
      exacts [at_pure rfl, at_map (at_map (at_pure rfl))]
    obtain rfl : s' = s₂ := u
    refine at_map (of_leaves o ?_)
    generalize World.entryAt _ _ _ _ = en
    have go (r : OutputShares × PostCommit G (Option ReadyBatch)) : Leaves (fun r => Calm (fun _ => False) s' r.2) (State.settle realHooks s'.runs.length r.2
        { s' with runs := s'.runs ++ [⟨en.party, en.transcript, (en.runNo, r.1), [], none, none⟩] }) :=
      leaves_mono (settle_calm fun _ => drawWideMask) fun y u => calm_new ok rfl u
    show Leaves _ (State.enter realHooks en s')
    unfold State.enter; dsimp only
    split
    exacts [leaves_bind (leaves_true _) fun r _ => go r, go (_, _), go (_, _)]
theorem brief_form {e ts m x y} (d : Does o (.online (.fastSign e ts m x)) z y z') (ok : Wet z.2) : Wet z'.2 ∧
    Calm (· = z.2.runs.length) z.2 z'.2 ∧ ∀ a ∈ z'.2.runs[z.2.runs.length]?, a.wait = none := by
  refine (does_after (U := fun r => Wet r.2 ∧ Calm (· = z.2.runs.length) z.2 r.2 ∧ ∀ a ∈ r.2.runs[z.2.runs.length]?, a.wait = none) d
    (of_leaves o ?_)).2
  have same : Wet z.2 ∧ Calm (· = z.2.runs.length) z.2 z.2 ∧ ∀ a ∈ z.2.runs[z.2.runs.length]?, a.wait = none := ⟨ok, .refl .., by simp⟩
  rcases ha : z.2.runs[e]? with _ | a
  · simp only [State.answer, ha]; exact same
  rcases hp : a.result with _ | _ | pool <;> simp only [State.answer, ha, hp]
  iterate 2 exact same
  generalize (z.2.attemptsSpent + if a.transcript.task.IsSpender a.party then ts.length else 0) = met
  split_ifs
  swap; · exact same
  generalize ({ pool with image := fun τ => if τ ∈ ts then none else pool.image τ } : ReadyBatch) = left
  let a' : OnlineRun G := { a with result := some (some left) }
  let b : OnlineRun G := ⟨a.party, ⟨a.transcript.task, { request := (ts, m), fast := true } :: a.transcript.past⟩, a.own, [], none, none⟩
  have hb : (z.2.runs.set e a' ++ [b])[z.2.runs.length]? = some b := by simp
  refine leaves_mono (brief_real (a := b) hb storeless_short) fun y u => ?_
  obtain ⟨log, r⟩ := u.runs
  replace r : y.2.runs = z.2.runs.set e a' ++ [{ b with log := log }] := by rw [r]; simp [a']
  refine ⟨fun c mc => ?_, ⟨fun k c c' v v' w => ?_, fun v mv => (u.side v mv).symm.imp (·.1) List.mem_map_of_mem⟩, by simp [r, b]⟩
  · rcases List.mem_append.1 (r ▸ mc) with v | v
    · exact (List.mem_or_eq_of_mem_set v).elim (ok c) fun k => k ▸ .inl ((ok a (List.mem_of_getElem? ha)).resolve_right fun v => v.1 pool hp)
    · rw [List.mem_singleton.1 v]; exact .inr ⟨nofun, nofun⟩
  · rw [r, List.getElem?_append_left (by simpa using (List.getElem?_eq_some_iff.1 v).1)] at v'
    exact (calm_set a' (s' := { z.2 with runs := z.2.runs.set e a' }) ha id rfl rfl).runs k c c' v v' w
theorem onward_form {e r x y} (d : Does o (.online (.fastNext e r x)) z y z') (i : Sane z) (pl : r.request.1 = []) (ok : Wet z.2) :
    z' = z ∨ e ∈ z.2.fast.waits.map (·.1) ∧ Wet z'.2 ∧ Calm (fun _ => False) z.2 z'.2 := by
  obtain ⟨u, v⟩ := does_after (U := fun r => r.2 = z.2 ∨ e ∈ z.2.fast.waits.map (·.1) ∧ Wet r.2 ∧ Calm (fun _ => False) z.2 r.2) d
    (of_leaves o (by
      rcases ha : z.2.runs[e]? with _ | a
      · simp only [State.answer, ha]; exact .inl rfl
      rcases hk : z.2.fast.waits.lookup e with _ | k <;> simp only [State.answer, ha, hk]
      · exact .inl rfl
      obtain ⟨l₁, l₂, ek, -⟩ := List.lookup_eq_some_iff.1 hk
      have mem : e ∈ z.2.fast.waits.map (·.1) := by simp [ek]
      refine leaves_mono (brief_real (a := { a with transcript := ⟨a.transcript.task, r :: a.transcript.past⟩ })
        (List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha).1) ((i.side (e, k) (by simp [ek])).1 r 0)) fun y u => .inr ⟨mem, ?_⟩
      obtain ⟨log, e₀⟩ := u.runs
      replace e₀ : y.2.runs = z.2.runs.set e { a with transcript := ⟨a.transcript.task, r :: a.transcript.past⟩, log := log } := e₀.trans (List.set_set ..)
      exact ⟨fun b m => (by
          rw [e₀] at m
          rcases List.mem_or_eq_of_mem_set m with m | rfl
          exacts [ok b m, (ok a (List.mem_of_getElem? ha)).imp_left (plain_cons pl)]),
        (calm_set { a with transcript := ⟨a.transcript.task, r :: a.transcript.past⟩, log := log } (s' := { z.2 with runs := y.2.runs }) ha id e₀ rfl).runs, fun v m => .inr ((u.side v m).elim
          (fun m => List.mem_map_of_mem (List.mem_of_mem_filter m)) fun c => c.1 ▸ mem)⟩))
  exact v.imp_left (Prod.ext u)
end MoulinHelped.Lineage
