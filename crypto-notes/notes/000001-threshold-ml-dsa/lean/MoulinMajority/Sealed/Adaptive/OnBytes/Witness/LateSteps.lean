import MoulinMajority.Sealed.Adaptive.OnBytes.Witness.LateBase
import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.NodesDepth
import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.WorldSteps
/-! # Single steps of a process beside its copy -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Witness
open Classical Finset Common Common.Threshold Common.Hop
open Function hiding eval
open MoulinMajority.Adaptive.Sessions
open Shared.Games Moulin.Proof
variable {G : Setup} {V α β : Type} {N : Setting G V} {o : Tables G} {i : Party G}

theorem turns_each (x : ℕ → Party G → Command (types G V) ⊕ Bid) {w₀ : Config (onBytes N)} (fresh : w₀.log.events = []) : ∀ m, (∀ k < m, ∀ j, ∃ b, x k j = .inr b) →
    ∀ r ∈ outcomes o ((List.range m).mapM fun k => each G.n fun j => hears N j (x k j)) w₀, (∀ j, ¬ r.2.log.Corrupt j) ∧ (∀ j, r.2.state j = trail N o x w₀ j m) ∧
      ∀ j, stepsOf r.2 j = ((List.range m).map fun k => (x k j, heard N o x w₀ j k)).reverse
  | 0, _, r, mr => by cases mem_done.1 mr; exact ⟨by simp [Log.Corrupt, fresh], fun _ => rfl, by simp [stepsOf, fresh]⟩
  | m + 1, h, r, mr => by
    rw [List.range_succ, List.mapM_append] at mr
    obtain ⟨y, my, mr⟩ := mem_then.1 mr
    obtain ⟨v, mv, mr⟩ := mem_then.1 mr
    cases mem_done.1 mr
    rw [List.mapM_cons] at mv
    obtain ⟨z, mz, mv⟩ := mem_then.1 mv
    obtain rfl : v = ([z.1], z.2) := mem_done.1 mv
    obtain ⟨up, st, sp⟩ := turns_each x fresh m (fun k u => h k (by omega)) y my
    choose b hb using h m (by omega)
    obtain ⟨-, t⟩ := hears_each univ b id injective_id y.2 z (by simpa only [mem_univ, if_true, id, ← hb] using mz)
    refine ⟨fun j => (t.bad j).not.2 (up j), fun j => ?_, fun j => ?_⟩
    · rw [t.state, if_pos ⟨⟨mem_univ _, j, rfl⟩, up j⟩, st, ← hb]; rfl
    · rw [t.steps, if_pos ⟨⟨mem_univ _, j, rfl⟩, up j⟩, st, sp, ← hb, List.range_succ, List.map_append, List.reverse_append]; rfl
theorem open_cases (s : Store G × Desk G V) (p task period seed) : let d := (stepOf N o i s (.inr (.open p task period seed))).2.2
    d = s.2 ∨ ∃ t u v parts, Admits i s.1.1 t ∧ d = { s.2 with procs := update s.2.procs p (some { t := t, source := u, nonce := v, parts := parts }) } := by
  have kinds : ∀ x, x = eval o (ordered N s.1.1 (.inr (.open p task period seed))) → x = .inr (.copy p p) ∨ ∃ t u parts, x = .inr (.start p t u parts) := by
    rintro _ rfl
    rw [ordered, Sum.elim_inr, eval_map, Setting.order]
    split
    · rw [eval_bind, eval_bind, eval_pure]; split; exacts [.inr ⟨_, _, _, rfl⟩, .inl rfl]
    · exact .inl rfl
  rw [stepOf_eq]
  obtain c | ⟨t, u, parts, c⟩ := kinds _ rfl <;> rw [c, Desk.step] <;> split_ifs with h
  exacts [.inl (by simp only [update_eq_self]; rfl), .inl rfl, .inr ⟨t, u, _, parts, h.2.1, rfl⟩, .inl rfl]
theorem copy_eq (s : Store G × Desk G V) (h : s.2.procs 1 = none) :
    stepOf N o i s (.inr (.copy 0 1)) = ((.nothing, none), s.1, { s.2 with procs := update s.2.procs 1 (s.2.procs 0) }) := by
  rw [stepOf_eq, show eval o (ordered N s.1.1 (.inr (.copy 0 1))) = .inr (.copy 0 1) from rfl, Desk.step, if_pos h]; rfl
/-- The state with a at the place of process 1. -/
def beside (a : Proc G) (s : Store G × Desk G V) : Store G × Desk G V := (s.1, { s.2 with procs := update s.2.procs 1 (some a) })
theorem beside_zero (a : Proc G) (s : Store G × Desk G V) : (beside a s).2.procs 0 = s.2.procs 0 := by simp [beside]
theorem feed_beside {s : Store G × Desk G V} {a} (ha : s.2.procs 0 = some a) (c : Proc G) (y) :
    stepOf N o i (beside c s) (.inr (.feed 0 y)) = ((stepOf N o i s (.inr (.feed 0 y))).1, beside c (stepOf N o i s (.inr (.feed 0 y))).2) := by
  rw [feed_eq ((beside_zero c s).trans ha), feed_eq ha]
  show (took N o i s.1 s.2.armed a y).elim _ _ = _
  rcases took N o i s.1 s.2.armed a y with _ | z
  · rfl
  · simp only [Option.elim_some, beside, update_comm (show 1 ≠ 0 by decide)]
theorem feed_cases {s : Store G × Desk G V} {a} (ha : s.2.procs 0 = some a) (y) : let s' := stepOf N o i s (.inr (.feed 0 y)); let r := took N o i s.1 s.2.armed a y
    s'.2.2.procs 1 = s.2.procs 1 ∧ (r = none → s'.2.2.procs 0 = some a) ∧
      ∀ z, r = some z → (∃ n, s'.2.2.procs 0 = some { z.2 with age := n }) ∧ (z.2.depth ≠ 0 → s'.1.2 = some (z.2.t, z.2.rid, a.age)) := by
  rw [feed_eq ha]
  rcases took N o i s.1 s.2.armed a y with _ | z
  · exact ⟨rfl, fun _ => ha, nofun⟩
  · exact ⟨by simp, nofun, by rintro _ ⟨⟩; exact ⟨⟨if z.2.depth = 0 then 0 else a.age + 1, by simp⟩, fun u => if_neg u⟩⟩
/-- The task, the identifier, the draw and the first hash are the same. -/
def Kin (a b : Proc G) : Prop := b.t = a.t ∧ b.rid = a.rid ∧ b.source = a.source ∧ b.first = a.first
theorem Kin.disclosed {a b : Proc G} (h : Kin a b) (i) : disclosed b i = disclosed a i := by rw [Witness.disclosed, Witness.disclosed, h.1, h.2.1, h.2.2.1, h.2.2.2]
theorem reply_kin {st : Store G} {armed a y z} (deep : a.depth ≠ 0) (e : took N o i st armed a (.reply y) = some z) : Kin a z.2 := by
  have kin {w : Word G} {b : Proc G} (h : Kin a b) : Tidy (R := Want.Ans) (Calm (G := G) a.source) (fun y => ∀ z ∈ y, Kin a z.2) (pure (some (w, b))) := .ret fun _ m => by cases m; exact h
  have one (r handed tags sum list own) : Tidy (Calm a.source) (fun y => ∀ z ∈ y, Kin a z.2) (a.reply i N.form st.1 r handed tags sum list own) := by
    refine .next (.once trivial) fun _ => ?_
    split
    · exact kin ⟨rfl, rfl, rfl, rfl⟩
    have rest (b : Bool) : Tidy (Calm a.source) (fun y => ∀ z ∈ y, Kin a z.2) (if ¬ b ∨ r.request.1 ≠ [] then a.drop .nothing else do
        let th ← want (.hash (.view a.th r { list with of := only (taggers a.t a.depth) list }))
        let y ← a.inner i N.form st.1 (← a.coins i r.sid) a.th th 0 (.inr (.reply r handed tags))
        let a := { a with th := th, past := r :: a.past, memory := y.2 }
        match y.1.1 with
        | .sent b => do
          let last := i ∉ a.t.signers ∧ commits a.memory
          let z ← want (.close .view th (taggers a.t a.depth) last (a.bytes i N.form b (← want (.seeds a.source a.first)) y.1.2))
          pure (some (.sealed z, { a with live := ¬ last }))
        | .complaint j => a.drop (.complaint j)
        | _ => if ready a.memory then pure (some (.nothing, a)) else a.drop .nothing) := by
      split
      · exact kin ⟨rfl, rfl, rfl, rfl⟩
      refine .next (.once trivial) fun _ => .next (tidy_coins ..) fun _ => .next (tidy_inner ..) fun y => ?_
      dsimp only
      split
      · exact .next (.once rfl) fun _ => .next (.once trivial) fun _ => kin ⟨rfl, rfl, rfl, rfl⟩
      · exact kin ⟨rfl, rfl, rfl, rfl⟩
      · split <;> exact kin ⟨rfl, rfl, rfl, rfl⟩
    dsimp only
    split
    · exact (Tidy.pure trivial).next rest
    · cases sum
      exacts [(Tidy.pure (a := false) trivial).next rest, .next (.once trivial) rest]
  have kinds : ∀ x, x = eval (asks N o i st) (a.reads i N.form st.1 (.reply y)) → x = .pass ∨ x = .drop ∨ ∃ r h t m l c, x = .reply r h t m l c := by
    rintro _ rfl
    simp only [Proc.reads, if_neg deep]
    split_ifs <;> simp only [eval_bind, eval_pure]
    all_goals first | exact .inl trivial | exact .inr (.inl trivial) | (split; exacts [.inr (.inr ⟨_, _, _, _, _, _, rfl⟩), .inr (.inl rfl)])
  rw [took] at e
  obtain c | c | ⟨r, h, t, m, l, c', c⟩ := kinds _ rfl <;> rw [c, Proc.take] at e
  · split at e <;> cases e
  · split_ifs at e <;> cases e; exact ⟨rfl, rfl, rfl, rfl⟩
  split_ifs at e
  · exact (one r h t m l c').eval _ z e
  all_goals cases e
theorem sent_early {t : Task G} (g : (x : Need G) → x.Ans) (p : PreCommit G (PrepResult G)) (soon : ∀ s k, p = .send s k → s.step ≠ .commit) (b : Batch G) (hb : b.log = []) :
    commits { batch := some (eval g (send t false b p)).2 } = false := by
  cases p with
  | send s k =>
    have := soon s k rfl
    rw [send]; split_ifs <;> rw [eval_bind] <;> simp only [commits, eval_pure, Option.any_some, List.head?_cons] <;> revert this <;> cases s.step <;> simp
  | _ => simp [send, commits, hb]
theorem second_early {t : Task G} (q : PreCommit G (PrepResult G)) (lock : OnBytes.Along (Locked t) (fun n _ => n = lock t + 1) 0 q) (s k)
    (e : (match q with | .send _ k => k {} 0 | p => p) = .send s k) : s.step ≠ .commit := by
  cases q with
  | send s₀ k₀ =>
    have := lock.2 {} 0
    dsimp only at e
    rw [e] at this
    intro c
    have := this.1.2.1 (by rw [c])
    rw [OnBytes.lock] at this; split at this <;> omega
  | _ => cases e
theorem begin_early {t : Task G} {l : Shares G} (ok : Admits i l t) (g : (x : Need G) → x.Ans) :
    (eval g (Sessions.begin t i l {})).2.phases 0 = none ∧ commits (eval g (Sessions.begin t i l {})).2 = false := by
  have lock := along_lock ok.2.1 ok.1 ok.2.2.1
  unfold Sessions.begin
  rw [if_pos ⟨rfl, ok⟩]
  generalize t.plan.party t i = q at lock
  rw [eval_bind, eval_bind, eval_pure]
  exact ⟨rfl, sent_early g _ (second_early q lock) _ rfl⟩
/-- After the first reply the process has not reached its commit point. -/
theorem first_early {st : Store G} {armed t u v parts y z} (ok : Admits i st.1 t) (e : took N o i st armed { t := t, source := u, nonce := v, parts := parts } (.reply y) = some z)
    (live : z.2.live) : z.2.memory.phases 0 = none ∧ commits z.2.memory = false := by
  have inner (a : Proc G) (c old new k x) : (eval (asks N o i st) (a.inner i N.form st.1 c old new k x)).2 =
      (eval (fun z => eval (asks N o i st) (needs i N.form a.rid old (faceOf a.memory k) z)) (Sessions.step N.form.level i st.1 c a.memory k x)).2 := by
    rw [Proc.inner, eval_bind, eval_via]
    dsimp only
    split
    · split_ifs <;> rw [eval_bind] <;> rfl
    · rfl
  have kinds : ∀ x, x = eval (asks N o i st) (Proc.reads { t := t, source := u, nonce := v, parts := parts } i N.form st.1 (.reply y)) → x = .drop ∨ ∃ n l, x = .first n l := by
    rintro _ rfl
    simp only [Proc.reads, show ready ({} : Memory G) = false from rfl, show Proc.depth ({ t := t, source := u, nonce := v, parts := parts } : Proc G) = 0 from rfl]
    split_ifs <;> simp only [eval_pure]
    all_goals first | exact .inl trivial | (split; exacts [.inr ⟨_, _, rfl⟩, .inl rfl]) | contradiction
  rw [took] at e
  obtain c | ⟨n, l, c⟩ := kinds _ rfl <;> rw [c, Proc.take, if_neg (by simp)] at e
  · cases e; cases live
  change eval _ (Proc.begin ..) = _ at e
  rw [Proc.begin, eval_bind] at e
  split at e
  · cases e; cases live
  simp only [eval_bind, eval_pure] at e
  cases e
  dsimp only
  rw [inner]
  exact begin_early ok _
theorem stop_eq {s : Store G × Desk G V} {a} (ha : s.2.procs 1 = some a) (live : a.live) (waits : a.waits) (deep : a.depth ≠ 0) (early : a.memory.phases 0 = none ∧ commits a.memory = false) :
    ∃ m b, stepOf N o i s (.inr (.feed 1 .stop)) = ((.octets m, some (a.t, a.rid, a.age)), beside b s) := by
  have no : ¬ ((a.memory.phases 0).isSome ∨ commits a.memory) := by simp [early.1, early.2]
  rw [feed_eq ha, took, Proc.reads, eval_pure, if_neg (by simp [ready, early.1]), if_neg (not_or.2 ⟨deep, no⟩), Proc.take, if_neg (by simp [live])]
  dsimp only
  rw [if_pos waits, Proc.stop, if_neg no, eval_bind, eval_bind, eval_bind]
  exact ⟨_, _, Prod.ext (Prod.ext rfl (if_neg deep)) rfl⟩
theorem sign_names {s : Store G × Desk G V} {a k y m} (ha : s.2.procs 0 = some a) (e : (stepOf N o i s (.inr (.feed 0 (.sign k y)))).1.1 = .octets m) :
    ∃ l, decodeParts y = some (List.ofFn a.rid :: l) := by
  rw [feed_eq ha, took, Proc.reads, eval_pure] at e
  have no : eval (asks N o i s.1) (a.take i N.form s.1.1 s.2.armed .pass) = none := by rw [Proc.take]; split <;> rfl
  split at e
  · dsimp only at e
    split_ifs at e with c
    · rename_i u _; exact ⟨_, c.1 ▸ u⟩
    · rw [no] at e; cases e
  · rw [no] at e; cases e
end MoulinMajority.Adaptive.Sealed.OnBytes.Witness
