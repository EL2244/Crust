import MoulinHelped.Proof.CallSteps
import MoulinHelped.Proof.LinkCoreEarly
open MoulinMajority
noncomputable section
namespace MoulinHelped.ByteBlame.Road
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped.Linking MoulinHelped.Linking.Keep MoulinHelped.Linking.Mch
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open Common.Hop (leaves_bind leaves_map leaves_true)
open MoulinHelped.Linking.Core MoulinHelped.Linking.Keep.Core
variable {G : Setup} {g : Fix'} {s s' s'' : State G} {z z' z'' : GameState G} {hit : ℕ → Prop}

theorem Owns.refl (a : OnlineRun G) : Owns a a := ⟨rfl, fun _ _ => rfl⟩
theorem Owns.trans {a a' a'' : OnlineRun G} (h : Owns a'' a') (h' : Owns a' a) : Owns a'' a :=
  ⟨h.1.trans h'.1, fun x u => (h.2 x u).trans (h'.2 x u)⟩
theorem Owns.ready (a : OnlineRun G) (b : Option ReadyBatch) : Owns (a.ready b) a := by
  refine ⟨rfl, fun x u => ?_⟩
  cases b <;> simp [OnlineRun.ready, Function.update_of_ne u]
theorem lookup_cons_ne {β : Type} {e c : ℕ} {k : β} {L : List (ℕ × β)} (n : e ≠ c) : ((c, k) :: L).lookup e = L.lookup e := by
  simp [List.lookup_cons, beq_false_of_ne n]
theorem lookup_filter_ne {β : Type} {e c : ℕ} (n : e ≠ c) : ∀ L : List (ℕ × β), (L.filter (·.1 ≠ c)).lookup e = L.lookup e
  | [] => rfl
  | ⟨a, v⟩ :: L => by
    by_cases h : a = c
    · rw [List.filter_cons_of_neg (by simpa using h), lookup_filter_ne n L, List.lookup_cons]
      subst h; simp [beq_false_of_ne n]
    · rw [List.filter_cons_of_pos (by simpa using h), List.lookup_cons, List.lookup_cons, lookup_filter_ne n L]
structure Stays (hit : ℕ → Prop) (s s' : State G) : Prop where
  recs : s.stored ⊆ s'.stored
  runs : ∀ (e : ℕ) a, s.runs[e]? = some a → ∃ a', s'.runs[e]? = some a' ∧ a'.party = a.party ∧ a'.transcript.task = a.transcript.task ∧
    a.transcript.past <:+ a'.transcript.past ∧ Owns a' a ∧ (¬ hit e → a' = a)
  waits : ∀ e < s.runs.length, ¬ hit e → s'.fast.waits.lookup e = s.fast.waits.lookup e
theorem Stays.of_runs (h : s'.runs = s.runs) (r : s.stored ⊆ s'.stored) (w : s'.fast.waits = s.fast.waits) : Stays hit s s' :=
  ⟨r, fun _ a m => ⟨a, h ▸ m, rfl, rfl, List.suffix_rfl, .refl a, fun _ => rfl⟩, fun _ _ _ => by rw [w]⟩
theorem Stays.refl : Stays hit s s := .of_runs rfl (fun _ m => m) rfl
theorem Stays.trans (h : Stays hit s s') (h' : Stays hit s' s'') : Stays hit s s'' := ⟨List.Subset.trans h.1 h'.1, fun e a m => by
  obtain ⟨b, m1, a1, a2, a3, a4, a5⟩ := h.2 e a m; obtain ⟨c, m2, b1, b2, b3, b4, b5⟩ := h'.2 e b m1
  exact ⟨c, m2, b1.trans a1, b2.trans a2, a3.trans b3, b4.trans a4, fun n => (b5 n).trans (a5 n)⟩, fun e he n => by
  obtain ⟨b, m1, -⟩ := h.2 e _ (List.getElem?_eq_getElem he)
  exact (h'.3 e (List.getElem?_eq_some_iff.1 m1).1 n).trans (h.3 e he n)⟩
theorem Stays.mono {hit' : ℕ → Prop} (h : Stays hit s s') (u : ∀ e < s.runs.length, hit e → hit' e) : Stays hit' s s' :=
  ⟨h.1, fun e a m => let ⟨b, m1, a1, a2, a3, a4, a5⟩ := h.2 e a m
    ⟨b, m1, a1, a2, a3, a4, fun n => a5 fun c => n (u e (List.getElem?_eq_some_iff.1 m).1 c)⟩, fun e he n => h.3 e he fun c => n (u e he c)⟩
theorem stays_set {c a b} (h : s.runs[c]? = some a) (e : s'.runs = s.runs.set c b) (r : s'.stored = s.stored)
    (w : ∀ e, e ≠ c → s'.fast.waits.lookup e = s.fast.waits.lookup e) (e1 : b.party = a.party)
    (e2 : b.transcript.task = a.transcript.task) (e3 : a.transcript.past <:+ b.transcript.past) (e4 : Owns b a) : Stays (· = c) s s' := ⟨r ▸ fun _ m => m, fun n x m => by
  by_cases u : n = c
  · subst u; cases h.symm.trans m
    exact ⟨b, e ▸ List.getElem?_set_self (List.getElem?_eq_some_iff.1 h).1, e1, e2, e3, e4, fun n => (n rfl).elim⟩
  · exact ⟨x, e ▸ (List.getElem?_set_ne (Ne.symm u)).trans m, rfl, rfl, List.suffix_rfl, .refl x, fun _ => rfl⟩, fun e' _ n => w e' n⟩
theorem stays_add {b} (e : s'.runs = s.runs ++ [b]) (r : s'.stored = s.stored) (w : s'.fast.waits = s.fast.waits) : Stays hit s s' :=
  ⟨r ▸ fun _ m => m, fun _ x m =>
    ⟨x, e ▸ (List.getElem?_append_left (List.getElem?_eq_some_iff.1 m).1).trans m, rfl, rfl, List.suffix_rfl, .refl x, fun _ => rfl⟩,
    fun _ _ _ => by rw [w]⟩
theorem stays_past {b n} (v : Stays (· = n) s' s'') (e : s'.runs = s.runs ++ [b]) (r : s'.stored = s.stored) (w : s'.fast.waits = s.fast.waits)
    (l : s.runs.length = n) : Stays hit s s'' := ((stays_add e r w).trans v).mono fun _ u c => (u.ne (c.trans l.symm)).elim
theorem serve_stays (s : State G) (a : OnlineRun G) (x : Ask) : Leaves (fun r => Stays hit s r.2) (s.serve a x) := by
  cases x with
  | store key share => exact Stays.of_runs rfl (List.subset_cons_self ..) rfl
  | report key => exact Stays.of_runs rfl (fun _ m => m) rfl
  | _ => exact leaves_map _ fun _ => Stays.of_runs rfl (fun _ m => m) rfl
theorem settle_stays (wide : Bool → X Vals) (c : ℕ) (p : PostCommit G (Option ReadyBatch)) : ∀ s : State G,
    Leaves (fun r => Stays (· = c) s r.2) (State.settle (hooks wide) c p s) := by
  induction p with
  | done b =>
    intro s
    rcases h : s.runs[c]? with _ | a
    · exact Stays.of_runs (List.modify_eq_self (List.getElem?_eq_none_iff.1 h)) (fun _ m => m) rfl
    · refine stays_set (b := a.ready b) h ?_ rfl (fun _ _ => rfl) rfl rfl List.suffix_rfl (.ready a b)
      show s.runs.modify c _ = _
      rw [List.modify_eq_set_getElem?, h]; rfl
  | fail => exact fun s => Stays.refl
  | send m f _ =>
    intro s
    rcases h : s.runs[c]? with _ | a <;> simp only [State.settle, h, Option.elim, pure_bind, Option.getD_some]
    exacts [Stays.refl, stays_set h rfl rfl (fun _ _ => rfl) rfl rfl List.suffix_rfl (.refl _)]
  | ask x k ih =>
    intro s
    rcases h : s.runs[c]? with _ | a <;> simp only [State.settle, h, Option.elim]
    exacts [Stays.refl, leaves_bind (p := s.serve a x) (serve_stays s a x) fun r u => leaves_mono (ih r.1 r.2) fun _ v => u.trans v]

theorem enter_stays (wide : Bool → X Vals) (e : Entry G) (s : State G) : Leaves (fun r => Stays hit s r.2) (State.enter (hooks wide) e s) := by
  have go (b p) : Leaves (fun r => Stays hit s r.2) (State.settle (hooks wide) s.runs.length p { s with runs := s.runs ++ [b] }) :=
    leaves_mono (settle_stays wide _ p _) fun _ v => stays_past v rfl rfl rfl rfl
  unfold State.enter
  cases e.transcript.task
  exacts [leaves_bind (leaves_true _) fun _ _ => go .., go .., go ..]
structure Spares (hit : ℕ ⊕ ℕ → Prop) (z z' : GameState G) : Prop where
  late : Stays (fun e => hit (.inr e)) z.2 z'.2
  early : ∀ (e : ℕ) a, z.1.runs[e]? = some a → ¬ hit (.inl e) → z'.1.runs[e]? = some a
theorem Spares.refl {hit} : Spares hit z z := ⟨.refl, fun _ _ m _ => m⟩
theorem Spares.trans {hit} (h : Spares hit z z') (h' : Spares hit z' z'') : Spares hit z z'' :=
  ⟨h.1.trans h'.1, fun e a m n => h'.2 e a (h.2 e a m n) n⟩
theorem Spares.mono {hit hit'} (h : Spares hit z z') (u : ∀ p, hit p → hit' p) : Spares hit' z z' :=
  ⟨h.1.mono fun _ _ => u _, fun e a m n => h.2 e a m fun c => n (u _ c)⟩
theorem spares_set {c b} (e : z'.1.runs = z.1.runs.set c b) (h : Stays (fun _ => False) z.2 z'.2) : Spares (· = .inl c) z z' :=
  ⟨h.mono fun _ _ => False.elim, fun n a m u => e ▸ (List.getElem?_set_ne fun v => u (by rw [v])).trans m⟩
theorem world_settle (wide : Bool → X Vals) (w : World G) (c : ℕ) (a : PrepRun G) (q : PreCommit G (PrepResult G)) (s : State G) :
    Leaves (fun r => (∃ b, r.1.2.runs = w.runs.set c b) ∧ Stays (fun _ => False) s r.2)
      ((w.settle (mode (hooks wide) fun _ _ _ => pure 0) c a q).run s) := by
  cases q with
  | done κ =>
    rcases h : a.transcript.sid with _ | I
    · simp only [World.settle, World.commit, h, Option.elim]; exact ⟨⟨_, rfl⟩, .refl⟩
    · rw [World.settle, pass_run _ _ { a with result := κ } _ (I := I) h]
      exact leaves_bind (enter_stays wide _ s) fun _ u => ⟨⟨_, (passedAt_spec ..).1⟩, u⟩
  | _ => exact ⟨⟨_, rfl⟩, .refl⟩
variable {y : Response G}
theorem reply_spares {e r p d v} (h : Keep.Moves g (.reply e r p d v) z y z') : Spares (· = .inl e) z z' := by
  refine of_leaves _ (P := fun x : Response G × GameState G => Spares (· = .inl e) z x.2) ?_ _ h
  obtain ⟨w, s⟩ := z
  rcases ha : w.runs[e]? with _ | a
  · simp only [StepCall.answer, ha]; exact Spares.refl
  rcases hu : a.heard r p with _ | x | q <;> simp only [StepCall.answer, ha, hu]
  exacts [spares_set rfl .refl, spares_set rfl .refl,
    leaves_map' (world_settle _ w e _ q s) fun _ ⟨⟨_, u⟩, v⟩ => spares_set u v]
theorem next_spares {e r p} (h : Keep.Moves g (.next e r p) z y z') : Spares (· = .inr e) z z' := by
  refine of_leaves _ (P := fun x : Response G × GameState G => Spares (· = .inr e) z x.2) ?_ _ h
  obtain ⟨w, s⟩ := z
  rcases ha : s.runs[e]? with _ | a
  · simp only [StepCall.answer, ha]; exact Spares.refl
  have one := stays_set (s' := { s with runs := s.runs.set e { a with wait := none, transcript := ⟨a.transcript.task, r :: a.transcript.past⟩ } }) ha rfl rfl
    (fun _ _ => rfl) rfl rfl (List.suffix_cons ..) (.refl a)
  rcases hu : a.heard r p with _ | x | q <;> simp only [StepCall.answer, ha, hu]
  exacts [Spares.refl, ⟨one.mono fun _ _ => congrArg _, fun _ _ m _ => m⟩,
    leaves_map' (settle_stays _ e q _) fun _ v => ⟨(one.trans v).mono fun _ _ => congrArg _, fun _ _ m _ => m⟩]
theorem wave_spares {e ts msg} (h : Keep.Moves g (.move (.online (.sign e ts msg))) z y z') : Spares (· = .inr e) z z' := by
  refine of_leaves _ (P := fun x : Response G × GameState G => Spares (· = .inr e) z x.2) ?_ _ h
  obtain ⟨w, s⟩ := z
  show Leaves _ (_ <$> ((State.answer realHooks (.sign e ts msg) s) >>= fun x => pure ((x.1, w), x.2)))
  refine leaves_map' (P := fun x : (Response G × World G) × State G => x.1.2 = w ∧ Stays (· = e) s x.2)
    (leaves_bind (P := fun x : Response G × State G => Stays (· = e) s x.2) ?_ fun x u => And.intro rfl u)
    fun _ u => ⟨u.2.mono fun _ _ => congrArg _, fun _ _ m _ => u.1 ▸ m⟩
  rcases ha : s.runs[e]? with _ | a
  · simp only [State.answer, ha]; exact Stays.refl
  simp only [State.answer, ha]
  rcases hp : a.result with _ | _ | pool
  · exact Stays.refl
  · exact Stays.refl
  dsimp only
  split_ifs <;> try exact Stays.refl
  all_goals
    refine leaves_mono (settle_stays _ _ _ _) fun _ v => ?_
    exact Stays.trans (s' := { s with runs := s.runs.set e { a with result := some (some _) } })
      (stays_set ha rfl rfl (fun _ _ => rfl) rfl rfl List.suffix_rfl (.refl a)) (stays_past v rfl rfl rfl (List.length_set ..))
theorem brief_stays (c : ℕ) (x : Vals) (p : PostCommit G Unit) : ∀ s : State G,
    Leaves (fun r => Stays (· = c) s r.2) (State.fastSettle bared c x p s) := by
  induction p with
  | ask z k ih =>
    intro s
    rcases h : s.runs[c]? with _ | a <;> simp only [State.fastSettle, h, Option.elim]
    exacts [Stays.refl, leaves_bind (p := s.serve a z) (serve_stays s a z) fun r u => leaves_mono (ih r.1 r.2) fun _ v => u.trans v]
  | send f k _ =>
    intro s
    rcases h : s.runs[c]? with _ | a <;> simp only [State.fastSettle, h, Option.elim]
    · exact Stays.refl
    refine leaves_map' (P := fun r : Vals × State G => r.2.runs = s.runs ∧ r.2.stored = s.stored ∧ r.2.fast.waits = s.fast.waits) ?_
      fun ⟨v, s'⟩ u => ?_
    · simp only [bared, State.bare]; split_ifs <;> exact ⟨rfl, rfl, rfl⟩
    · exact stays_set (b := { a with log := (f, { sum := v }) :: a.log }) h (by dsimp only at u ⊢; rw [u.1]) u.2.1
        (fun e n => by dsimp only at u ⊢; rw [lookup_cons_ne n, u.2.2]) rfl rfl List.suffix_rfl ⟨rfl, fun _ _ => rfl⟩
  | done _ => exact fun s => Stays.refl
  | fail => exact fun s => Stays.refl
theorem brief_spares {e ts msg x} (h : Keep.Moves g (.fastSign e ts msg x) z y z') : Spares (· = .inr e) z z' := by
  refine of_leaves _ (P := fun x : Response G × GameState G => Spares (· = .inr e) z x.2) ?_ _ h
  obtain ⟨w, s⟩ := z
  show Leaves _ ((fun r => (r.1, w, r.2)) <$> State.answer bared (.fastSign e ts msg x) s)
  refine leaves_map' (P := fun x : Response G × State G => Stays (· = e) s x.2) ?_
    fun _ u => ⟨u.mono fun _ _ => congrArg _, fun _ _ m _ => m⟩
  rcases ha : s.runs[e]? with _ | a
  · simp only [State.answer, ha]; exact Stays.refl
  simp only [State.answer, ha]
  rcases hp : a.result with _ | _ | pool
  · exact Stays.refl
  · exact Stays.refl
  dsimp only
  split_ifs <;> first
    | exact Stays.refl
    | exact leaves_mono (brief_stays _ _ _ _) fun _ v => Stays.trans (s' := { s with runs := s.runs.set e { a with result := some (some _) } })
        (stays_set ha rfl rfl (fun _ _ => rfl) rfl rfl List.suffix_rfl ⟨rfl, fun _ _ => rfl⟩) (stays_past v rfl rfl rfl (List.length_set ..))
theorem onward_spares {e r x} (h : Keep.Moves g (.fastNext e r x) z y z') : Spares (· = .inr e) z z' := by
  refine of_leaves _ (P := fun x : Response G × GameState G => Spares (· = .inr e) z x.2) ?_ _ h
  obtain ⟨w, s⟩ := z
  show Leaves _ ((fun r => (r.1, w, r.2)) <$> State.answer bared (.fastNext e r x) s)
  refine leaves_map' (P := fun x : Response G × State G => Stays (· = e) s x.2) ?_
    fun _ u => ⟨u.mono fun _ _ => congrArg _, fun _ _ m _ => m⟩
  simp only [State.answer]
  rcases ha : s.runs[e]? with _ | a <;> rcases hk : s.fast.waits.lookup e with _ | k
  iterate 3 exact Stays.refl
  exact leaves_mono (brief_stays _ _ _ _) fun _ v =>
    (stays_set (s' := { s with runs := s.runs.set e { a with transcript := ⟨a.transcript.task, r :: a.transcript.past⟩ }, fast.waits := s.fast.waits.filter (·.1 ≠ e) })
      ha rfl rfl (fun e' n => lookup_filter_ne n _) rfl rfl (List.suffix_cons ..) (.refl a)).trans v
theorem stop_eq (e : ℕ) (z : GameState G) : (StepCall.move (.abort e)).answer z = pure (z.1.runs[e]?.elim (.quiet, z) fun a =>
    (if a.wait.isSome ∧ a.transcript.task.attempts ≠ 0 ∧ a.transcript.past ≠ [] ∧ ∀ y ∈ a.log.head?, ¬ y.1.step matches .commit then
      .disclosed (z.1.own a).streams a.own.2 else .quiet, { z.1 with runs := z.1.runs.set e { a with wait := none } }, z.2)) := by
  obtain ⟨w, s⟩ := z
  rcases ha : w.runs[e]? with _ | a <;> simp only [StepCall.answer, host, answer, ha] <;> rfl
theorem stop_spares {e} (h : Keep.Moves g (.move (.abort e)) z y z') : Spares (· = .inl e) z z' := by
  rw [Keep.Moves, stop_eq, Hop.fixed_pure, PMF.mem_support_pure_iff] at h
  rcases ha : z.1.runs[e]? with _ | a <;> rw [ha] at h <;> cases h
  exacts [.refl, spares_set rfl .refl]
theorem start_cases {j t} (h : Keep.Moves g (.move (.start j t)) z y z') : (y = .quiet ∧ z' = z) ∨ y = .sent {} ∧ z'.2 = z.2 ∧
    (z.2.share t j).isSome ∧ ∃ a s f, z'.1.runs = z.1.runs ++ [a] ∧ t.plan.party t j = .send s f ∧ a.party = j ∧ a.transcript = ⟨t, []⟩ ∧
      a.wait = some f ∧ a.log.head? = some (s, ({} : Message G)) ∧ a.own.1.received = 0 := by
  obtain ⟨w, s⟩ := z
  refine of_leaves _ (P := fun x : Response G × GameState G => (x.1 = .quiet ∧ x.2 = (w, s)) ∨ x.1 = .sent {} ∧ x.2.2 = s ∧
    (s.share t j).isSome ∧ ∃ a s f, x.2.1.runs = w.runs ++ [a] ∧ t.plan.party t j = .send s f ∧ a.party = j ∧ a.transcript = ⟨t, []⟩ ∧
      a.wait = some f ∧ a.log.head? = some (s, ({} : Message G)) ∧ a.own.1.received = 0) ?_ _ h
  show Leaves _ (_ <$> StateT.run (if _ then _ else _) s)
  split_ifs with c
  · exact .inr ⟨rfl, rfl, c.2.2.2.1, _, _, _, by simp only [Run.send, List.set_append_right _ _ le_rfl, Nat.sub_self, List.set_cons_zero]; rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact .inl ⟨rfl, rfl⟩
theorem start_spares {j t hit} (h : Keep.Moves g (.move (.start j t)) z y z') : Spares hit z z' := by
  rcases start_cases h with ⟨-, rfl⟩ | ⟨-, e, -, a, -, -, u, -⟩
  exacts [.refl, ⟨e ▸ .refl, fun n x m _ => u ▸ (List.getElem?_append_left (List.getElem?_eq_some_iff.1 m).1).trans m⟩]
end MoulinHelped.ByteBlame.Road
