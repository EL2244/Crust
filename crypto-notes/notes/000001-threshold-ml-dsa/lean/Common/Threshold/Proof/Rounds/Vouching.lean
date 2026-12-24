import Common.Threshold.Proof.Rounds.Limits
/-! # A party that has left still vouches -/
noncomputable section
namespace Common.Threshold.Rounds
open Classical Finset Function Common Common.Threshold.Witness
namespace Vouching
open Leaving hiding scheme model
variable {w : Log scheme}
theorem party_iff' {c P} : w.Party c P ↔ P c := ⟨fun ⟨_, a, b⟩ => by cases a; exact b, fun h => ⟨c, rfl, h⟩⟩
/-- The party had the holding. -/
def Had (w : Log scheme) (j : Fin 4) (h : Holding types) : Prop := j = 0 ∧ h = heldBy 0 ∨ Got w h j fun _ _ _ => True
/-- The party is corrupt, or had the holding and was told to move it. -/
def Vouches (w : Log scheme) (j : Fin 4) (h : Holding types) (c : Committee types) : Prop :=
  w.Corrupt j ∨ Had w j h ∧ ∃ run a, w.Started j run (.reshare h c a)
theorem Had.add {j h} (e) (q : Had w j h) : Had (w.add e) j h :=
  q.imp_right fun ⟨i, a, run, y, b, ⟨o, n, u⟩, ⟨x, o', n', v, k⟩, _⟩ =>
    ⟨i, a, run, y, b, ⟨o, n, .tail _ u⟩, ⟨x, o', n', .tail _ v, k⟩, trivial⟩
theorem Vouches.add {j h c} (e) (q : Vouches w j h c) : Vouches (w.add e) j h c :=
  q.imp (.tail _) fun ⟨a, run, x, o, n, u⟩ => ⟨a.add e, run, x, o, n, .tail _ u⟩
abbrev put (f : Fin 4 → List (Holding types)) (i : Fin 4) (v : List (Holding types)) : Fin 4 → List (Holding types) :=
  @update (Fin 4) (fun _ => List (Holding types)) (fun a b => propDecidable (a = b)) f i v
structure Sound (c : Config scheme) : Prop where
  held : ∀ j, ∀ h ∈ c.state j, Had c.log j h
  words : ∀ j h k, (j, h, k) ∈ c.shared → Vouches c.log j h k
  took : ∀ i run h k a o n y, .step i run (.inl (.reshare h k a)) o n ∈ c.log.events → .key y ∈ n →
    ∃ j ∈ h.com.parties, Vouches c.log j h k
theorem Sound.next {c : Config scheme} (q : Sound c) {i run x o n st z}
    (a : ∀ h ∈ st, h ∈ c.state i ∨ Had (c.log.add (.step i run x o n)) i h)
    (b : ∀ j h k, (j, h, k) ∈ z → (j, h, k) ∈ c.shared ∨ Vouches (c.log.add (.step i run x o n)) j h k)
    (d : ∀ h k u y, x = .inl (.reshare h k u) → .key y ∈ n → ∃ j ∈ h.com.parties, (j, h, k) ∈ c.shared) :
    Sound ⟨c.log.add (.step i run x o n), put c.state i st, z⟩ := by
  refine ⟨fun j h m => ?_, fun j h k m => (b j h k m).elim (fun m => (q.words j h k m).add _) id, fun i' run' h k u o' n' y e m => ?_⟩
  · by_cases e : j = i
    · subst e
      exact (a h (by simpa using m)).elim (fun m => (q.held j h m).add _) id
    · exact (q.held j h (by simpa [upd_ne e] using m)).add _
  · rcases List.mem_cons.1 e with e | e
    · cases e
      obtain ⟨j, u', v⟩ := d h k u y rfl m
      exact ⟨j, u', (q.words j h k v).add _⟩
    · obtain ⟨j, u, v⟩ := q.took _ _ _ _ _ _ _ _ e m
      exact ⟨j, u, v.add _⟩
section
variable {bad : Fin 4 → Prop} {i : Fin 4} {run : ℕ} {h : Holding types} {k : Committee types} {held : List (Holding types)}
  {z : List (Fin 4 × Word)}
theorem posts (m : h ∈ held) (a u) : (scheme.step i run (.inl (.reshare h k a)) u held).serve (scheme.link bad i) z =
    .ret ((((), []), held), z ++ [(i, h, k)]) := (congrArg (fun p => Prog.serve _ p _) (if_pos m)).trans rfl
theorem takes (m : h ∉ held) (v : i ∈ k.parties ∧ ∃ j ∈ h.com.parties, (j, h, k) ∈ z) (a u) :
    (scheme.step i run (.inl (.reshare h k a)) u held).serve (scheme.link bad i) z =
      .ret ((((), [.key h.key, .token 5]), ⟨h.key, k⟩ :: held), z) :=
  (congrArg (fun p => Prog.serve _ p _) (if_neg m)).trans (congrArg (fun y => Prog.ret (y, z)) (if_pos v))
theorem declines (m : h ∉ held) (v : ¬ (i ∈ k.parties ∧ ∃ j ∈ h.com.parties, (j, h, k) ∈ z)) (a u) :
    (scheme.step i run (.inl (.reshare h k a)) u held).serve (scheme.link bad i) z = .ret ((((), []), held), z) :=
  (congrArg (fun p => Prog.serve _ p _) (if_neg m)).trans (congrArg (fun y => Prog.ret (y, z)) (if_neg v))
theorem runs {c : Config scheme} {x y st z'} (ok : ¬ c.log.Corrupt i ∧ (x.isLeft → ∀ t, ¬ c.log.Started i run t))
    (e : ∀ u, (scheme.step i run x u (c.state i)).serve (scheme.link c.log.Corrupt i) c.shared = .ret ((y, st), z')) :
    model.answer (.step i run x) c = .draw (.pure ()) fun _ => .ret (some y, ⟨c.log.add (.step i run x y.1 y.2), put c.state i st, z'⟩) := by
  simp only [Model.answer]
  rw [if_pos ⟨ok.1, trivial, ok.2⟩, sample_bind]
  exact congrArg _ (funext fun u => by rw [e u]; rfl)
theorem corrupts {c : Config scheme} (ok : ¬ c.log.Corrupt i) :
    model.answer (.corrupt i) c = .ret (some (c.state i), { c with log := c.log.add (.corrupt i) }) :=
  congrArg Prog.ret (if_pos ⟨trivial, ok⟩)
theorem forges {c : Config scheme} (ok : c.log.Corrupt i) (m) :
    model.answer (.ideal (some i) (.append m)) c = .ret (some (), { c with shared := c.shared ++ [(i, m)] }) :=
  (if_pos fun _ e => Option.some.inj e ▸ ok).trans rfl
end
theorem Sound.answer (x : Move scheme) (c : Config scheme) (q : Sound c) : Leaves (fun r => Sound r.2) (model.answer x c) := by
  cases x with
  | oracle x => exact x.elim
  | corrupt i =>
    simp only [Model.answer]; split_ifs
    · exact ⟨fun j h m => (q.held j h m).add _, fun j h k m => (q.words j h k m).add _,
        fun i' run h k a o n y e m => let ⟨j, u, v⟩ := q.took i' run h k a o n y (by simpa [Log.add] using e) m; ⟨j, u, v.add _⟩⟩
    · exact q
  | ideal who x =>
    simp only [Model.answer]; split_ifs with bad
    swap
    · exact q
    rcases x with m | _ <;> rcases who with _ | i <;> try exact q
    refine ⟨q.held, fun j h k e => (List.mem_append.1 e).elim (q.words j h k) fun e => ?_, q.took⟩
    cases List.mem_singleton.1 e
    exact .inl (bad _ rfl)
  | step i run x =>
    by_cases ok : ¬ c.log.Corrupt i ∧ (x.isLeft → ∀ t, ¬ c.log.Started i run t)
    swap
    · simp only [Model.answer]
      rw [if_neg fun a => ok ⟨a.1, a.2.2⟩]; exact q
    have quiet : (∀ u, (scheme.step i run x u (c.state i)).serve (scheme.link c.log.Corrupt i) c.shared =
        .ret ((((), []), c.state i), c.shared)) → Leaves (fun r => Sound r.2) (model.answer (.step i run x) c) := fun e => by
      rw [runs ok e]; exact fun _ => q.next (fun _ => .inl) (fun _ _ _ => .inl) fun _ _ _ _ _ m => nomatch m
    rcases x with (_ | ⟨h, k, a⟩ | _ | _ | _) | h
    rotate_left
    · by_cases m : h ∈ c.state i
      · rw [runs ok (posts m a)]
        refine fun _ => q.next (fun _ => .inl) (fun j h' k' e => (List.mem_append.1 e).imp_right fun e => ?_) fun _ _ _ _ _ m => nomatch m
        cases List.mem_singleton.1 e
        exact .inr ⟨(q.held _ _ m).add _, run, a, _, _, List.mem_cons_self⟩
      · by_cases v : i ∈ k.parties ∧ ∃ j ∈ h.com.parties, (j, h, k) ∈ c.shared
        · rw [runs ok (takes m v a)]
          refine fun _ => q.next (fun h' e => (List.mem_cons.1 e).symm.imp_right fun e => ?_) (fun _ _ _ => .inl) ?_
          · subst e
            exact .inr ⟨i, rfl, run, _, ⟨a, .inr ⟨h.com, rfl⟩⟩, ⟨_, _, List.mem_cons_self⟩,
              ⟨_, _, _, List.mem_cons_self, List.mem_cons_self⟩, trivial⟩
          · rintro _ _ _ _ ⟨⟩ _
            exact v.2
        · exact quiet (declines m v a)
    rotate_left 3
    · rw [runs (y := ((), [.erased h])) (st := (c.state i).filter (· ≠ h)) (z' := c.shared) ok fun _ => rfl]
      exact fun _ => q.next (fun _ e => .inl (List.mem_filter.1 e).1) (fun _ _ _ => .inl) fun _ _ _ _ e => nomatch e
    all_goals exact quiet fun _ => rfl
/-- The log that the cheaters reach before the session. -/
def reached : List (Event scheme) := [.step 1 6 (.inl (toward 0 1)) () got, .corrupt 0, .step 0 2 (.inr (heldBy 0)) () [.erased (heldBy 0)],
  .step 2 2 (.inl (toward 0 2)) () got, .step 0 2 (.inl (toward 0 2)) () []]
theorem reaches (K : Coordinator scheme) (l₂ : K.link 2 ≠ 0) (l₆ : K.link 6 ≠ 0) (u) :
    Leaves (fun y => y.1.1.1 = task ∧ y.1.2 = u ∧ y.2.log.events = reached) (((leaver.pick [] ()).serve (K.guard 0 () []) u).serve model.answer
      ⟨⟨(), []⟩, fun i => if i = 0 then [heldBy 0] else [], []⟩) := by
  have gd : ∀ i run x, K.link run ≠ 0 → K.guard 0 () [] (.step i run x) u = .ask (.step i run x) fun y => .ret (y, u) :=
    fun i run x h => (guardPasses _ _ _ _ K 0 () [] i run x u).1 h
  have g₁ : K.guard 0 () [] (.corrupt 0) u = .ask (.corrupt 0) fun y => .ret (y, u) := rfl
  have g₂ : ∀ x, K.guard 0 () [] (.ideal (some 0) x) u = .ask (.ideal (some 0) x) fun y => .ret (y, u) := fun _ => rfl
  simp only [Prog.serve, gd _ _ _ l₂, gd _ _ _ l₆, g₁, g₂, Prog.bind, toward]
  rw [runs (by simp [Log.Corrupt, Log.Started]) (posts (by simp) _)]
  intro _
  simp only [Prog.bind]
  rw [runs (by simp [Log.Corrupt, Log.Started, Log.add]) (takes (by simp) (by simp [heldBy]) _)]
  intro _
  simp only [Prog.bind]
  rw [runs (y := ((), [.erased (heldBy 0)])) (by simp [Log.Corrupt, Log.add]) fun _ => rfl]
  intro _
  simp only [Prog.bind]
  rw [corrupts (by simp [Log.Corrupt, Log.add])]
  simp only [Prog.bind]
  rw [forges (by simp [Log.Corrupt, Log.add])]
  simp only [Prog.bind]
  rw [runs (by simp [Log.Corrupt, Log.Started, Log.add]) (takes (by simp) (by simp [heldBy]) _)]
  exact fun _ => ⟨rfl, rfl, rfl⟩
end Vouching
open Leaving Vouching in
theorem longRangeIsDue : LongRangeIsDue := by
  refine ⟨fun α C A => leaves_mono _ (leaves_serve _ Vouching.Sound Vouching.Sound.answer _ _ ⟨fun j h m => ?_, nofun, by simp⟩)
    fun y q => q.took, fun K found m ad l₂ l₆ ex lead => ?_⟩
  · by_cases e : j = 0
    · exact .inl ⟨e, by simpa [e] using m⟩
    · simp [e] at m
  refine pr_one _ _ ?_
  show Leaves id (Prog.serve _ ((leaver.pick [] ()).serve (K.guard 0 () []) _ >>= _) _ >>= _)
  rw [Pg.serve_bind, toList_empty, List.map_nil]
  refine leaves_bind _ _ (leaves_bind _ _ (leaves_mono _ (reaches K l₂ l₆ _) fun ⟨⟨⟨t, b⟩, u⟩, g⟩ ⟨et, _, ev⟩ => ?_))
  obtain rfl : t = task := et
  dsimp only at ev ⊢
  rw [lead]
  show Leaves id (K.failed Vouching.model {} 0 [⟨task, [], { found := found }⟩] g)
  have cor : ∀ x, g.log.Corrupt x ↔ x = 0 := by simp [Log.Corrupt, ev, reached]
  have bears : ∀ (j : Fin 4) {P : Fin 4 → Prop} {i : DecidablePred P}, ¬ P j →
      Vouching.model.tolerates (heldBy j).com (@filter _ P i (heldBy j).com.parties) := fun j _ _ h => Leaving.bears j h
  have ft : ∀ j, Vouching.model.Fit g.log (heldBy j) := fun j => bears j (not_not.2 ⟨⟨j, rfl, trivial⟩, fun ⟨i, e, a, b⟩ => by
    cases e
    obtain rfl := (cor _).1 a
    exact b ⟨trivial, 2, .inr (heldBy 0), (), [.erased (heldBy 0)], by simp [ev, reached], by simp⟩⟩)
  have st : ∀ i run h c a, g.log.Started i run (.reshare h c a) → ∃ j k, h = heldBy j ∧ c = (heldBy k).com := by
    rintro i run h c a ⟨o, n, e⟩
    simp [ev, reached, toward] at e
    rcases e with e | e | e <;> exact ⟨_, _, e.2.2.1.1, e.2.2.1.2⟩
  have e₁ : Event.step 1 6 (.inl (toward 0 1)) () got ∈ g.log.events := by simp [ev, reached]
  have cl : g.log.Clean 1 := by simp [Log.Clean, party_iff', cor]
  refine won (P := fun w r l d => K.Due w.pub r.task ∧ r.task.Has {} ∧ (∀ c ∈ r.task.parties, K.Ready 0 w r l c) ∧ ¬ d)
    (unannounced rfl nofun nofun) ⟨fun _ _ e => e, nofun, by
      rintro _ ⟨⟩
      exact ⟨bears 1 (not_not.2 cl), ⟨heldBy 0, rfl, protects_along (.inl rfl) (ft 0) fun _ _ _ _ _ q =>
        let ⟨_, k, _, e⟩ := st _ _ _ _ _ q; e ▸ ft k⟩, fun _ _ _ _ _ q _ => let ⟨j, _, e, _⟩ := st _ _ _ _ _ q; e ▸ ft j⟩⟩
    nofun ⟨⟨by rintro _ ⟨⟩; exact subset_rfl, nofun, ad⟩, ⟨by rintro _ ⟨⟩; simp [heldBy], nofun⟩, fun c hc => ?_, id⟩
  obtain rfl : c = 1 := by simpa [Task.parties, Task.old, Task.new] using hc
  refine ⟨⟨cl, ?_, fun a => ex _ _ _ _ a.2⟩, on_time (by simp [Record.frames]) 1⟩
  rintro _ ⟨⟩ _
  exact ⟨⟨1, rfl, 6, toward 0 1, ⟨(), .inr ⟨_, rfl⟩⟩, ⟨_, _, e₁⟩, ⟨_, _, _, e₁, by simp [heldBy]⟩, _, _, _, e₁, by simp⟩, nofun, nofun⟩
end Common.Threshold.Rounds
