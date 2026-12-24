import Refine.MoulinHelped.Join.LinkedWire
open MoulinMajority MoulinHelped
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
noncomputable section
namespace Refine.Helped.Cored
open Classical Finset Shared.Games Moulin.Proof Common Refine.Helped.Msg
variable {G : Setup} {α β : Type} {k : Kit G} {X : Tables} {ch : Pick} {t : MoulinHelped.Task G} {P : KeyInfo → Prop}
  {ps : List (SessionId G × (Party G → OutputShares))}

theorem t_bind {F : PostCommit G α} {g : α → PostCommit G β} (hF : Tidy t P ⊤ F) {E : β → Prop} (hg : ∀ a, Tidy t P E (g a)) : Tidy t P E (F >>= g) := by
  induction F with
  | done b => exact hg b
  | fail => trivial
  | send m k ih => exact fun r l => ih r l (hF r l)
  | ask x k ih =>
    refine ⟨fun key sh e => ⟨(hF.1 key sh e).1, fun y => ?_⟩, fun y => ih y (hF.2.1 y), hF.2.2⟩
    obtain ⟨m, k', u, v, w⟩ := (hF.1 key sh e).2 y
    exact ⟨m, _, congrArg (PartySteps.bind · g) u, fun r l => let ⟨_, z⟩ := v r l; ⟨_, congrArg (PartySteps.bind · g) z⟩, w⟩
theorem t_pure (a : α) : Tidy t P ⊤ (pure a : PostCommit G α) := trivial
theorem t_map {F : PostCommit G α} (g : α → β) (hF : Tidy t P ⊤ F) {E : β → Prop} (hE : ∀ a, E (g a) := by intro _; first | trivial | exact fun _ => rfl | nofun) :
    Tidy t P E (g <$> F) := t_bind (g := fun a => pure (g a)) hF hE
theorem t_round (m : Outgoing G OutputShares) : Tidy t P ⊤ (exchange m : PostCommit G _) := fun _ _ => trivial
theorem t_require (p : Prop) : Tidy t P ⊤ (require p : PostCommit G _) := by unfold require; split <;> trivial
theorem t_require_bind {p : Prop} {g : Unit → PostCommit G β} (h : p → Tidy t P ⊤ (g ())) : Tidy t P ⊤ (require p >>= g) := by
  unfold require; split
  exacts [h ‹_›, trivial]
theorem t_fitted (s f l) : Tidy t P ⊤ (fitted s f l : PostCommit G _) := by unfold fitted; cases fit G.point s f l <;> trivial
theorem t_listing (i s e x st) : Tidy t P ⊤ (listing i s e x st : PostCommit G _) := fun _ _ => trivial
theorem t_ask (x : Ask) (h : ∀ key sh, x ≠ .store key sh) (h' : ∀ key A m, x ≠ .spend key A m) :
    Tidy t P ⊤ (ask x : PostCommit G _) := ⟨fun key sh e => absurd e (h key sh), fun _ => trivial, h'⟩
theorem t_opened (u : MoulinHelped.Task G) (i x st) : Tidy t P ⊤ (openChecked u i x st) :=
  t_bind (t_listing _ _ _ _ _) fun _ => t_bind (t_fitted _ _ _) fun _ => trivial
theorem t_spread (u : MoulinHelped.Task G) (i n x more st) : Tidy t P ⊤ (openBatched u i n x more st) :=
  t_bind (t_round _) fun _ => t_bind (t_fitted _ _ _) fun _ => t_bind (t_listing _ _ _ _ _) fun _ => t_bind (t_fitted _ _ _) fun _ => trivial
theorem cut_cut (n : ℕ × ℕ) (v : Vals) : cut n (cut n v) = cut n v := by
  funext c; simp only [cut]; ext <;> dsimp only <;> split_ifs <;> rfl
theorem t_storing (s : Finset (Party G)) (key share) (h : newHome t = some key.committee)
    (o : KeepsOf t key ∧ P key) (c : ∀ o, cut (5912, 2608) (share o) = share o) : Tidy t P ⊤ (storing s key share) :=
  ⟨fun _ _ e => by cases e; exact ⟨h, fun _ => ⟨_, _, rfl, fun _ _ => ⟨_, rfl⟩, o, c⟩⟩, fun _ _ _ => ⟨nofun, fun _ => trivial, nofun⟩, nofun⟩
theorem t_tagTest (u : MoulinHelped.Task G) (i of n x s more) : Tidy t P ⊤ (tagTest u i of n x s more) := by
  have list (y st) : Tidy t P ⊤ (do pure ((← fitted u.testers (u.degree true) (← listing i u.testers u.testers y st)) 0) : PostCommit G Vals) :=
    t_bind (t_listing _ _ _ _ _) fun _ => t_bind (t_fitted _ _ _) fun _ => trivial
  exact t_bind (list _ _) fun _ => t_bind (list _ _) fun _ => t_bind (list _ _) fun _ => t_bind (list _ _) fun _ => t_require _
theorem t_keying (ρ i sid no of) (hP : ∀ rho T, P ⟨no, of, ρ, rho, T⟩) : Tidy (.keygen ρ : MoulinHelped.Task G) P ⊤ (keygenFinish (.keygen ρ) i sid no of) := by
  unfold keygenFinish
  repeat' first
    | with_reducible first
      | exact t_pure _ | exact t_tagTest _ _ _ _ _ _ _ | exact t_round _ | exact t_require _ | exact t_fitted _ _ _ | exact t_listing _ _ _ _ _ | exact t_opened _ _ _ _ | exact t_spread _ _ _ _ _ _
      | refine t_storing _ _ _ rfl ⟨?_, ?_⟩ ?_ | refine t_ask _ ?_ ?_ | refine t_require_bind fun _ => ?_ | refine t_bind ?_ fun _ => ?_
    | (intro _ _ _ e; cases e <;> exact ⟨rfl, rfl, rfl⟩) | exact fun _ => cut_cut _ _ | exact hP _ _ | split | exact fun _ _ => trivial | exact nofun | dsimp only
theorem t_loading (u : MoulinHelped.Task G) (i key word told) : Tidy t P ⊤ (openMaskedKey u i key word told) := by
  unfold openMaskedKey
  repeat' first
    | with_reducible first
      | exact t_pure _ | exact t_tagTest _ _ _ _ _ _ _ | exact t_round _ | exact t_require _ | exact t_fitted _ _ _ | exact t_listing _ _ _ _ _ | exact t_opened _ _ _ _ | exact t_spread _ _ _ _ _ _
      | refine t_storing _ _ _ rfl ⟨?_, ?_⟩ ?_ | refine t_ask _ ?_ ?_ | refine t_require_bind fun _ => ?_ | refine t_bind ?_ fun _ => ?_
    | (intro _ _ _ e; cases e <;> exact ⟨rfl, rfl, rfl⟩) | exact fun _ => cut_cut _ _ | split | exact fun _ _ => trivial | exact nofun | dsimp only
theorem t_resharing (S key ρ i no) (hP : i ∈ G.members ρ → P { key with runNo := no, committee := ρ }) : Tidy (.reshare S key ρ : MoulinHelped.Task G) P ⊤ (resharing (.reshare S key ρ) i key ρ no) := by
  unfold resharing
  repeat' first
    | with_reducible first
      | exact t_pure _ | exact t_tagTest _ _ _ _ _ _ _ | exact t_round _ | exact t_require _ | exact t_fitted _ _ _ | exact t_listing _ _ _ _ _ | exact t_opened _ _ _ _ | exact t_spread _ _ _ _ _ _
      | refine t_storing _ _ _ rfl ⟨?_, ?_⟩ ?_ | refine t_ask _ ?_ ?_ | refine t_require_bind fun _ => ?_ | refine t_bind ?_ fun _ => ?_
    | (intro _ _ _ e; cases e <;> exact ⟨rfl, rfl, rfl⟩) | exact fun _ => cut_cut _ _ | exact hP ‹_› | split | exact fun _ _ => trivial | exact nofun | dsimp only
theorem t_signing (u : MoulinHelped.Task G) (i p ts m) : ∃ k', signing u i p ts m = .ask (.spend p.key p.A m) k' ∧ ∀ y, Tidy t P ⊤ (k' y) := by
  refine ⟨_, rfl, fun y => ?_⟩
  show Tidy t P ⊤ (pure y >>= _)
  repeat' first
    | with_reducible first
      | exact t_pure _ | exact t_tagTest _ _ _ _ _ _ _ | exact t_round _ | exact t_require _ | exact t_fitted _ _ _ | exact t_listing _ _ _ _ _ | exact t_opened _ _ _ _ | exact t_spread _ _ _ _ _ _
      | refine t_storing _ _ _ rfl ⟨?_, ?_⟩ ?_ | refine t_ask _ ?_ ?_ | refine t_require_bind fun _ => ?_ | refine t_bind ?_ fun _ => ?_
    | (intro _ _ _ e; cases e <;> exact ⟨rfl, rfl, rfl⟩) | exact fun _ => cut_cut _ _ | split | exact fun _ _ => trivial | exact nofun | dsimp only

theorem Tidy.mono {P' : KeyInfo → Prop} (e : ∀ key, P key → P' key) : ∀ {E : α → Prop} {F : PostCommit G α}, Tidy t P E F → Tidy t P' E F
  | _, .done _, h => h
  | _, .fail, _ => trivial
  | _, .send _ _, h => fun r l => Tidy.mono e (h r l)
  | _, .ask _ _, h => ⟨fun key sh u => ⟨(h.1 key sh u).1, fun y => let ⟨m, k', a, b, c, d⟩ := (h.1 key sh u).2 y
      ⟨m, k', a, b, ⟨c.1, e _ c.2⟩, d⟩⟩, fun y => Tidy.mono e (h.2.1 y), h.2.2⟩
theorem Tidied.more {s : State G} (h : Tidied ps s) (x) : Tidied (ps ++ [x]) s := fun a ha k hk r l =>
  Tidy.mono (fun _ ⟨u, v, w, z⟩ => ⟨u, by rw [List.length_append]; omega,
    fun ρ e => by rw [List.take_append_of_le_length v.le]; exact w ρ e, z⟩) (h a ha k hk r l)
theorem _root_.Refine.Helped.Tidied.set {s s' : State G} (h : Tidied ps s) {c a} (e : s'.runs = s.runs.set c a)
    (ha : ∀ k ∈ a.wait, ∀ r l, Tidy a.transcript.task (Stamp ps a.transcript.task a.party a.own.1) (Poolless a.transcript.task) (k r l)) : Tidied ps s' := fun b hb =>
  (List.mem_or_eq_of_mem_set (e ▸ hb)).elim (h b) fun u => u ▸ ha
theorem _root_.Refine.Helped.Tidied.add {s s' : State G} (h : Tidied ps s) {a} (e : s'.runs = s.runs ++ [a]) (ha : a.wait = none) : Tidied ps s' :=
  fun b hb => (List.mem_append.1 (e ▸ hb)).elim (h b) fun u => by rw [List.mem_singleton.1 u, ha]; nofun
theorem Briefs.tidy {Q c} {s s' : State G} (g : Briefs Q c s s') (h : Tidied ps s) : Tidied ps s' := by
  rcases g.runs with e | ⟨a, _, ha, e⟩
  exacts [fun b hb => h b (e ▸ hb), h.set e (h a (List.mem_of_getElem? ha))]
theorem settle_tidy (w) (c : ℕ) (F : PostCommit G (Option ReadyBatch)) (s : State G) (h : Tidied ps s)
    (hF : ∀ a, s.runs[c]? = some a → Tidy a.transcript.task (Stamp ps a.transcript.task a.party a.own.1) (Poolless a.transcript.task) F) : All (fun y => Tidied ps y.2) (State.settle (hooks w) c F s) := by
  induction F generalizing s with
  | done b =>
    refine .ret fun a ha => ?_
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 ha
    rw [List.getElem?_modify] at hi
    obtain ⟨a', u, rfl⟩ := Option.map_eq_some_iff.1 hi
    have := h a' (List.mem_of_getElem? u)
    split <;> exact this
  | fail => exact .ret h
  | send m k _ =>
    simp only [State.settle]
    rcases e : s.runs[c]? with _ | a
    · exact .ret h
    · refine .ret (h.set rfl ?_)
      rw [e]
      rintro _ ⟨⟩
      exact hF a e
  | ask x k ih =>
    simp only [State.settle]
    rcases e : s.runs[c]? with _ | a
    · exact .ret h
    refine All.bind (V := fun y => y.2.runs = s.runs) ?_ fun y v =>
      ih y.1 y.2 (fun b hb => h b (v ▸ hb)) fun b hb => (hF b (v ▸ hb)).2.1 _
    cases x
    case store | report => exact .ret rfl
    all_goals exact (all_true _).map fun _ _ => rfl
theorem settle_online_tidy (w) (c : ℕ) (u : MoulinHelped.Task G) (i p ts m) (s : State G) (h : Tidied ps s) :
    All (fun y => Tidied ps y.2) (State.settle (hooks w) c ((fun _ => none) <$> signing u i p ts m) s) := by
  rcases e : s.runs[c]? with _ | a
  · obtain ⟨k', q, -⟩ := t_signing (t := u) (P := fun _ => True) u i p ts m
    rw [q]; show All _ (State.settle _ c (.ask _ _) s)
    simp only [State.settle, e]; exact .ret h
  obtain ⟨k', q, T⟩ := t_signing (t := a.transcript.task) (P := Stamp ps a.transcript.task a.party a.own.1) u i p ts m
  rw [q]; show All _ (State.settle _ c (.ask _ fun y => (fun _ => none) <$> k' y) s)
  simp only [State.settle, e, Option.elim]
  refine All.bind (V := fun y => y.2.runs = s.runs) ((all_true _).map fun _ _ => rfl) fun y v =>
    settle_tidy w c _ y.2 (fun b hb => h b (v ▸ hb)) fun b hb => ?_
  obtain rfl : a = b := Option.some.inj (e.symm.trans (v ▸ hb))
  exact t_map _ (T _)
theorem enter_tidy (w) (e : Entry G) (s : State G) (h : Tidied ps s) (hn : e.runNo < ps.length)
    (ho : e.keyNo = (ps.take e.runNo).countP (·.1.1 matches .keygen _)) : All (fun y => Tidied ps y.2) (State.enter (hooks w) e s) := by
  have fin (p : PostCommit G (Option ReadyBatch)) (hp : Tidy e.transcript.task (Stamp ps e.transcript.task e.party e.runNo) (Poolless e.transcript.task) p) (own) : All (fun y => Tidied ps y.2)
      (State.settle (hooks w) s.runs.length p { s with runs := s.runs ++ [⟨e.party, e.transcript, (e.runNo, own), [], none, none⟩] }) :=
    settle_tidy w _ p _ (h.add rfl rfl) fun a u => by
      rw [List.getElem?_concat_length] at u; cases u; exact hp
  unfold State.enter
  dsimp only
  split <;> rename_i u
  · rw [bind_map_left]
    exact (all_true _).bind fun _ _ => fin _ (t_map _ (by rw [u]; exact t_keying _ _ _ _ _ fun _ _ => ⟨rfl, hn, fun _ _ => ho, nofun⟩)) _
  · exact fin _ (t_map _ (t_loading _ _ _ _ _) fun _ v => absurd (by rw [u]; rfl) v) _
  · exact fin _ (t_map _ (by rw [u]; exact t_resharing _ _ _ _ _ fun hi => ⟨rfl, hn, nofun, fun _ _ _ v => by cases v; exact hi⟩)) _
theorem early_tidy (v) (w : World G) (c : ℕ) (a : PrepRun G) (F : PreCommit G (PrepResult G)) (s : State G) (h : Tidied w.committed s) :
    All (fun y => Tidied y.1.2.committed y.2) ((w.settle (mode (hooks v) fun _ _ _ => pure 0) c a F).run s) := by
  cases F
  case done κ =>
    simp only [World.settle, World.commit]
    rcases Transcript.sid _ with _ | I
    · exact .ret h
    simp only [Option.elim]
    split
    · next u =>
      refine (enter_tidy v _ s h ?_ rfl).map fun _ e => e
      have : I ∈ w.committed.map (·.1) := by
        obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 u
        obtain ⟨l₁, l₂, e, -⟩ := List.lookup_eq_some_iff.1 hy
        rw [e]; simp
      simpa using List.idxOf_lt_length_of_mem this
    · refine (enter_tidy v _ s (Tidied.more h (I, 0)) ?_ rfl).map fun _ e => e
      have : I ∈ (w.committed ++ [(I, (0 : Party G → OutputShares))]).map (·.1) := by simp
      simpa using List.idxOf_lt_length_of_mem this
  all_goals exact .ret h
theorem core_tidy (x : StepCall G) (hx : Made x) (z : GameState G) (h : Tidied z.1.committed z.2) :
    All (fun y => Tidied y.2.1.committed y.2.2) (x.answer z) := by
  obtain ⟨w, s⟩ := z
  rcases x with (⟨j, t⟩ | _ | c | _ | (o | _ | ⟨c, ts, msg⟩ | _ | _ | _ | ⟨c, r⟩)) | ⟨c, r, p, d, v⟩ | ⟨c, r, p⟩ | ⟨c, ts, msg, x⟩ | ⟨c, r, x⟩ <;> try exact hx.elim
  · simp only [StepCall.answer, host, answer]
    refine All.map (V := fun y => Tidied y.1.2.committed y.2) ?_ fun _ h => h
    show All _ ((ite _ _ _ : StateT _ _ _).run s)
    split
    exacts [early_tidy (fun _ => drawWideMask) _ _ _ _ s h, .ret h]
  · simp only [StepCall.answer, host, answer]
    cases w.runs[c]? <;> exact .ret h
  · exact .ret h
  · exact .ask fun _ => .ret h
  · simp only [StepCall.answer, host, answer]
    refine All.map (V := fun y => Tidied y.1.2.committed y.2) ?_ fun _ h => h
    refine All.map (p := State.answer realHooks (.sign c ts msg) s) (V := fun y => Tidied w.committed y.2) ?_ fun _ h => h
    simp only [State.answer]
    repeat' split
    all_goals try exact .ret h
    all_goals
      rename_i a ha _ _ _ _ _
      exact settle_online_tidy (fun _ => drawWideMask) _ _ _ _ _ _ _ (Tidied.add (s := { s with runs := s.runs.set c _ })
        (h.set rfl (by exact h a (List.mem_of_getElem? ha))) rfl (by rfl))
  · exact .ret h
  · exact (core_peek c r _).mono fun _ e => e ▸ h
  · simp only [StepCall.answer]
    repeat' split
    all_goals first | exact .ret h | exact (early_tidy _ _ _ _ _ s h).map fun _ h => h
  · simp only [StepCall.answer]
    repeat' split
    all_goals try exact .ret h
    next a ha _ y hy =>
    have h' : Tidied w.committed { s with runs := s.runs.set c { a with wait := none, transcript := ⟨a.transcript.task, r :: a.transcript.past⟩ } } := h.set rfl nofun
    refine All.map (V := fun y => Tidied w.committed y.2) ?_ fun _ h => h
    rcases y with y | F
    · exact .ret h'
    refine settle_tidy (fun _ => drawWideMask) _ _ _ h' fun b hb => ?_
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha).1] at hb
    cases hb
    simp only [Run.heard, Run.take, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hy
    obtain ⟨kf, hk, ⟨m, b⟩, -, u⟩ := hy
    dsimp only at u
    generalize (if m.spread = true then p.received false else r.list) = lst at u
    split at u
    · cases u
    · generalize Finset.min (α := Party G) _ = o at u
      cases o <;> cases u
      exact h a (List.mem_of_getElem? ha) kf hk _ _
  · refine (brief_core _ _ _ _ w s).mono ?_
    rintro ⟨_, _, _⟩ ⟨rfl, rfl | ⟨a, _, _, ha, g, -⟩⟩
    exacts [h, g.tidy (Tidied.add (s := { s with runs := s.runs.set c _ }) (h.set rfl (by exact h a (List.mem_of_getElem? ha))) rfl (by rfl))]
  · refine (onward_core _ _ _ w s).mono ?_
    rintro ⟨_, _, _⟩ ⟨rfl, rfl | ⟨a, ha, g⟩⟩
    exacts [h, g.tidy (h.set rfl (by exact h a (List.mem_of_getElem? ha)))]

theorem vault_tidy (v : Vault G) (b : Under G) (f : Feed) (h : Tidied b.1.1.committed b.1.2) :
    Tidied (vaultAt k X ch v b f).2.1.1.1.committed (vaultAt k X ch v b f).2.1.1.2 := by
  refine (vault_asks v).keeps (I := fun b' : Under G => Tidied b'.1.1.committed b'.1.2) ?_ b f h
  rintro (x | x) s f a i
  · exact (core_tidy x a.1 s.1 i).run ch (fun (q : Box.Ora) (_ : Unit) (f : Feed) => (X.ora q, (), f)) () f
  · exact i
theorem wire_tidy (x : ByteMove G) (w : Wires G) (b : Under G) (f : Feed) (h : Tidied b.1.1.committed b.1.2) :
    Tidied (wireAt k X ch x w b f).2.1.2.1.1.committed (wireAt k X ch x w b f).2.1.2.1.2 :=
  runC_keeps ch (I := fun b : Under G => Tidied b.1.1.committed b.1.2) (fun v s f => vault_tidy v s f) _ b f h
end Refine.Helped.Cored
