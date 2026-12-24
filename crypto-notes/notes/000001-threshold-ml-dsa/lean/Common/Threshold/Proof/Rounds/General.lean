import Common.Threshold.Statement.Rounds.General
import Common.Threshold.Proof.Rounds.Tidy
import Common.Threshold.Proof.Tools
/-! # Proofs of the general claims on sessions -/
noncomputable section
namespace Common.Threshold.Rounds
open Classical Finset Function Common Common.Threshold.Witness
open scoped ENNReal
variable {τ : Types} {O α β : Type} {RO : O → Type} {S : Scheme τ O RO} {K : Coordinator S} {B : Cheaters S} {M : Model S}

/-- A goal that implies another at each end is won at most as often. -/
theorem adv_mono {M' : Model S} (E : Env O RO) (C : Finset τ.Id) (A : Adversary S α) (f : α → β) {win : Goal S α} {win' : Goal S β}
    (h : ∀ a g, (win a g).Le (win' (f a) g)) : M'.adv E C win A ≤ M'.adv E C win' fun x => f <$> A x := by
  refine Prog.Le.pr E ?_
  have : M'.game C win' (fun x => f <$> A x) = (M'.play C A).bind fun y => win' (f y.1) y.2 := by
    simp only [Model.game, Model.play, Pg.bind_eq, Pg.bind_assoc, Pg.serve_map, Pg.bind_map]
  rw [this]
  exact Prog.Le.bind fun y => h y.1 y.2
theorem goal_mono {s : ℕ} {P P' : Log S → Record S → List (Record S) → Prop → Prop}
    (h : ∀ w r l d, (K.authentic → Authentic w (r :: l)) → P w r l d → P' w r l d)
    (E : Env O RO) (C : Finset τ.Id) (A : Adversary S (List (Record S))) :
    M.adv E C (K.goal s M fun w r l d => pure (P w r l d)) A ≤ M.adv E C (K.goal s M fun w r l d => pure (P' w r l d)) A := by
  refine Prog.Le.pr E (Prog.Le.bind fun y => ?_)
  obtain ⟨_ | ⟨r, l⟩, g⟩ := y
  · exact .refl _
  · exact Prog.Le.bind fun d => .ret fun ⟨a, b, c⟩ => ⟨a, b, h _ _ _ _ b c⟩
theorem old_sub {t : Task τ} {x} (h : x ∈ t.old) : x.2 ⊆ t.parties := by
  rw [Task.parties, Option.mem_def.1 h]; exact subset_union_left
theorem new_sub {t : Task τ} {x} (h : x ∈ t.new) : x.2 ⊆ t.parties := by
  rw [Task.parties, Option.mem_def.1 h]; exact subset_union_right
theorem Task.Has.mono {t : Task τ} {need need' : Need τ} {P P' : τ.Card → Prop} (h : t.Has need P) (ho : need'.old ≤ need.old)
    (hn : need'.new ≤ need.new) (hP : ∀ c ∈ t.parties, P c → P' c) : t.Has need' P' :=
  ⟨fun x hx => (ho _).trans ((h.1 x hx).trans (card_le_card fun c hc => by
      rw [mem_filter] at hc ⊢; exact ⟨hc.1, hP c (old_sub hx hc.1) hc.2⟩)),
    fun x hx => (hn _).trans ((h.2 x hx).trans (card_le_card fun c hc => by
      rw [mem_filter] at hc ⊢; exact ⟨hc.1, hP c (new_sub hx hc.1) hc.2⟩))⟩
/-- A finding does not stand if the parties of the task are all ready. -/
theorem not_stands {s w r l k} {f : Finding τ} (h : ∀ c ∈ f.who, c ∈ r.task.parties → K.Ready s w r l c) :
    ¬ K.Stands s w r l k f := by
  rintro ⟨a, -, c, hc, x | ⟨-, x⟩⟩
  exacts [x (h c hc (a hc)).1.1, x (h c hc (a hc))]
theorem Coordinator.Stands.mono {s w r l k k'} {f : Finding τ} (h : K.Stands s w r l k f) (hk : k ≤ k') : K.Stands s w r l k' f :=
  ⟨h.1, h.2.1.trans hk, h.2.2⟩
theorem mem_frames {r : Record S} {fs} (h : fs ∈ r.rounds) {f} (hf : f ∈ fs) : f ∈ r.frames := List.mem_flatten.2 ⟨fs, h, hf⟩

theorem order : Order := by
  intro τ O RO S K B M E C n need k
  exact ⟨goal_mono (fun w r l d _ ⟨a, b, c, e⟩ => ⟨a, b, e, fun f _ => not_stands fun x _ hx => c x hx⟩) E C _,
    goal_mono (fun w r l d _ ⟨a, b, c, e⟩ => ⟨a, b.mono le_rfl le_rfl fun x hx _ => c x hx, e⟩) E C _,
    fun k' hk => ⟨goal_mono (fun w r l d _ ⟨f, a, b⟩ => ⟨f, a, fun x => b (x.mono hk)⟩) E C _,
      goal_mono (fun w r l d _ ⟨a, b, c, e⟩ => ⟨a, b, c, fun f hf x => e f hf (x.mono hk)⟩) E C _⟩,
    fun need' ho hn => ⟨goal_mono (fun w r l d _ ⟨a, b, c⟩ => ⟨a, b.mono ho hn fun _ _ h => h, c⟩) E C _,
      goal_mono (fun w r l d _ ⟨a, b, c, e⟩ => ⟨a, b, c, e.mono ho hn fun _ _ h => h⟩) E C _⟩,
    fun au => goal_mono (fun w r l d x ⟨a, b, c⟩ => ⟨x au, a, .inl c, b.mono le_rfl le_rfl fun y _ h =>
      ⟨h.1, fun fs hfs _ f hf e => not_not.1 fun q => h.2 (.inl ⟨f, mem_frames hfs hf, e, q⟩)⟩⟩) E C _⟩

theorem signsOrForges : SignsOrForges := by
  intro τ O RO S K B M E C n level origin f₀
  refine adv_mono E C _ _ fun l g => ?_
  have no : ∀ (P : Prop) (q : Prog O RO Prop), ¬ P → (Prog.ret P : Prog O RO Prop).Le q := fun P q h σ k s => by
    simp [lawWith, PMF.toOuterMeasure_pure_apply, h]
  have never : ∀ (p : Prog O RO Prop) (k : Prop → Prop) (q : Prog O RO Prop), (∀ d, ¬ k d) →
      (p.bind fun d => .ret (k d)).Le q := fun p k q h σ a s => by
    rw [lawWith_bind, PMF.toOuterMeasure_bind_apply]
    simp [lawWith, PMF.toOuterMeasure_pure_apply, h]
  obtain _ | ⟨r, l⟩ := l
  · exact no _ _ id
  · cases e : forgeryOf origin (r :: l) with
    | none => exact never _ _ _ fun d ⟨_, _, _, f, hf, _⟩ => by rw [e] at hf; cases hf
    | some f =>
      have : K.done B.name M g.log r l = S.verify g.log.pub f.origin.key f.msg f.sig := by
        unfold forgeryOf at e; unfold Coordinator.done
        dsimp only at e
        split at e
        · next h P m ht =>
          split_ifs at e with hk
          obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 e
          simp only [ht, hx, hk, Option.elim]
        · cases e
      simp only [unexcused, Coordinator.goal, Option.getD_some, Model.unapproved, Model.forged, Model.valid, this, Pg.bind_assoc]
      refine Prog.Le.bind fun d => .ret fun ⟨_, _, hd, f', hf', a, b⟩ => ?_
      rw [e] at hf'; cases hf'; exact ⟨⟨hd, a⟩, b⟩

theorem Settled.plays {g : (x : O) → RO x} {s past} {a b : Mail S × Config S} (h : Settled K s past a.1 a.2)
    (p : Plays g K s M a b) : Settled K s past b.1 b.2 :=
  Plays.keeps (I := fun a => Settled K s past a.1 a.2) (fun _ _ h m => h.moves m) p h
/-- At the end of each life the mail, the frames and the log are in step. -/
theorem settled_play {g : (x : O) → RO x} {C : Finset τ.Id} {n : ℕ} {y}
    (hy : y ∈ (fixed g (M.play C (K.beside B n))).support) : ∃ u, Settled K B.name (y.1.flatMap (·.frames)) u y.2 := by
  have := adv_eq_one (g := g) (K := K) (M := M) B C n (fun s l c => pure (∃ u, Settled K s (l.flatMap (·.frames)) u c))
    (fun _ _ _ u l c => Settled K B.name (l.flatMap (·.frames)) u c) (fun r _ => Settled.start C r)
    (fun k m b u l c h y hy => ?_) (fun _ _ u _ _ h a ha => by
      rw [Pg.pure_eq, fixed_ret, PMF.support_pure, Set.mem_singleton_iff] at ha; exact ha ▸ ⟨u, h⟩)
  · rw [Coordinator.adv, Model.adv, Env.Pr_fixed, ENNReal.toReal_eq_one_iff, PMF.apply_eq_one_iff] at this
    have m : (∃ u, Settled K B.name (y.1.flatMap (·.frames)) u y.2) ∈ (fixed g (M.game C
        (fun l c => pure (∃ u, Settled K B.name (l.flatMap (·.frames)) u c)) (K.beside B n))).support :=
      (mem_support_fixed_bind g).2 ⟨y, hy, by simp⟩
    rw [this] at m; exact of_eq_true m
  · have h' : Settled K B.name (l.flatMap (·.frames)) y.1.2 y.2 :=
      Settled.plays (a := (u, c)) (b := (y.1.2, y.2)) h (plays_of_guarded _ u c y hy)
    exact ((runs_inv (I := fun _ _ => True) (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ => trivial) _ _ _ trivial).and_leads
      (Settled.leads (z := (y.1.2, [], y.2)) _ h')).mono fun _ _ _ h => h.2

/-- The game with no rule, played under the rule, is the game with the rule. -/
theorem serve_ruled (p : Prog (Move S) Move.Reply α) (c : Config S) :
    (p.serve (ruled M) c.log).serve (Model.answer { M with allows _ _ _ _ := True }) c =
      (fun r => ((r.1, r.2.log), r.2)) <$> p.serve M.answer c := by
  rw [Pg.serve_serve, Pg.serve_simulate _ M.answer (fun c : Config S => (c.log, c)) fun x c => ?_, Pg.map_map]
  · rfl
  cases x with
  | oracle x => rfl
  | ideal who x =>
    simp only [ruled, Pg.serve_map, Pg.serve_call, Model.answer, Pg.map_map]
    split_ifs
    · rw [Pg.map_map, Pg.map_map]; rfl
    · rfl
  | corrupt i =>
    simp only [ruled, Pg.serve_map, Pg.serve_call, Model.answer, Pg.map_map]
    split_ifs <;> rfl
  | step i run x =>
    simp only [ruled]
    by_cases a : M.allows c.log i run x
    · rw [if_pos a]
      simp only [Pg.serve_map, Pg.serve_call, Model.answer, Pg.map_map, a, true_and]
      split_ifs
      · simp only [Pg.map_bind]; rfl
      · rfl
    · simp only [Model.answer, a, false_and, and_false, if_false]; rfl

theorem heardIsShown : HeardIsShown := by
  intro τ O RO S K B M J C n k t₀
  let win : Goal S (Task τ × List (Exhibit S)) := fun (t, es) g => do
    pure ((∃ X ∈ (← J.convicts g.log.pub t es), ¬ t.Names k X (¬ g.log.Clean ·)) ∧ t.Safe M g.log ∧
      ∀ e ∈ es, g.log.Clean e.1 → g.log.Party e.1 fun i => ∃ n, .step i e.2.1.1 e.2.1.2 e.2.2 n ∈ g.log.events)
  have := fixedAndRandom_le_sum ({()} : Finset Unit) (M.game C (misjudged K M k J B.name) (K.beside B n))
    (fun _ => Model.game { M with allows _ _ _ _ := True } C win (accuser K B M C n t₀)) fun g => ?_
  · exact this.imp fun E h => by rw [sum_singleton] at h; exact h
  rw [sum_singleton, Env.Pr_fixed, Env.Pr_fixed]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  have e : Model.game { M with allows _ _ _ _ := True } C win (accuser K B M C n t₀) = M.play C (K.beside B n) >>= fun y =>
      win (y.1.head?.elim t₀ (·.task), exhibits y.1) y.2 := by
    simp only [accuser, Model.game, Model.play, Pg.bind_assoc, Pg.serve_map, Pg.bind_map]
    refine congrArg (S.setup >>= ·) (funext fun r => ?_)
    rw [serve_ruled (M := M) _ (start C r), Pg.bind_map]
  rw [e, Model.game, fixed_bind, fixed_bind, ← mean_ind_true, ← mean_ind_true, mean_bind, mean_bind]
  refine mean_mono _ fun y hy => ?_
  obtain ⟨u, set⟩ := settled_play hy
  obtain ⟨_ | ⟨r, l⟩, c⟩ := y
  · simp [misjudged, Coordinator.goal, ind]
  · simp only [misjudged, Coordinator.goal, win, fixed_bind, mean_bind, fixed_map, mean_map, Pg.pure_eq, fixed_ret, mean_pure]
    refine mean_le _ fun _ _ => mean_mono _ fun v _ => ind_mono fun ⟨a, _, b, x⟩ => ⟨x, a, fun e he cl => ?_⟩
    obtain ⟨f, hf, he⟩ := List.mem_filterMap.1 he
    obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.1 he
    have q := (b f hf cl).resolve_right (by simp [ho])
    rw [Frame.Kept, ho, Option.map_eq_some_iff] at q
    obtain ⟨y, hy, q⟩ := q
    obtain ⟨y, rfl, rfl⟩ := Option.map_eq_some_iff.1 q
    obtain ⟨i, p, p'⟩ := set.1.frames f hf y hy
    exact ⟨i, p, y.2, p'⟩
end Common.Threshold.Rounds
