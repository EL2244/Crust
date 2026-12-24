import Common.Threshold.Proof.Rounds.Runs
/-! # What holds of mail, frames and the log beside any cheaters, and runs beside given cheaters -/
noncomputable section
namespace Common.Threshold.Rounds
open Classical Finset Function Common Common.Threshold.Witness
open scoped ENNReal
variable {τ : Types} {O α β : Type} {RO : O → Type} {S : Scheme τ O RO}
variable {g : (x : O) → RO x} {K : Coordinator S} {s : ℕ} {M : Model S} {t : Task τ} {l : List (Record S)}

/-! ## One round, unfolded -/
section
variable {ask : τ.Card → Option (Input S)} {rs : List (List (Frame S))} {u : Mail S} {said : τ.Card → Option S.Out} {c : τ.Card}
theorem sent_some {x} : sent K s t l ask rs c = some x ↔ ask c = some x ∧ K.Fits s t (rs.flatten ++ l.flatMap (·.frames)) c x := by
  simp [sent, Option.filter_eq_some_iff]
theorem opened_sent {x} (h : sent K s t l ask rs c = some x) : opened K s t l ask rs u c = some (x, none) := by simp [opened, h]
theorem opened_none (h : sent K s t l ask rs c = none) : opened K s t l ask rs u c = u c := by simp [opened, h]
theorem due_sent {x} (h : sent K s t l ask rs c = some x) : due K s t l ask rs u c = u c := by simp [due, h]
theorem due_sub {x} (h : due K s t l ask rs u c = some x) : u c = some x := by
  unfold due at h; split_ifs at h; exact h
theorem mem_framesOf {f : Frame S} : f ∈ framesOf K s t l ask rs u said ↔
    f.card ∈ t.parties ∧ due K s t l ask rs u f.card = some (f.input, f.step) ∧ f.heard = said f.card := by
  simp only [framesOf, List.mem_filterMap, Finset.mem_toList, Option.map_eq_some_iff]
  constructor
  · rintro ⟨c, hc, x, hx, rfl⟩; exact ⟨hc, hx, rfl⟩
  · rintro ⟨a, b, e⟩; exact ⟨f.card, a, _, b, by rw [← e]⟩
theorem closed_sub {x} (h : closed K s t l ask rs u said c = some x) : u c = some x := by
  unfold closed at h; split_ifs at h; exact h
/-- After a round, a request that went out has a frame with the reply that the coordinator heard, and a step if the
network carried it. -/
theorem frame_of_sent {w : Mail S} {a b : Config S} {x} (h : sent K s t l ask rs c = some x)
    (p : Plays g K s M (opened K s t l ask rs w, a) (u, b)) :
    ∃ y, u c = some (x, y) ∧ heard K s t l ask rs u said c = said c ∧
      (⟨c, x, y, said c⟩ : Frame S) ∈ framesOf K s t l ask rs u said := by
  have : ∃ y, u c = some (x, y) := by
    rcases p.mail c with e | ⟨x', y, e, e'⟩
    · exact ⟨none, e.trans (opened_sent h)⟩
    · rw [show (opened K s t l ask rs w, a).1 c = _ from opened_sent h] at e; cases e; exact ⟨_, e'⟩
  obtain ⟨y, e⟩ := this
  exact ⟨y, e, by simp [heard, due_sent h, e], mem_framesOf.2 ⟨(sent_some.1 h).2.1, (due_sent h).trans e, rfl⟩⟩
end

/-! ## Frames and the log -/
variable (K s) in
/-- Steps in the mail and in frames are in the log, and each command in a run of the coordinator came from a frame of
`past` or from the mail. -/
structure Tidy (past : List (Frame S)) (u : Mail S) (c : Config S) : Prop where
  mail : ∀ d x y, u d = some (x, some (some y)) → c.log.Party d fun i => .step i x.1 x.2 y.1 y.2 ∈ c.log.events
  frames : ∀ f ∈ past, ∀ y, f.step = some (some y) → c.log.Party f.card fun i => .step i f.input.1 f.input.2 y.1 y.2 ∈ c.log.events
  started : ∀ i run y, K.link run = s → c.log.Started i run y →
    (∃ f ∈ past, f.card = S.card c.log.pub i ∧ f.input = (run, .inl y)) ∨ ∃ z, u (S.card c.log.pub i) = some ((run, .inl y), some (some z))
theorem party_suffix {a b : Config S} (e : b.log.pub = a.log.pub) {d : τ.Card} {P P' : τ.Id → Prop} (h : a.log.Party d P)
    (i : ∀ j, P j → P' j) : b.log.Party d P' := by
  obtain ⟨j, x, y⟩ := h; exact ⟨j, e ▸ x, i j y⟩
theorem Tidy.moves {past} {a b : Mail S × Config S} (h : Tidy K s past a.1 a.2) (m : Moves g K s M a b) : Tidy K s past b.1 b.2 := by
  have old : ∀ {d} {P : τ.Id → Event S}, a.2.log.Party d (fun i => P i ∈ a.2.log.events) →
      b.2.log.Party d fun i => P i ∈ b.2.log.events := fun x => party_suffix m.pub x fun _ y => m.suffix.subset y
  refine ⟨?_, fun f hf y hy => old (h.frames f hf y hy), ?_⟩
  · cases m with
    | @refused u e i run x _ hu _ =>
      intro d x' y' hd
      by_cases hc : d = S.card e.log.pub i
      · subst hc; simp at hd
      · exact h.mail d x' y' (by simpa only [update_of_ne hc] using hd)
    | @carry u e i run x y e' _ hu _ st =>
      intro d x' y' hd
      by_cases hc : d = S.card e.log.pub i
      · subst hc
        simp only [update_self, Option.some.injEq, Prod.mk.injEq] at hd
        obtain ⟨rfl, rfl⟩ := hd
        exact ⟨i, by rw [st.pub], by rw [st.events]; exact List.mem_cons_self⟩
      · exact old (h.mail d x' y' (by simpa only [update_of_ne hc] using hd))
    | _ => exact fun d x y hd => old (h.mail d x y hd)
  · intro j run y hl hs
    cases m with
    | @foreign u e i run' x z e' hn _ st =>
      obtain ⟨o, n, hs⟩ := hs
      rw [st.events] at hs; rw [st.pub]
      rcases List.mem_cons.1 hs with hs | hs
      · cases hs; exact absurd hl hn
      · exact h.started j run y hl ⟨o, n, hs⟩
    | @replay u e i run' x z e' _ hx _ st =>
      obtain ⟨o, n, hs⟩ := hs
      rw [st.events] at hs; rw [st.pub]
      rcases List.mem_cons.1 hs with hs | hs
      · cases hs; cases hx
      · exact h.started j run y hl ⟨o, n, hs⟩
    | @refused u e i run' x _ hu _ =>
      refine (h.started j run y hl hs).imp_right fun ⟨z', f⟩ => ⟨z', ?_⟩
      have : S.card e.log.pub j ≠ S.card e.log.pub i := fun q => by
        have := (q ▸ f : u (S.card e.log.pub i) = _).symm.trans hu; simp at this
      simpa only [update_of_ne this] using f
    | @carry u e i run' x z e' _ hu _ st =>
      obtain ⟨o, n, hs⟩ := hs
      rw [st.events] at hs; rw [st.pub]
      rcases List.mem_cons.1 hs with hs | hs
      · cases hs; exact .inr ⟨z, by simp⟩
      · rcases h.started j run y hl ⟨o, n, hs⟩ with f | ⟨z', f⟩
        · exact .inl f
        · refine .inr ⟨z', ?_⟩
          have : S.card e.log.pub j ≠ S.card e.log.pub i := fun q => by
            have := (q ▸ f : u (S.card e.log.pub i) = _).symm.trans hu; simp at this
          simpa only [update_of_ne this] using f
    | corrupt => exact h.started j run y hl ((started_corrupt _ _ _ _ _ _).1 hs)
    | ideal => exact h.started j run y hl hs
theorem Tidy.plays {past} {a b : Mail S × Config S} (h : Tidy K s past a.1 a.2) (p : Plays g K s M a b) : Tidy K s past b.1 b.2 :=
  Plays.keeps (I := fun a => Tidy K s past a.1 a.2) (fun _ _ h m => h.moves m) p h
variable (K s) in
/-- Between rounds, each request in the mail also has a frame. -/
def Settled (past : List (Frame S)) (u : Mail S) (c : Config S) : Prop :=
  Tidy K s past u c ∧ ∀ d x, u d = some x → ∃ f ∈ past, f.card = d ∧ f.input = x.1
theorem Settled.moves {past} {a b : Mail S × Config S} (h : Settled K s past a.1 a.2) (m : Moves g K s M a b) :
    Settled K s past b.1 b.2 := by
  refine ⟨h.1.moves m, fun d x e => ?_⟩
  rcases Plays.mail (.single m) d with q | ⟨x', y, q, q'⟩
  · exact h.2 d x (q ▸ e)
  · rw [e] at q'; cases q'; exact h.2 d (x', none) q
theorem Settled.start (C : Finset τ.Id) (r) : Settled K s [] (fun _ => none) (start (S := S) C r) :=
  ⟨⟨nofun, nofun, fun i run y _ ⟨o, n, h⟩ => by simp at h⟩, nofun⟩
theorem Settled.opened {ask rs u c} (h : Settled K s (rs.flatten ++ l.flatMap (·.frames)) u c) :
    Tidy K s (rs.flatten ++ l.flatMap (·.frames)) (opened K s t l ask rs u) c := by
  refine ⟨fun d x y e => ?_, h.1.frames, fun i run y hl hs => .inl ?_⟩
  · cases q : sent K s t l ask rs d with
    | none => exact h.1.mail d x y ((opened_none q).symm.trans e)
    | some x' => rw [opened_sent q] at e; cases e
  · rcases h.1.started i run y hl hs with f | ⟨z, f⟩
    · exact f
    · exact h.2 _ _ f
theorem Settled.round {ask u' c' said} {z : Place S} (h : Settled K s (z.2.1.flatten ++ l.flatMap (·.frames)) z.1 z.2.2)
    (p : Plays g K s M (Rounds.opened K s t l ask z.2.1 z.1, z.2.2) (u', c')) :
    let z' := after K s t l ask z.2.1 u' said c'; Settled K s (z'.2.1.flatten ++ l.flatMap (·.frames)) z'.1 z'.2.2 := by
  have T : Tidy K s _ u' c' := h.opened.plays p
  have framed : ∀ d x, u' d = some x → ∃ f ∈ (framesOf K s t l ask z.2.1 u' said :: z.2.1).flatten ++ l.flatMap (·.frames),
      f.card = d ∧ f.input = x.1 := by
    intro d x e
    cases q : sent K s t l ask z.2.1 d with
    | some x' =>
      obtain ⟨y, e', -, m⟩ := frame_of_sent (said := said) q p
      rw [e] at e'; cases e'
      exact ⟨_, List.mem_append_left _ (by rw [List.flatten_cons]; exact List.mem_append_left _ m), rfl, rfl⟩
    | none =>
      have : ∃ x', z.1 d = some x' ∧ x'.1 = x.1 := by
        rcases p.mail d with r | ⟨x', y, r, r'⟩
        · exact ⟨x, (opened_none q).symm.trans (r.symm.trans e), rfl⟩
        · exact ⟨_, (opened_none q).symm.trans r, by have := r'.symm.trans e; cases this; rfl⟩
      obtain ⟨x', a, b⟩ := this
      obtain ⟨f, hf, e₁, e₂⟩ := h.2 d x' a
      exact ⟨f, by rw [List.flatten_cons, List.append_assoc]; exact List.mem_append_right _ hf, e₁, e₂.trans b⟩
  refine ⟨⟨fun d x y e => T.mail d x y (closed_sub e), fun f hf y hy => ?_, fun i run y hl hs => .inl ?_⟩,
    fun d x e => framed d x (closed_sub e)⟩
  · simp only [after, List.flatten_cons, List.append_assoc] at hf
    rcases List.mem_append.1 hf with hf | hf
    · exact T.mail _ _ y (by have := due_sub (mem_framesOf.1 hf).2.1; rwa [hy] at this)
    · exact T.frames f hf y hy
  · rcases T.started i run y hl hs with ⟨f, hf, e⟩ | ⟨y', e⟩
    · exact ⟨f, by simp only [after, List.flatten_cons, List.append_assoc]; exact List.mem_append_right _ hf, e⟩
    · exact framed _ _ e
/-- Each program of the coordinator keeps the mail, the frames and the log in step. -/
theorem Settled.leads (p : Prog (Act S) Act.Reply α) {z : Place S} (h : Settled K s (z.2.1.flatten ++ l.flatMap (·.frames)) z.1 z.2.2) :
    Leads g K s M t l p z fun _ z => Settled K s (z.2.1.flatten ++ l.flatMap (·.frames)) z.1 z.2.2 :=
  leads_inv (I := fun z => Settled K s (z.2.1.flatten ++ l.flatMap (·.frames)) z.1 z.2.2) (fun _ _ _ _ _ h p => h.round p)
    (fun _ _ h _ _ _ => ⟨⟨h.1.mail, h.1.frames, h.1.started⟩, h.2⟩) p z h
theorem frames_closing (v : Verdict τ) (z : Place S) :
    (closing t l v z).flatMap (·.frames) = z.2.1.flatten ++ l.flatMap (·.frames) := rfl
/-- A command that fits has not been started. -/
theorem Settled.fresh {past u c} (h : Settled K s past u c) {i run y} (f : K.Fits s t past (S.card c.log.pub i) (run, .inl y)) (y') :
    ¬ c.log.Started i run y' := fun hs => by
  have : ∃ f ∈ past, f.card = S.card c.log.pub i ∧ f.input = (run, .inl y') :=
    (h.1.started i run y' f.2.1 hs).elim id fun ⟨_, e⟩ => h.2 _ _ e
  obtain ⟨f', hf, a, b⟩ := this
  have := (f.2.2 y rfl).2 f' hf a (by rw [b])
  rw [b] at this; cases this

/-! ## Runs beside given cheaters -/
variable (g K M t l) (B : Cheaters S)
/-- `Q` holds at the end of each run beside the cheaters `B`. -/
def Runs : Prog (Act S) Act.Reply α → B.σ → Place S → (α → B.σ → Place S → Prop) → Prop
  | .ret a, b, z, Q => Q a b z
  | .draw p k, b, z, Q => ∀ a ∈ p.support, Runs (k a) b z Q
  | .ask (.oracle x) k, b, z, Q => Runs (k (g x)) b z Q
  | .ask (.net x) k, b, z, Q => if Blind x then ∀ r ∈ (fixed g (S.ideal z.2.2.log.Corrupt none x z.2.2.shared)).support,
      Runs (k (some r.1)) b (z.1, [] :: z.2.1, { z.2.2 with shared := r.2 }) Q else Runs (k none) b z Q
  | .ask (.round ask) k, b, z, Q => ∀ y ∈ (guarded g K B.name M (z.2.1.flatten ++ l.flatMap (·.frames)) (B.answer (sent K B.name t l ask z.2.1) b)
      (opened K B.name t l ask z.2.1 z.1) z.2.2).support,
      Runs (k (heard K B.name t l ask z.2.1 y.1.2 y.1.1.1)) y.1.1.2 (after K B.name t l ask z.2.1 y.1.2 y.1.1.1 y.2) Q
variable {g K M t l B}
theorem runs_bind (p : Prog (Act S) Act.Reply α) (f : α → Prog (Act S) Act.Reply β) (b) (z : Place S) (Q) :
    Runs g K M t l B (p >>= f) b z Q ↔ Runs g K M t l B p b z fun a b z => Runs g K M t l B (f a) b z Q := by
  induction p generalizing z b with
  | ret a => rfl
  | draw p k ih => simp only [Pg.draw_bind, Runs, ih]
  | ask x k ih => cases x <;> simp only [Pg.ask_bind, Runs, ih]
theorem Runs.mono {p : Prog (Act S) Act.Reply α} {b} {z : Place S} {Q Q' : α → B.σ → Place S → Prop} (h : Runs g K M t l B p b z Q)
    (i : ∀ a b z, Q a b z → Q' a b z) : Runs g K M t l B p b z Q' := by
  induction p generalizing z b with
  | ret a => exact i _ _ _ h
  | draw p k ih => exact fun a ha => ih a (h a ha)
  | ask x k ih =>
    cases x with
    | oracle x => exact ih _ h
    | net x =>
      simp only [Runs] at h ⊢
      split_ifs at h ⊢
      exacts [fun r hr => ih _ (h r hr), ih _ h]
    | round ask => exact fun y hy => ih _ (h y hy)
/-- What holds beside all cheaters holds beside `B`. -/
theorem Runs.and_leads {p : Prog (Act S) Act.Reply α} {b} {z : Place S} {Q : α → B.σ → Place S → Prop} {Q' : α → Place S → Prop}
    (h : Runs g K M t l B p b z Q) (h' : Leads g K B.name M t l p z Q') : Runs g K M t l B p b z fun a b z => Q a b z ∧ Q' a z := by
  induction p generalizing z b with
  | ret a => exact ⟨h, h'⟩
  | draw p k ih => exact fun a ha => ih a (h a ha) (h' a ha)
  | ask x k ih =>
    cases x with
    | oracle x => exact ih _ h h'
    | net x =>
      simp only [Runs, Leads] at h h' ⊢
      split_ifs at h h' ⊢
      exacts [fun r hr => ih _ (h r hr) (h' r hr), ih _ h h']
    | round ask => exact fun y hy => ih _ (h y hy) (h' _ _ _ (plays_of_guarded _ _ _ y hy))
/-- A property of the cheaters' state and the place that rounds and calls of resources keep holds at the end. -/
theorem runs_inv {I : B.σ → Place S → Prop}
    (round : ∀ b z ask, I b z → ∀ y ∈ (guarded g K B.name M (z.2.1.flatten ++ l.flatMap (·.frames)) (B.answer (sent K B.name t l ask z.2.1) b)
      (opened K B.name t l ask z.2.1 z.1) z.2.2).support, I y.1.1.2 (after K B.name t l ask z.2.1 y.1.2 y.1.1.1 y.2))
    (net : ∀ b z x, I b z → Blind x → ∀ r ∈ (fixed g (S.ideal z.2.2.log.Corrupt none x z.2.2.shared)).support,
      I b (z.1, [] :: z.2.1, { z.2.2 with shared := r.2 }))
    (p : Prog (Act S) Act.Reply α) (b) (z : Place S) (h : I b z) : Runs g K M t l B p b z fun _ b z => I b z := by
  induction p generalizing z b with
  | ret a => exact h
  | draw p k ih => exact fun a _ => ih a b z h
  | ask x k ih =>
    cases x with
    | oracle x => exact ih _ b z h
    | net x =>
      simp only [Runs]
      split_ifs with hb
      exacts [fun r hr => ih _ _ _ (net b z x h hb r hr), ih _ b z h]
    | round ask => exact fun y hy => ih _ _ _ (round b z ask h y hy)
theorem Runs.support {p : Prog (Act S) Act.Reply α} {b} {z : Place S} {Q : α → B.σ → Place S → Prop} (h : Runs g K M t l B p b z Q) :
    ∀ y ∈ (fixed g ((p.serve (K.host B z.2.2.log.pub t l) (b, z.1, z.2.1)).serve M.answer z.2.2)).support,
      Q y.1.1 y.1.2.1 (y.1.2.2.1, y.1.2.2.2, y.2) ∧ y.2.log.pub = z.2.2.log.pub := by
  induction p generalizing z b with
  | ret a =>
    intro y hy
    have : y = ((a, b, z.1, z.2.1), z.2.2) := by simpa [Prog.serve] using hy
    subst this; exact ⟨h, rfl⟩
  | draw p k ih =>
    intro y hy
    obtain ⟨a, ha, hy⟩ := (PMF.mem_support_bind_iff _ _ _).1 hy
    exact ih a (h a ha) y hy
  | ask x k ih =>
    obtain ⟨u, rs, c⟩ := z
    intro y hy
    change y ∈ (fixed g ((K.host B c.log.pub t l x (b, u, rs) >>= fun r => (k r.1).serve _ r.2).serve _ c)).support at hy
    rw [Pg.serve_bind, mem_support_fixed_bind] at hy
    obtain ⟨a, ha, hy⟩ := hy
    cases x with
    | oracle x =>
      simp only [Coordinator.host] at ha
      rw [Pg.serve_map, Pg.serve_call, fixed_map, PMF.mem_support_map_iff] at ha
      obtain ⟨a', ha', rfl⟩ := ha
      simp only [Model.answer, Pg.map_eq, call_bind, fixed_ask, fixed_ret, PMF.support_pure, Set.mem_singleton_iff] at ha'
      subst ha'
      exact ih _ (z := (u, rs, c)) h y hy
    | net x =>
      simp only [Coordinator.host, Runs] at ha h
      split_ifs at ha h with hb
      · rw [Pg.serve_map, Pg.serve_call, fixed_map, PMF.mem_support_map_iff] at ha
        obtain ⟨a', ha', rfl⟩ := ha
        simp only [Model.answer, Option.mem_def, reduceCtorEq, false_imp_iff, implies_true, if_true, fixed_map,
          PMF.mem_support_map_iff] at ha'
        obtain ⟨r, hr, rfl⟩ := ha'
        exact ih _ (z := (u, [] :: rs, { c with shared := r.2 })) (h r hr) y hy
      · rw [Pg.serve_pure, fixed_ret, PMF.support_pure, Set.mem_singleton_iff] at ha
        subst ha; exact ih _ (z := (u, rs, c)) h y hy
    | round ask =>
      simp only [Coordinator.host] at ha
      rw [Pg.serve_bind, mem_support_fixed_bind] at ha
      obtain ⟨a', ha', ha⟩ := ha
      have e : a'.2.log.pub = c.log.pub := (plays_of_guarded (g := g) (K := K) (s := B.name) (M := M) _ _ c a' ha').pub
      have h' := h a' ha'
      obtain ⟨⟨⟨said, b'⟩, u'⟩, c'⟩ := a'
      simp only [Pg.serve_pure, fixed_ret, PMF.support_pure, Set.mem_singleton_iff] at ha
      subst ha
      have := ih _ h' y (by simp only [after]; rw [show c'.log.pub = c.log.pub from e]; exact hy)
      exact ⟨this.1, this.2.trans e⟩
/-- **The rule for certain wins.** `Inv n` holds when `n` sessions are left, and at the end it makes the goal true. -/
theorem adv_eq_one (B : Cheaters S) (C : Finset τ.Id) (n : ℕ) (win : ℕ → Goal S (List (Record S)))
    (Inv : ℕ → K.Mem → B.σ → Mail S → List (Record S) → Config S → Prop)
    (init : ∀ r ∈ (fixed g S.setup).support, Inv n K.fresh (B.first (r.1, fun i => if i ∈ C then some (r.2.1 i) else none))
      (fun _ => none) [] (start C r))
    (session : ∀ k m b u l c, Inv (k + 1) m b u l c → ∀ y ∈ (guarded g K B.name M (l.flatMap (·.frames)) (B.pick l b) u c).support,
      Runs g K M y.1.1.1 l B (K.lead c.log.pub B.name y.1.1.1 m) y.1.1.2 (y.1.2, [], y.2) fun x b z =>
        Inv k x.2 b z.1 (closing y.1.1.1 l x.1 z) z.2.2)
    (last : ∀ m b u l c, Inv 0 m b u l c → Sure g (win B.name l c)) : K.adv B M (.fixed g) C n win = 1 := by
  have life : ∀ k m b u l (c : Config S), Inv k m b u l c →
      ∀ y ∈ (fixed g ((K.life B c.log.pub k m b u l).serve M.answer c)).support, Sure g (win B.name y.1 y.2) := by
    intro k
    induction k with
    | zero =>
      intro m b u l c h y hy
      have : y = (l, c) := by simpa [Coordinator.life, Prog.serve] using hy
      subst this; exact last _ _ _ _ _ h
    | succ k ih =>
      intro m b u l c h y hy
      simp only [Coordinator.life] at hy
      rw [Pg.serve_bind, mem_support_fixed_bind] at hy
      obtain ⟨a, ha, hy⟩ := hy
      have e : a.2.log.pub = c.log.pub := (plays_of_guarded (g := g) (K := K) (s := B.name) (M := M) _ _ c a ha).pub
      have r := session k m b u l c h a ha
      obtain ⟨⟨⟨t, b'⟩, u'⟩, c'⟩ := a
      dsimp only at e hy r
      rw [Pg.serve_bind, mem_support_fixed_bind] at hy
      obtain ⟨a, ha, hy⟩ := hy
      have := r.support a (by dsimp only; rw [e]; exact ha)
      obtain ⟨⟨⟨v, m'⟩, b'', u'', rs⟩, c''⟩ := a
      exact ih m' b'' u'' _ c'' this.1 y (by rw [show c''.log.pub = c.log.pub from this.2.trans e]; exact hy)
  rw [Coordinator.adv, Model.adv, Env.Pr_fixed, fixed_true_of_support g fun a ha => ?_, ENNReal.toReal_one]
  rw [Model.game, mem_support_fixed_bind] at ha
  obtain ⟨y, hy, ha⟩ := ha
  rw [Model.play, mem_support_fixed_bind] at hy
  obtain ⟨r, hr, hy⟩ := hy
  exact life n _ _ _ _ (start C r) (init r hr) y hy a ha
/-- A goal is surely won if the task is safe, the links were authentic and each answer makes the rest true. -/
theorem goal_sure {P : Log S → Record S → List (Record S) → Prop → Prog O RO Prop} {r : Record S} {l : List (Record S)} {c : Config S}
    (safe : r.task.Safe M c.log) (links : K.authentic → Authentic c.log (r :: l))
    (h : ∀ d ∈ (fixed g (K.done s M c.log r l)).support, Sure g (P c.log r l d)) : Sure g (K.goal s M P (r :: l) c) := by
  intro a ha
  simp only [Coordinator.goal] at ha
  rw [mem_support_fixed_bind] at ha
  obtain ⟨d, hd, ha⟩ := ha
  rw [mem_support_fixed_bind] at ha
  obtain ⟨b, hb, ha⟩ := ha
  simp only [Pg.pure_eq, fixed_ret, PMF.support_pure, Set.mem_singleton_iff] at ha
  subst ha
  exact ⟨safe, links, h d hd b hb⟩
end Common.Threshold.Rounds
