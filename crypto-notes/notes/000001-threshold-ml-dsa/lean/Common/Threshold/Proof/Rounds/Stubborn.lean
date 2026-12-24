import Common.Threshold.Proof.Rounds.ControlTools
/-! # One session beside stubborn cheaters, under any rule -/
noncomputable section
namespace Common.Threshold.Rounds
open Classical Finset Function Common Common.Threshold.Witness
variable {τ : Types} {O α β : Type} {RO : O → Type} {S : Scheme τ O RO}
variable {g : (x : O) → RO x} {K : Coordinator S} {s : ℕ} {M : Model S} {past : List (Frame S)}

/-- What a pass of obedient cheaters over the cards `l` does, where the rule may refuse a step. -/
structure Passed (g : (x : O) → RO x) (M : Model S) (ask : τ.Card → Option (Input S)) (l : List τ.Card) (z z' : Stage S) : Prop where
  pub : z'.game.log.pub = z.game.log.pub
  bad : ∀ i, z'.game.log.Corrupt i ↔ z.game.log.Corrupt i
  held : ∀ i, z'.held i = none ↔ z.held i = none
  events : ∀ e ∈ z'.game.log.events, e ∈ z.game.log.events ∨ ∃ d, ∃ x ∈ ask d, ∃ i o n, e = .step i x.1 x.2 o n
  other : ∀ d, d ∉ l ∨ ask d = none → z'.said d = z.said d ∧ z'.mail d = z.mail d
  asked : ∀ d ∈ l, ∀ x ∈ ask d, ∀ i ∈ machine S z.game.log.pub d,
    (z.held i ≠ none → (z'.said d).isSome ∧ z'.mail d = z.mail d) ∧
    (z.held i = none → ∃ y, z'.mail d = some (x, some y) ∧ z'.said d = y.map (·.1) ∧
      ∀ o ∈ y, ∃ c c', M.allows c.log i x.1 x.2 ∧ Steps g c i x.1 x.2 o c')
theorem passed_at {ask : τ.Card → Option (Input S)} {d} (z : Stage S) (bad : ∀ i, z.held i = none ↔ ¬ z.game.log.Corrupt i)
    (fits : ∀ x ∈ ask d, K.link x.1 = s ∧ z.mail d = some (x, none)) {a}
    (ha : a ∈ (guarded g K s M past (obeyAt z.game.log.pub ask (z.said, z.held) d) z.mail z.game).support) :
    Passed g M ask [d] z ⟨a.1.1.1, a.1.1.2, a.1.2, a.2⟩ := by
  unfold obeyAt at ha
  split_ifs at ha with hc
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hc.1
    have hm : machine S z.game.log.pub d = some hc.2.choose := dif_pos hc.2
    have hd := hc.2.choose_spec
    have ex : (ask d).get hc.1 = x := by simp [hx]
    obtain ⟨f₁, f₂⟩ := fits x hx
    dsimp only at ha
    rw [ex] at ha
    generalize hc.2.choose = i at *
    have oth : ∀ e, e ∉ [d] ∨ ask e = none → e ≠ d := by
      rintro e (h | h) rfl
      exacts [h List.mem_cons_self, by rw [hx] at h; cases h]
    have same : ∀ e ∈ [d], ∀ x' ∈ ask e, ∀ j ∈ machine S z.game.log.pub e, e = d ∧ x' = x ∧ j = i := by
      intro e he x' hx' j hj
      obtain rfl := List.mem_singleton.1 he
      exact ⟨rfl, Option.some.inj (hx'.symm.trans hx), Option.some.inj (hj.symm.trans hm)⟩
    cases hq : z.held i with
    | none =>
      rw [hq, guarded_map] at ha
      obtain ⟨b, hb, rfl⟩ := ha
      unfold guarded at hb
      rw [Pg.serve_call] at hb
      simp only [Coordinator.guard, f₁, hd, f₂, and_self, if_true] at hb
      rw [Pg.serve_map, Pg.serve_call, fixed_map, PMF.mem_support_map_iff] at hb
      obtain ⟨b, hb, rfl⟩ := hb
      rcases answer_step hb with ⟨rfl, -⟩ | ⟨al, o, e, st⟩
      · refine ⟨rfl, fun _ => .rfl, fun _ => .rfl, fun _ h => .inl h, fun e he => by simp [update_of_ne (oth e he)],
          fun e he x' hx' j hj => ?_⟩
        obtain ⟨rfl, rfl, rfl⟩ := same e he x' hx' j hj
        exact ⟨fun n => absurd hq n, fun _ => ⟨none, by simp, by simp, nofun⟩⟩
      · refine ⟨st.pub, fun j => by simp only [Log.Corrupt, st.events, List.mem_cons, reduceCtorEq, false_or], fun _ => .rfl,
          fun e h => ?_, fun e he => by simp [update_of_ne (oth e he)], fun e he x' hx' j hj => ?_⟩
        · rw [show _ = _ from st.events] at h
          exact (List.mem_cons.1 h).elim (fun q => .inr ⟨d, x, hx, _, _, _, q⟩) .inl
        · obtain ⟨rfl, rfl, rfl⟩ := same e he x' hx' j hj
          exact ⟨fun n => absurd hq n, fun _ => ⟨b.1, by simp, by simp, fun o' ho' => ⟨_, _, al, by
            rw [e] at ho'; cases ho'; exact st⟩⟩⟩
    | some q =>
      have hi : z.game.log.Corrupt i := not_not.1 fun n => by rw [(bad i).2 n] at hq; cases hq
      rw [hq] at ha
      dsimp only at ha
      rw [guarded_bind] at ha
      obtain ⟨b, hb, ha⟩ := ha
      obtain ⟨k, hk, rfl⟩ := (guarded_sample _ _ _).1 hb
      rw [guarded_bind] at ha
      obtain ⟨b, hb, ha⟩ := ha
      obtain ⟨⟨⟨o, q'⟩, sh⟩, hr, rfl⟩ := guarded_obey _ _ _ hi hb
      rw [guarded_pure] at ha
      subst ha
      refine ⟨rfl, fun _ => .rfl, fun j => ?_, fun _ h => .inl h, fun e he => by simp [update_of_ne (oth e he)],
        fun e he x' hx' j hj => ?_⟩
      · by_cases e : j = i
        · subst e; simp [hq]
        · simp only [update_of_ne e]
      · obtain ⟨rfl, rfl, rfl⟩ := same e he x' hx' j hj
        exact ⟨fun _ => by simp, fun n => by rw [hq] at n; cases n⟩
  · rw [guarded_pure] at ha
    subst ha
    refine ⟨rfl, fun _ => .rfl, fun _ => .rfl, fun _ h => .inl h, fun _ _ => ⟨rfl, rfl⟩, fun e he x hx i hi => ?_⟩
    obtain rfl := List.mem_singleton.1 he
    exact absurd ⟨by rw [Option.mem_def.1 hx]; rfl, i, machine_card hi⟩ hc
theorem passed_fold {ask : τ.Card → Option (Input S)} (l : List τ.Card) (nd : l.Nodup) (z : Stage S)
    (bad : ∀ i, z.held i = none ↔ ¬ z.game.log.Corrupt i) (fits : ∀ d, ∀ x ∈ ask d, d ∈ l → K.link x.1 = s ∧ z.mail d = some (x, none)) {y}
    (h : y ∈ (guarded g K s M past (l.foldlM (obeyAt z.game.log.pub ask) (z.said, z.held)) z.mail z.game).support) :
    Passed g M ask l z ⟨y.1.1.1, y.1.1.2, y.1.2, y.2⟩ := by
  induction l generalizing z with
  | nil =>
    rw [List.foldlM_nil, guarded_pure] at h; subst h
    exact ⟨rfl, fun _ => .rfl, fun _ => .rfl, fun _ h => .inl h, fun _ _ => ⟨rfl, rfl⟩, nofun⟩
  | cons d l ih =>
    rw [List.foldlM_cons, guarded_bind] at h
    obtain ⟨a, ha, h⟩ := h
    have out := (List.nodup_cons.1 nd).1
    have p := passed_at z bad (fun x hx => fits d x hx List.mem_cons_self) ha
    have ne : ∀ e ∈ l, e ∉ [d] := fun e he q => out (List.mem_singleton.1 q ▸ he)
    have q := ih (List.nodup_cons.1 nd).2 ⟨a.1.1.1, a.1.1.2, a.1.2, a.2⟩ (fun i => by rw [p.held i, bad i, p.bad i])
      (fun e x hx he => by
        have := fits e x hx (List.mem_cons_of_mem _ he)
        exact ⟨this.1, (p.other e (.inl (ne e he))).2.trans this.2⟩) (by rw [show a.2.log.pub = _ from p.pub]; exact h)
    refine ⟨q.pub.trans p.pub, fun i => (q.bad i).trans (p.bad i), fun i => (q.held i).trans (p.held i),
      fun e he => (q.events e he).elim (p.events e) .inr, fun e he => ?_, fun e he x hx i hi => ?_⟩
    · have a₁ := q.other e (he.imp_left fun n m => n (List.mem_cons_of_mem _ m))
      have a₂ := p.other e (he.imp_left fun n m => n (List.mem_singleton.1 m ▸ List.mem_cons_self))
      exact ⟨a₁.1.trans a₂.1, a₁.2.trans a₂.2⟩
    · rcases List.mem_cons.1 he with rfl | he
      · have a₁ := q.other e (.inl out)
        rw [a₁.1, a₁.2]; exact p.asked e List.mem_cons_self x hx i hi
      · have a₁ := q.asked e he x hx i (by rw [show a.2.log.pub = _ from p.pub]; exact hi)
        rw [← (p.other e (.inl (ne e he))).2]
        exact ⟨fun n => a₁.1 fun m => n ((p.held i).1 m), fun n => a₁.2 ((p.held i).2 n)⟩

variable (K M) (C : Finset τ.Id) (t : τ.Pub → Task τ) (name : ℕ) (lie : τ.Card → Option (Option S.Out)) (pub : τ.Pub)
/-- What holds between the rounds of the session. -/
structure Between (b : (stubborn name t lie).σ) (z : Place S) : Prop where
  state : b.1 = pub ∧ b.2.2 = (t pub).parties.toList ∧ ∀ i, b.2.1 i = none ↔ i ∉ C
  pub_eq : z.2.2.log.pub = pub
  bad : ∀ i, z.2.2.log.Corrupt i ↔ i ∈ C
  steps : ∀ i run x o n, .step i run x o n ∈ z.2.2.log.events → i ∉ C ∧ K.link run = name ∧ ∀ y, x = .inl y → (t pub).Covers y
  mail : ∀ c, lie c = none → ∀ x ∈ z.1 c, x.2 = some none ∧ ¬ Bad S C pub c
  within : ∀ f ∈ z.2.1.flatten, f.card ∈ (t pub).parties
  frames : ∀ f ∈ z.2.1.flatten, (∀ v ∈ lie f.card, f.heard = v) ∧
    (lie f.card = none → (Bad S C pub f.card → f.heard ≠ none) ∧ (¬ Bad S C pub f.card → f.Kept))
variable {K M C t name lie pub}
/-- One round keeps this, and says what the coordinator hears. -/
theorem Between.round (inj : Injective (S.card pub)) (car : ∀ c ∈ (t pub).parties, ∃ i, S.card pub i = c) {b z ask}
    (h : Between K C t name lie pub b z) {y} (hy : y ∈ (guarded g K name M past ((stubborn name t lie).answer
      (sent K name (t pub) [] ask z.2.1) b) (opened K name (t pub) [] ask z.2.1 z.1) z.2.2).support) :
    Between K C t name lie pub y.1.1.2 (after K name (t pub) [] ask z.2.1 y.1.2 y.1.1.1 y.2) ∧ ∀ c,
      let o := heard K name (t pub) [] ask z.2.1 y.1.2 y.1.1.1 c
      (∀ v ∈ lie c, (o = v ∨ o = none) ∧ ((sent K name (t pub) [] ask z.2.1 c).isSome → o = v)) ∧
      (lie c = none → ¬ Bad S C pub c → ∀ v ∈ o, ∃ i run x n c c', M.allows c.log i run x ∧ Steps g c i run x (v, n) c') := by
  obtain ⟨p, held, L⟩ := b
  obtain ⟨rfl, rfl, hh⟩ : p = pub ∧ L = (t pub).parties.toList ∧ ∀ i, held i = none ↔ i ∉ C := h.state
  have pl := plays_of_guarded _ _ _ y hy
  set snt := sent K name (t p) [] ask z.2.1 with hs
  let ask' c := if (lie c).isSome then none else snt c
  obtain ⟨a, ha, rfl⟩ := (guarded_map (fun y : (τ.Card → Option S.Out) × (stubborn name t lie).σ => (fun c => (lie c).getD (y.1 c), y.2))
    ((obedient name fun pub _ => t pub).answer ask' (p, held, (t p).parties.toList)) _ _).1 hy
  obtain ⟨a, ha', rfl⟩ := (guarded_map (fun y : (τ.Card → Option S.Out) × (τ.Id → Option S.State) => (y.1, p, y.2, (t p).parties.toList))
    ((t p).parties.toList.foldlM (obeyAt p ask') (fun _ => none, held)) _ _).1 ha
  have sub : ∀ d, ∀ x ∈ ask' d, lie d = none ∧ snt d = some x := fun d x hx => by
    simp only [ask'] at hx; split_ifs at hx with q
    · cases hx
    · exact ⟨by simpa using q, hx⟩
  have P := passed_fold (ask := ask') _ (Finset.nodup_toList _) ⟨fun _ => none, held, opened K name (t p) [] ask z.2.1 z.1, z.2.2⟩
    (fun i => by rw [hh, h.bad]) (fun d x hx _ => ⟨(sent_some.1 (sub d x hx).2).2.2.1, opened_sent (sub d x hx).2⟩)
    (by rw [h.pub_eq]; exact ha')
  dsimp only at P pl ⊢
  have key : ∀ c, lie c = none → (snt c = none ∧ a.1.1.1 c = none ∧ a.1.2 c = z.1 c) ∨ ∃ x, snt c = some x ∧
      ((Bad S C p c ∧ (a.1.1.1 c).isSome ∧ a.1.2 c = some (x, none)) ∨ (¬ Bad S C p c ∧ ∃ y, a.1.2 c = some (x, some y) ∧
        a.1.1.1 c = y.map (·.1) ∧ ∀ o ∈ y, ∃ i c c', M.allows c.log i x.1 x.2 ∧ Steps g c i x.1 x.2 o c')) := by
    intro c hc
    cases q : snt c with
    | none => exact .inl ⟨rfl, (P.other c (.inr (by simp [ask', q]))).1, (P.other c (.inr (by simp [ask', q]))).2.trans (opened_none q)⟩
    | some x =>
      have m := (sent_some.1 q).2.1
      obtain ⟨i, hi⟩ := car c m
      have mi : machine S z.2.2.log.pub c = some i := machine_of_sole fun j => by
        rw [h.pub_eq]; exact ⟨fun e => inj (e.trans hi.symm), fun e => e ▸ hi⟩
      have A := P.asked c (Finset.mem_toList.2 m) x (by simp [ask', hc, q]) i mi
      refine .inr ⟨x, rfl, ?_⟩
      by_cases ic : i ∈ C
      · exact .inl ⟨⟨i, ic, hi⟩, (A.1 fun n => (hh i).1 n ic).1, (A.1 fun n => (hh i).1 n ic).2.trans (opened_sent q)⟩
      · obtain ⟨y, a₁, a₂, a₃⟩ := A.2 ((hh i).2 ic)
        exact .inr ⟨fun ⟨j, hj, e⟩ => ic (inj (e.trans hi.symm) ▸ hj), y, a₁, a₂, fun o ho => ⟨i, a₃ o ho⟩⟩
  have own : ∀ i run x o n, .step i run x o n ∈ a.2.log.events → i ∉ C :=
    (Plays.keeps (I := fun a => (∀ i ∈ C, a.2.log.Corrupt i) ∧ ∀ i run x o n, .step i run x o n ∈ a.2.log.events → i ∉ C)
      (fun u v hu m => ⟨fun i hi => m.suffix.subset (hu.1 i hi), fun i run x o n e => by
        cases m with
        | foreign _ _ st | carry _ _ _ st | replay _ _ _ st =>
          rw [show _ = _ from st.events] at e
          rcases List.mem_cons.1 e with e | e
          · obtain rfl : i = _ := by injection e
            exact fun q => st.1 (hu.1 _ q)
          · exact hu.2 _ _ _ _ _ e
        | corrupt => exact hu.2 _ _ _ _ _ (by simpa [Log.add] using e)
        | ideal | refused => exact hu.2 _ _ _ _ _ e⟩) pl ⟨fun i hi => (h.bad i).2 hi, fun i run x o n e => (h.steps i run x o n e).1⟩).2
  refine ⟨⟨⟨rfl, rfl, fun i => (P.held i).trans (hh i)⟩, P.pub.trans h.pub_eq, fun i => (P.bad i).trans (h.bad i),
    fun i run x o n e => ⟨own _ _ _ _ _ e, ?_⟩, fun c hc x hx => ?_,
    fun f hf => (List.mem_append.1 hf).elim (fun q => (mem_framesOf.1 q).1) (h.within f), fun f hf => ?_⟩, fun c => ⟨fun v hv => ?_, fun hc nb v hv => ?_⟩⟩
  · rcases P.events _ e with e | ⟨d, x', hx', j, o', n', e⟩
    · exact (h.steps _ _ _ _ _ e).2
    · have f := (sent_some.1 (sub d x' hx').2).2
      obtain ⟨-, rfl, rfl, -⟩ : i = j ∧ run = x'.1 ∧ x = x'.2 ∧ o = o' ∧ n = n' := by simpa using e
      exact ⟨f.2.1, fun y e => (f.2.2 y e).1⟩
  · have hx : closed K name (t p) [] ask z.2.1 a.1.2 (fun c => (lie c).getD (a.1.1.1 c)) c = some x := hx
    have hu := closed_sub hx
    unfold closed at hx
    rcases key c hc with ⟨-, -, e⟩ | ⟨x', q, ⟨-, e₁, e₂⟩ | ⟨nb, y, e₁, e₂, -⟩⟩
    · exact h.mail c hc x (e ▸ hu)
    · simp [heard, due_sent q, e₂, hc, e₁] at hx
    · cases y with
      | none => rw [e₁] at hu; cases hu; exact ⟨rfl, nb⟩
      | some y => simp [heard, due_sent q, e₁, hc, e₂] at hx
  · simp only [after, List.flatten_cons] at hf
    rcases List.mem_append.1 hf with hf | hf
    · obtain ⟨-, d, e⟩ := mem_framesOf.1 hf
      have hu := due_sub d
      refine ⟨fun v hv => by rw [e, Option.mem_def.1 hv]; rfl, fun hc => ?_⟩
      rw [hc, Option.getD_none] at e
      rcases key _ hc with ⟨-, e₁, e₂⟩ | ⟨x', q, ⟨bd, e₁, -⟩ | ⟨nb, y, e₁, e₂, -⟩⟩
      · have := h.mail _ hc _ (e₂ ▸ hu)
        exact ⟨fun b => absurd b this.2, fun _ => by rw [Frame.Kept, e, e₁, show f.step = _ from this.1]; rfl⟩
      · exact ⟨fun _ => by rw [e]; exact Option.isSome_iff_ne_none.1 e₁, fun n => absurd bd n⟩
      · rw [e₁] at hu
        exact ⟨fun b => absurd b nb, fun _ => by rw [Frame.Kept, e, e₂, show f.step = _ from (Prod.ext_iff.1 (Option.some.inj hu)).2.symm]; rfl⟩
    · exact h.frames f hf
  · have hv : lie c = some v := hv
    refine ⟨?_, fun q => ?_⟩
    · unfold heard; cases due K name (t p) [] ask z.2.1 a.1.2 c <;> simp [hv]
    · obtain ⟨x, q⟩ := Option.isSome_iff_exists.1 q
      obtain ⟨y, -, e, -⟩ := frame_of_sent (said := fun c => (lie c).getD (a.1.1.1 c)) q pl
      rw [e, hv]; rfl
  · have hv : a.1.1.1 c = some v := by
      unfold heard at hv; cases q : due K name (t p) [] ask z.2.1 a.1.2 c <;> simp [q, hc] at hv; exact hv
    rcases key c hc with ⟨-, e, -⟩ | ⟨x', q, ⟨bd, -⟩ | ⟨-, y, -, e₂, e₃⟩⟩
    · rw [e] at hv; cases hv
    · exact absurd bd nb
    · obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.1 (e₂.symm.trans hv)
      obtain ⟨i, c, c', u⟩ := e₃ o ho
      exact ⟨i, _, _, o.2, c, c', u⟩
theorem Between.net {b z} (h : Between K C t name lie pub b z) (sh : S.Shared) :
    Between K C t name lie pub b (z.1, [] :: z.2.1, { z.2.2 with shared := sh }) :=
  ⟨h.state, h.pub_eq, h.bad, h.steps, h.mail, h.within, h.frames⟩
/-- A program whose results meet `V` beside the replies `lie'` ends so, if each round gives such replies. -/
theorem Between.runs (inj : Injective (S.card pub)) (car : ∀ c ∈ (t pub).parties, ∃ i, S.card pub i = c)
    {lie' : τ.Card → Option (Option S.Out)} (hl : ∀ c, ∀ v ∈ lie' c, lie c = some v ∨ lie c = none ∧ ¬ Bad S C pub c ∧
      ∀ i run x o c c', M.allows c.log i run x → Steps g c i run x o c' → some o.1 = v)
    {V : α → Prop} {p : Prog (Act S) Act.Reply α} (hp : Beside lie' V p) {b z} (h : Between K C t name lie pub b z) :
    Runs g K M (t pub) [] (stubborn name t lie) p b z fun a b z => V a ∧ Between K C t name lie pub b z := by
  induction p generalizing b z with
  | ret a => exact ⟨hp, h⟩
  | draw p k ih => exact fun a _ => ih a (hp a) h
  | ask x k ih =>
    cases x with
    | oracle x => exact ih _ (hp _) h
    | net x =>
      simp only [Runs]; split_ifs
      exacts [fun r _ => ih _ (hp _) (h.net _), ih _ (hp _) h]
    | round ask =>
      intro y hy
      obtain ⟨a₁, a₂⟩ := h.round inj car hy
      refine ih _ (hp _ fun c v hv => ?_) a₁
      rcases hl c v hv with e | ⟨e, nb, q⟩
      · exact ((a₂ c).1 v e).1
      · cases o : heard K name (t pub) [] ask z.2.1 y.1.2 y.1.1.1 c with
        | none => exact .inr o
        | some v' =>
          obtain ⟨i, run, x, n, c, c', al, st⟩ := (a₂ c).2 e nb v' o
          exact .inl (o.trans (q _ _ _ _ _ _ al st))
theorem beside_true (p : Prog (Act S) Act.Reply α) : Beside lie (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw p k ih => exact ih
  | ask x k ih => cases x; exacts [ih, fun o _ => ih o, ih]

variable (K M C t name lie)
/-- What the end of the session shows. -/
structure Ending (r : Record S) (w : Log S) : Prop where
  task : r.task = t w.pub
  drives : Drives K M C t lie w.pub
  safe : r.task.Safe M w
  links : Authentic w [r]
  due : K.Due w.pub r.task
  clean : ∀ c ∈ r.task.parties, w.Clean c ↔ ¬ Bad S C w.pub c
  able : ∀ c, w.Clean c → K.Able name w r [] c
  timely : ∀ c, lie c = none → ¬ Bad S C w.pub c → ∀ f ∈ r.frames, f.card = c → f.Kept
  heard : ∀ f ∈ r.frames, (∀ v ∈ lie f.card, f.heard = v) ∧ (lie f.card = none → Bad S C w.pub f.card → f.heard ≠ none)
  alone : ¬ ∃ i run x o n, K.link run ≠ name ∧ .step i run x o n ∈ w.events
  nore : ∀ i run h k a, ¬ w.Started i run (.reshare h k a)
  within : ∀ f ∈ r.frames, f.card ∈ r.task.parties
  kind : ∃ k P, P ⊆ k.parties ∧ (∀ c ∈ k.parties, w.Clean c ↔ ¬ Bad S C w.pub c) ∧
    (r.task = .keygen k P ∨ ∃ x m, r.task = .sign ⟨x, k⟩ P m ∧ S.given w.pub ⟨x, k⟩)
variable {K M C t name lie}
theorem clean_iff {w : Log S} (bad : ∀ i, w.Corrupt i ↔ i ∈ C) {c} (car : ∃ i, S.card w.pub i = c) :
    w.Clean c ↔ ¬ Bad S C w.pub c :=
  ⟨fun h ⟨i, a, b⟩ => h.2 ⟨i, b, (bad i).2 a⟩, fun h => ⟨car.imp fun _ e => ⟨e, trivial⟩, fun ⟨i, a, b⟩ => h ⟨i, (bad i).1 b, a⟩⟩⟩
/-- The task is safe in a log where the machines of `C` are corrupt and take no step, and no resharing began. -/
theorem safe_of {w : Log S} {k P} {u : Task τ} (inj : Injective (S.card w.pub)) (bad : ∀ i, w.Corrupt i ↔ i ∈ C)
    (kind : u = .keygen k P ∨ ∃ x m, u = .sign ⟨x, k⟩ P m ∧ S.given w.pub ⟨x, k⟩) (car : ∀ c ∈ k.parties, ∃ i, S.card w.pub i = c)
    (tol : M.tolerates k {c ∈ k.parties | Bad S C w.pub c}) (own : ∀ i run x o n, .step i run x o n ∈ w.events → i ∉ C)
    (nore : ∀ i run h k a, ¬ w.Started i run (.reshare h k a)) : u.Safe M w := by
  have fit : M.Fitting w k := by
    unfold Model.Fitting
    rw [filter_congr fun d hd => (not_congr (clean_iff bad (car d hd))).trans not_not]; exact tol
  refine ⟨inj, ?_, ?_⟩
  · rcases kind with q | ⟨x, m, q, -⟩ <;> simp only [q, Task.new] <;> intro y hy <;> cases hy; exact fit
  · rcases kind with q | ⟨x, m, q, gv⟩ <;> simp only [q, Task.old] <;> intro y hy <;> cases hy
    refine ⟨fit, ⟨⟨x, k⟩, rfl, protects_of M _ (.inl gv) ?_ fun new ⟨a, d, _, i, _, run, q⟩ => nore _ _ _ _ _ q⟩,
      fun i run h k a q => absurd q (nore _ _ _ _ _)⟩
    have : ∀ d, M.Honest w ⟨x, k⟩ d ↔ w.Clean d := fun d => and_congr_right fun _ => not_congr (exists_congr fun i =>
      and_congr_right fun _ => ⟨fun q => q.1, fun q => ⟨q, fun ⟨_, run, x, o, n, z, _⟩ => own _ _ _ _ _ z ((bad i).1 q)⟩⟩)
    unfold Model.Fit
    rw [filter_congr fun d _ => not_congr (this d)]; exact fit
variable (K M C t lie) in
/-- Each outcome of the set-up gives a task that the cheaters can drive. -/
def Driven : Prop := Leaves (Drives K M C t lie ·.1) S.setup
/-- **What each run beside stubborn cheaters shows.** -/
theorem stubborn_ends (ans) (V : τ.Pub → Verdict τ → Place S → Prop)
    (J : Log S → Prop) (J₀ : ∀ pub, J ⟨pub, C.toList.map .corrupt⟩) (J₁ : ∀ a b, J a.2.log → Moves g K name M a b → J b.2.log)
    (hV : ∀ pub, Injective (S.card pub) → (∀ c ∈ (t pub).parties, ∃ i, S.card pub i = c) → ∀ b u c,
      (∃ r ∈ (fixed g S.setup).support, c = start C r) → u = (fun _ => none) → Between K C t name lie pub b (u, [], c) →
      Runs g K M (t pub) [] { stubborn name t lie with answer := ans } (K.lead pub name (t pub) K.fresh) b
        (u, [], c) fun a b z => V pub a.1 z ∧ Between K C t name lie pub b z) :
    ∀ y ∈ (fixed g (M.play C (K.beside { stubborn name t lie with answer := ans } 1))).support, Drives K M C t lie y.2.log.pub →
      ∃ r u, y.1 = [r] ∧ Ending K M C t name lie r y.2.log ∧ V y.2.log.pub r.verdict (u, r.rounds, y.2) ∧ J y.2.log := by
  let W (l : List (Record S)) (c : Config S) : Prop := Drives K M C t lie c.log.pub →
    ∃ r u, l = [r] ∧ Ending K M C t name lie r c.log ∧ V c.log.pub r.verdict (u, r.rounds, c) ∧ J c.log
  have sure : ∀ {l c}, W l c → Sure g (pure (W l c) : Prog O RO Prop) := fun h b hb => by
    rw [Pg.pure_eq, fixed_ret, PMF.support_pure, Set.mem_singleton_iff] at hb; exact hb ▸ h
  refine sure_of_one (P := W) (adv_eq_one { stubborn name t lie with answer := ans } C 1 (fun _ l c => pure (W l c))
    (fun n m b u l c => match n with
    | 0 => W l c
    | _ + 1 => n = 1 ∧ m = K.fresh ∧ l = [] ∧ u = (fun _ => none) ∧ c.log.events = C.toList.map .corrupt ∧
        b.1 = c.log.pub ∧ (∀ i, b.2.1 i = none ↔ i ∉ C) ∧ ∃ r ∈ (fixed g S.setup).support, c = start C r)
    (fun r hr => ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun i => by simp [stubborn, obedient], r, hr, rfl⟩)
    (fun n m b u l c I y hy => ?_) fun _ _ _ _ _ I => sure I)
  obtain ⟨hn, rfl, rfl, rfl, ev, bp, bh, st⟩ := I
  obtain rfl : n = 0 := by omega
  obtain rfl := (guarded_pure (t b.1, b.1, b.2.1, (t b.1).parties.toList) _ _).1 hy
  by_cases F : Drives K M C t lie c.log.pub
  swap
  · exact (runs_inv (I := fun _ z => z.2.2.log.pub = c.log.pub) (fun _ _ _ e y hy => (plays_of_guarded _ _ _ y hy).pub.trans e)
      (fun _ _ _ e _ _ _ => e) _ _ _ rfl).mono fun _ _ _ e q => absurd (e ▸ q) F
  obtain ⟨inj, lies, k, P, kind, sub, car, tol⟩ := F
  obtain ⟨p, held, L⟩ := b
  obtain rfl : p = c.log.pub := bp
  have par : (t c.log.pub).parties = P := by
    rcases kind with ⟨e, -⟩ | ⟨x, m, e, -⟩ <;> simp [e, Task.parties, Task.old, Task.new]
  have car' : ∀ d ∈ (t c.log.pub).parties, ∃ i, S.card c.log.pub i = d := fun d hd => car d (sub (par ▸ hd))
  have B₀ : Between K C t name lie c.log.pub (c.log.pub, held, (t c.log.pub).parties.toList) (fun _ => none, [], c) :=
    ⟨⟨rfl, rfl, bh⟩, rfl, fun i => by simp [Log.Corrupt, ev], fun i run x o n e => by simp [ev] at e, nofun, nofun, nofun⟩
  have L := leads_inv (g := g) (K := K) (s := name) (M := M) (t := t c.log.pub) (l := []) (I := fun z => J z.2.2.log)
    (fun z _ _ _ _ j p => Plays.keeps (I := fun a => J a.2.log) J₁ p j) (fun _ _ j _ _ _ => j)
    (K.lead c.log.pub name (t c.log.pub) K.fresh) (fun _ => none, [], c) (by
      have := J₀ c.log.pub; rw [← ev] at this; exact this)
  refine ((hV _ inj car' _ _ _ st rfl B₀).and_leads L).mono fun a b z ⟨⟨v, B⟩, j⟩ => ?_
  obtain ⟨u, rs, c'⟩ := z
  have e : c'.log.pub = c.log.pub := B.pub_eq
  have cl : ∀ d ∈ k.parties, c'.log.Clean d ↔ ¬ Bad S C c'.log.pub d := fun d hd => clean_iff B.bad (e ▸ car d hd)
  have nore : ∀ i run h k a, ¬ c'.log.Started i run (.reshare h k a) := fun i run h k a ⟨o, n, q⟩ => by
    have := (B.steps _ _ _ _ _ q).2.2 _ rfl
    rcases kind with ⟨e, -⟩ | ⟨x, m, e, -⟩ <;> rw [e] at this <;> exact this
  have kd : t c.log.pub = .keygen k P ∨ ∃ x m, t c.log.pub = .sign ⟨x, k⟩ P m ∧ S.given c'.log.pub ⟨x, k⟩ :=
    kind.imp (·.1) fun ⟨x, m, a₁, a₂, _⟩ => ⟨x, m, a₁, e ▸ a₂⟩
  refine fun dr => ⟨⟨t c.log.pub, rs, a.1⟩, u, rfl, ⟨by rw [e], dr, safe_of (e ▸ inj) B.bad kd (e ▸ car) (e ▸ tol) (fun _ _ _ _ _ q => (B.steps _ _ _ _ _ q).1) nore,
    fun f hf hc => ?_, ?_, fun d hd => cl d (sub (par ▸ hd)),
    fun d hd => ⟨hd, ?_, fun ⟨⟨i, run, x, o, n, a₁, a₂⟩, _⟩ => a₁ (B.steps _ _ _ _ _ a₂).2.1⟩,
    fun d hd nb f hf q => ((B.frames f hf).2 (q ▸ hd)).2 (by rw [q, ← e]; exact nb),
    fun f hf => ⟨(B.frames f hf).1, fun q bd => ((B.frames f hf).2 q).1 (e ▸ bd)⟩,
    fun ⟨_, run, x, o, n, a₁, a₂⟩ => a₁ (B.steps _ _ _ _ _ a₂).2.1, nore, B.within, k, P, sub, cl, kd⟩, e ▸ v, j⟩
  · have hf : f ∈ rs.flatten := by simpa [Record.frames] using hf
    have nb : ¬ Bad S C c.log.pub f.card := fun ⟨i, a₁, a₂⟩ => hc.2 ⟨i, e ▸ a₂, (B.bad i).2 a₁⟩
    cases q : lie f.card with
    | none => exact .inl (((B.frames f hf).2 q).2 nb)
    | some v =>
      cases v with
      | none => exact .inr ((B.frames f hf).1 _ q)
      | some o => exact absurd (lies _ _ q) nb
  · rcases kind with ⟨q, mk⟩ | ⟨x, m, q, -, sg⟩ <;> simp only [Coordinator.Due, q, Task.old, Task.new, e]
    · exact ⟨nofun, fun y hy => by cases hy; exact sub, mk⟩
    · exact ⟨fun y hy => by cases hy; exact sub, nofun, sg⟩
  · rcases kind with ⟨q, -⟩ | ⟨x, m, q, gv, -⟩ <;> simp only [q, Task.old, Record.Had] <;> intro y hy <;> cases hy
    exact fun _ => show S.given c'.log.pub _ from e ▸ gv
/-- **The rule for wins beside stubborn cheaters.** -/
theorem stubborn_wins' (ans) (D : Driven K M C t lie) (V : τ.Pub → Verdict τ → Place S → Prop)
    (J : Log S → Prop) (J₀ : ∀ pub, J ⟨pub, C.toList.map .corrupt⟩) (J₁ : ∀ a b, J a.2.log → Moves g K name M a b → J b.2.log)
    (hV : ∀ pub, Injective (S.card pub) → (∀ c ∈ (t pub).parties, ∃ i, S.card pub i = c) → ∀ b u c,
      (∃ r ∈ (fixed g S.setup).support, c = start C r) → u = (fun _ => none) → Between K C t name lie pub b (u, [], c) →
      Runs g K M (t pub) [] { stubborn name t lie with answer := ans } (K.lead pub name (t pub) K.fresh) b
        (u, [], c) fun a b z => V pub a.1 z ∧ Between K C t name lie pub b z)
    (win : ℕ → Goal S (List (Record S)))
    (h : ∀ r u c, Ending K M C t name lie r c.log → V c.log.pub r.verdict (u, r.rounds, c) → J c.log → Sure g (win name [r] c)) :
    K.adv { stubborn name t lie with answer := ans } M (.fixed g) C 1 win = 1 := by
  rw [Coordinator.adv, Model.adv, Env.Pr_fixed, fixed_true_of_support g fun b hb => ?_, ENNReal.toReal_one]
  obtain ⟨y, hy, hb⟩ := (mem_support_fixed_bind g).1 hb
  obtain ⟨r₀, hr₀, hy'⟩ := (mem_support_fixed_bind g).1 hy
  have e : y.2.log.pub = r₀.1 := leaves_support g _ (pub_stays M _ _) y hy'
  obtain ⟨r, u, el, a₁, a₂, a₃⟩ := stubborn_ends ans V J J₀ J₁ hV y hy (e ▸ leaves_support g _ D r₀ hr₀)
  exact h r u y.2 a₁ a₂ a₃ b (el ▸ hb)
theorem stubborn_wins (D : Driven K M C t lie) (V : τ.Pub → Verdict τ → Place S → Prop)
    (J : Log S → Prop) (J₀ : ∀ pub, J ⟨pub, C.toList.map .corrupt⟩) (J₁ : ∀ a b, J a.2.log → Moves g K name M a b → J b.2.log)
    (hV : ∀ pub, Injective (S.card pub) → (∀ c ∈ (t pub).parties, ∃ i, S.card pub i = c) → ∀ b u c,
      Between K C t name lie pub b (u, [], c) → Runs g K M (t pub) [] (stubborn name t lie) (K.lead pub name (t pub) K.fresh) b
        (u, [], c) fun a b z => V pub a.1 z ∧ Between K C t name lie pub b z)
    (win : ℕ → Goal S (List (Record S)))
    (h : ∀ r u c, Ending K M C t name lie r c.log → V c.log.pub r.verdict (u, r.rounds, c) → J c.log → Sure g (win name [r] c)) :
    once K M C t name lie (.fixed g) win = 1 :=
  stubborn_wins' (stubborn name t lie).answer D V J J₀ J₁ (fun pub a b c d e _ _ => hV pub a b c d e) win h
end Common.Threshold.Rounds
