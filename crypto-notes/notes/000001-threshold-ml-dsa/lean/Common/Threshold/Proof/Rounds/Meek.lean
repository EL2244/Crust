import Common.Threshold.Proof.Rounds.GivingUp
/-! # Sessions to sign beside cheaters that obey in each round -/
noncomputable section
namespace Common.Threshold.Rounds.Sigs
open Classical Finset Function Common Common.Threshold.Witness
variable {τ : Types} {Q α : Type} {R : Q → Type} {S : Scheme τ Q R} {g : (x : Q) → R x} {K : Coordinator S} {M : Model S}
variable {V : τ.Id → S.State → Prop} {W : τ.Id → Input S → S.Out → Prop}

variable (g V W) in
/-- A command to a state that meets `V` keeps it, and its output meets `W`. -/
def Stepwise : Prop := ∀ i run x q bad z, x.isLeft → V i q → ∀ k ∈ S.coins.support,
  ∀ y ∈ (fixed g ((S.step i run x k q).serve (S.link bad i) z)).support, V i y.1.2 ∧ W i (run, x) y.1.1.1
theorem obeys_virtual (sw : Stepwise g V W) {ask l} {z z' : Stage S} (h : Obeys g ask l z z') (nd : l.Nodup)
    (left : ∀ d x, ask d = some x → x.2.isLeft)
    (v : ∀ i, V i ((z.held i).getD (z.game.state i))) : (∀ i, V i ((z'.held i).getD (z'.game.state i))) ∧
      ∀ d ∈ l, ∀ x ∈ ask d, ∀ i ∈ machine S z.game.log.pub d, ∃ o, z'.said d = some o ∧ W i x o := by
  induction h with
  | nil => exact ⟨v, nofun⟩
  | @skip d l z z' hs _ ih =>
    obtain ⟨a, b⟩ := ih (List.nodup_cons.1 nd).2 v
    refine ⟨a, fun e he x hx i hi => (List.mem_cons.1 he).elim (fun q => ?_) fun q => b e q x hx i hi⟩
    subst q; rcases hs with q | q <;> simp_all
  | @honest d l z z' x i y c hx hm hq st o ih =>
    obtain ⟨-, -, k, hk, q', sh, hy, rfl⟩ := st
    have now := sw i x.1 x.2 _ _ _ (left _ _ hx) (by simpa [hq] using v i) k hk _ hy
    obtain ⟨a, b⟩ := ih (List.nodup_cons.1 nd).2 fun j => by
      by_cases e : j = i
      · subst e; simpa [hq] using now.1
      · simpa [update_of_ne e] using v j
    refine ⟨a, fun e he x' hx' j hj => (List.mem_cons.1 he).elim (fun q => ?_) fun q => b e q x' hx' j hj⟩
    subst q
    obtain rfl := Option.some.inj (hx.symm.trans hx'); obtain rfl := Option.some.inj (hm.symm.trans hj)
    exact ⟨y.1, (o.other (List.nodup_cons.1 nd).1).1.trans (by simp), now.2⟩
  | @corrupt d l z z' x i q k y q' sh hx hm hq hk hy o ih =>
    have now := sw i x.1 x.2 _ _ _ (left _ _ hx) (by simpa [hq] using v i) k hk _ hy
    obtain ⟨a, b⟩ := ih (List.nodup_cons.1 nd).2 fun j => by
      by_cases e : j = i
      · subst e; simpa using now.1
      · simpa [update_of_ne e] using v j
    refine ⟨a, fun e he x' hx' j hj => (List.mem_cons.1 he).elim (fun q => ?_) fun q => b e q x' hx' j hj⟩
    subst q
    obtain rfl := Option.some.inj (hx.symm.trans hx'); obtain rfl := Option.some.inj (hm.symm.trans hj)
    exact ⟨y.1, (o.other (List.nodup_cons.1 nd).1).1.trans (by simp), now.2⟩

/-- Marks a round that sends a message. -/
def sends : Act S → Bool | .round ask => decide (∃ c x, ask c = some x ∧ ¬ x.2.isLeft) | _ => false
theorem oracles_sends (p : Prog Q R α) : (p.via fun x => call (R := Act.Reply) (Act.oracle (S := S) x)).Calls sends 0 := by
  induction p with
  | ret a => trivial
  | draw p k ih => exact ih
  | ask x k ih => exact ⟨le_rfl, ih⟩
theorem round_sends {ask : τ.Card → Option (Input S)} (h : ∀ c x, ask c = some x → x.2.isLeft) :
    (call (R := Act.Reply) (Act.round ask)).Calls sends 0 :=
  Prog.Calls.call_zero (by rw [sends]; exact decide_eq_false fun ⟨c, x, e, n⟩ => n (h c x e)) 0
theorem runs_commands {B : Cheaters S} {t l} {I : B.σ → Place S → Prop} (none : IsEmpty S.Ask)
    (round : ∀ b z ask, (∀ d x, ask d = some x → x.2.isLeft) → I b z → ∀ y ∈ (guarded g K B.name M (z.2.1.flatten ++ l.flatMap (·.frames))
      (B.answer (sent K B.name t l ask z.2.1) b) (opened K B.name t l ask z.2.1 z.1) z.2.2).support,
      I y.1.1.2 (after K B.name t l ask z.2.1 y.1.2 y.1.1.1 y.2))
    (p : Prog (Act S) Act.Reply α) (hp : p.Calls sends 0) (b) (z : Place S) (h : I b z) : Runs g K M t l B p b z fun _ b z => I b z := by
  induction p generalizing z b with
  | ret a => exact h
  | draw p k ih => exact fun a _ => ih a (hp a) b z h
  | ask x k ih =>
    cases x with
    | oracle x => exact ih _ (hp.2 _) b z h
    | net x => exact (none.false x).elim
    | round ask =>
      refine fun y hy => ih _ ((hp.2 _).mono (Nat.zero_sub _).le) _ _ (round b z ask (fun d x e => by_contra fun n => ?_) h y hy)
      have := hp.1
      rw [sends, decide_eq_true ⟨d, x, e, n⟩] at this
      cases this
/-- Cheaters that obey in each round, and pick tasks by `pick`. -/
abbrev meek (name : ℕ) (next : τ.Pub → List (Record S) → Task τ) 
    (pick : List (Record S) → (obedient name next).σ → Prog (Move S) Move.Reply (Task τ × (obedient name next).σ)) : Cheaters S := { obedient name next with pick := pick }
variable (K V W) in
/-- What holds between rounds beside such cheaters. -/
structure Meek (s : ℕ) (C : Finset τ.Id) (b : τ.Pub × (τ.Id → Option S.State) × List τ.Card) (past : List (Frame S)) (u : Mail S)
    (c : Config S) : Prop where
  set : Settled K s past u c
  pub : b.1 = c.log.pub
  cards : Bijective (S.card c.log.pub)
  held : ∀ i, b.2.1 i = none ↔ ¬ c.log.Corrupt i
  bad : ∀ i, c.log.Corrupt i ↔ i ∈ C
  empty : ∀ d, u d = none
  states : ∀ i, V i ((b.2.1 i).getD (c.state i))
  frames : ∀ f ∈ past, (∃ o i, f.heard = some o ∧ S.card c.log.pub i = f.card ∧ W i f.input o) ∧ (c.log.Clean f.card → f.Kept)
  still : ∀ i run h c' a, ¬ c.log.Started i run (.reshare h c' a)
theorem Meek.start {s C} {r : τ.Pub × (τ.Id → S.State) × S.Shared} (bij : Bijective (S.card r.1)) (v : ∀ i, V i (r.2.1 i)) (l) :
    Meek K V W s C (r.1, fun i => if i ∈ C then some (r.2.1 i) else none, l) [] (fun _ => none) (start C r) :=
  ⟨.start C r, rfl, bij, fun i => by simp [Log.Corrupt], fun i => by simp [Log.Corrupt], fun _ => rfl,
    fun i => by dsimp only; split_ifs <;> exact v i, fun _ h => by simp at h, fun i run h c a ⟨o, n, q⟩ => by simp at q⟩
theorem Meek.clean {s C b past u} {c : Config S} (h : Meek K V W s C b past u c) (i) : c.log.Clean (S.card c.log.pub i) ↔ i ∉ C :=
  ⟨fun a q => a.2 ⟨i, rfl, (h.bad i).2 q⟩, fun n => ⟨⟨i, rfl, trivial⟩, fun ⟨j, e, q⟩ => n (h.cards.1 e ▸ (h.bad j).1 q)⟩⟩
theorem Meek.runs (sw : Stepwise g V W) {name next pick C l h P m} (free : ∀ w i run x, K.link run = name → M.allows w i run x)
    (p : Prog (Act S) Act.Reply α) (hp : p.Calls sends 0) {b} {z : Place S} (hb : b.2.2 = (Task.sign h P m).parties.toList)
    (I : Meek K V W name C b (z.2.1.flatten ++ l.flatMap (·.frames)) z.1 z.2.2) (none : IsEmpty S.Ask) :
    Runs g K M (.sign h P m) l (meek name next pick) p b z fun _ b z =>
      Meek K V W name C b (z.2.1.flatten ++ l.flatMap (·.frames)) z.1 z.2.2 := by
  refine (runs_commands (B := meek name next pick) (I := fun b z => b.2.2 = (Task.sign h P m).parties.toList ∧
    Meek K V W name C b (z.2.1.flatten ++ l.flatMap (·.frames)) z.1 z.2.2) none (fun b z ask left ⟨hb, I⟩ y hy => ?_)
    p hp b z ⟨hb, I⟩).mono fun _ _ _ h => h.2
  have pl := plays_of_guarded _ _ _ y hy
  obtain ⟨pub, held, lst⟩ := b
  obtain rfl : pub = _ := I.pub
  obtain rfl : lst = _ := hb
  obtain ⟨e₁, e₂, ob⟩ := obeys_round free I.set I.held hy
  have nd := Finset.nodup_toList (Task.sign h P m).parties
  have ep : y.2.log.pub = z.2.2.log.pub := pl.pub
  have mach : ∀ d, ∃ i, S.card z.2.2.log.pub i = d ∧ machine S z.2.2.log.pub d = some i := fun d => by
    obtain ⟨i, rfl⟩ := I.cards.2 d
    exact ⟨i, rfl, machine_of_sole fun j => I.cards.1.eq_iff⟩
  have cl : ∀ d, y.2.log.Clean d ↔ z.2.2.log.Clean d := fun d => by
    have : y.2.log.Corrupt = z.2.2.log.Corrupt := funext fun i => propext (ob.corrupt_iff i)
    simp only [Log.Clean, Log.Party, ep, this]
  have unsent : ∀ d, sent K name (.sign h P m) l ask z.2.1 d = .none → y.1.2 d = .none := fun d q => by
    have : y.1.2 d = opened K name (.sign h P m) l ask z.2.1 z.1 d := by
      by_cases hd : d ∈ (Task.sign h P m).parties.toList
      exacts [((ob.kept nd hd).1 q).2, (ob.other hd).2]
    rw [this, opened_none q, I.empty]
  obtain ⟨v, w⟩ := obeys_virtual sw ob nd (fun d x e => left d x (sent_some.1 e).1) I.states
  refine ⟨e₂, I.set.round pl, e₁.trans ep.symm, ep ▸ I.cards, fun i => (ob.held_iff i).trans ((I.held i).trans (not_congr (ob.corrupt_iff i).symm)),
    fun i => (ob.corrupt_iff i).trans (I.bad i), fun d => ?_, v, fun f hf => ?_, fun i run h' c' a ⟨o, n, q⟩ => ?_⟩
  · cases q : sent K name (.sign h P m) l ask z.2.1 d with
    | none => simp [after, closed, unsent d q]
    | some x =>
      obtain ⟨i, -, hi⟩ := mach d
      obtain ⟨o, e, -⟩ := w d (mem_toList.2 (sent_some.1 q).2.1) x q i hi
      obtain ⟨_, -, hd, -⟩ := frame_of_sent (said := y.1.1.1) q pl
      exact if_pos (Option.isSome_iff_exists.2 ⟨o, hd.trans e⟩)
  · simp only [after, List.flatten_cons, List.append_assoc] at hf
    rcases List.mem_append.1 hf with hf | hf
    · obtain ⟨a, b, c⟩ := mem_framesOf.1 hf
      cases q : sent K name (.sign h P m) l ask z.2.1 f.card with
      | none => exact absurd ((due_sub b).symm.trans (unsent _ q)) nofun
      | some x =>
        obtain ⟨i, hc, hi⟩ := mach f.card
        obtain ⟨y', e', -⟩ := frame_of_sent (said := y.1.1.1) q pl
        obtain rfl : f.input = x := congrArg Prod.fst (Option.some.inj ((due_sub b).symm.trans e'))
        obtain ⟨o, e, ho⟩ := w _ (mem_toList.2 a) _ q i hi
        refine ⟨⟨o, i, c.trans e, ep ▸ hc, ho⟩, fun k => ?_⟩
        obtain ⟨r, m₁, m₂⟩ := ((ob.kept nd (mem_toList.2 a)).2 _ q i hi).2
          ((I.held i).2 fun n => ((cl _).1 k).2 ⟨i, hc, n⟩)
        have : f.step = some (some r) := congrArg Prod.snd (Option.some.inj ((due_sub b).symm.trans m₁))
        rw [Frame.Kept, this, c, show y.1.1.1 f.card = _ from m₂]; rfl
    · exact ⟨ep ▸ (I.frames f hf).1, fun k => (I.frames f hf).2 ((cl _).1 k)⟩
  · rcases ob.events _ q with q | ⟨d, -, x, hx, j, -, o', n', e⟩
    · exact I.still i run h' c' a ⟨o, n, q⟩
    · obtain ⟨-, -, e, -⟩ := Event.step.inj e
      exact (((sent_some.1 hx).2.2.2 _ e.symm).1 : False)
/-- The ends of a life beside such cheaters, if each pick keeps the invariants and names a task to sign. -/
theorem meek_ends {ι : Type} {V : ι → τ.Id → S.State → Prop} {W : ι → τ.Id → Input S → S.Out → Prop} {F : ι → τ.Pub → Prop}
    (sw : ∀ x, Stepwise g (V x) (W x)) (none : IsEmpty S.Ask) (cmd : ∀ pub s t m, (K.lead pub s t m).Calls sends 0) {name next pick C n}
    (free : ∀ w i run x, K.link run = name → M.allows w i run x) (Inv Inv' : K.Mem → Mail S → List (Record S) → Config S → Prop)
    (Pick : ι → Config S → List (Record S) → Task τ → Prop) (Was : ι → τ.Pub → List (Record S) → Record S → Config S → Prop)
    (init : ∀ r ∈ (fixed g S.setup).support, Inv K.fresh (fun _ => .none) [] (start C r) ∧ Bijective (S.card r.1) ∧
      ∃ x, F x r.1 ∧ ∀ i, V x i (r.2.1 i))
    (picks : ∀ x m b u l c, l.length < n → F x c.log.pub → Inv m u l c → Meek K (V x) (W x) name C b (l.flatMap (·.frames)) u c →
      ∀ y ∈ (guarded g K name M (l.flatMap (·.frames)) (pick l b) u c).support, ∃ x', F x' c.log.pub ∧ Inv' m y.1.2 l y.2 ∧
        Meek K (V x') (W x') name C y.1.1.2 (l.flatMap (·.frames)) y.1.2 y.2 ∧ y.1.1.2.2.2 = y.1.1.1.parties.toList ∧
        (∃ h P m, y.1.1.1 = .sign h P m) ∧ Pick x' y.2 l y.1.1.1 ∧ ∀ r l', r :: l' <:+ l → ∀ p c, Was x p l' r c → Was x' p l' r c)
    (session : ∀ m u l c t, Inv' m u l c → Leads g K name M t l (K.lead c.log.pub name t m) (u, [], c) fun x z =>
      Inv x.2 z.1 (closing t l x.1 z) z.2.2)
    (was : ∀ x c l (r : Record S) c', Pick x c l r.task → c.log.events <:+ c'.log.events → Was x c.log.pub l r c')
    (stay : ∀ x p l r (c c' : Config S), Was x p l r c → c.log.events <:+ c'.log.events → Was x p l r c') :
    ∀ y ∈ (fixed g (M.play C (K.beside (meek name next pick) n))).support, y.1.length = n ∧ ∃ x m b u, F x y.2.log.pub ∧
      Inv m u y.1 y.2 ∧ Meek K (V x) (W x) name C b (y.1.flatMap (·.frames)) u y.2 ∧
      ∀ r l, r :: l <:+ y.1 → Was x y.2.log.pub l r y.2 := by
  intro y hy
  obtain ⟨m, b, u, e, x, h⟩ := runs_ends (meek name next pick) C n (fun k m b u l c => l.length + k = n ∧ ∃ x, F x c.log.pub ∧
    Inv m u l c ∧ Meek K (V x) (W x) name C b (l.flatMap (·.frames)) u c ∧ ∀ r l', r :: l' <:+ l → Was x c.log.pub l' r c)
    (fun r hr => by
      obtain ⟨a, b, x, c, d⟩ := init r hr
      exact ⟨by simp, x, c, a, .start b d _, fun _ _ h => by simp at h⟩)
    (fun k m b u l c ⟨e, x, f, i, me, old⟩ y hy => by
      obtain ⟨x', f', i', mk', lst, ⟨h, P, msg, et⟩, pk, up⟩ := picks x m b u l c (by omega) f i me y hy
      have pl := plays_of_guarded _ _ _ y hy
      have ep : y.2.log.pub = c.log.pub := pl.pub
      obtain ⟨⟨⟨t, b'⟩, u'⟩, c'⟩ := y
      obtain rfl : t = _ := et
      have grow := leads_inv (g := g) (K := K) (s := name) (M := M) (t := .sign h P msg) (l := l)
        (I := fun z => z.2.2.log.pub = c'.log.pub ∧ c'.log.events <:+ z.2.2.log.events)
        (fun z _ _ _ _ h p => ⟨p.pub.trans h.1, h.2.trans p.suffix⟩) (fun _ x => none.elim x)
        (K.lead c'.log.pub name (.sign h P msg) m) (u', [], c') ⟨rfl, List.suffix_rfl⟩
      rw [← ep]
      refine (((Meek.runs (next := next) (pick := pick) (sw x') free _ (cmd ..) (z := (u', [], c')) lst mk' none).and_leads (session m u' l c' _ i')).and_leads grow).mono
        fun v b'' z ⟨⟨a₁, a₂⟩, a₃, a₄⟩ => ⟨by rw [← e, List.length_cons]; omega, x', a₃ ▸ ep ▸ f', a₂, a₁, fun r l' q => ?_⟩
      rcases List.suffix_cons_iff.1 q with q | q
      · cases q; exact a₃ ▸ was x' c' l _ _ pk a₄
      · exact a₃ ▸ ep ▸ stay _ _ _ _ _ _ (up _ _ q _ _ (old r l' q)) (pl.suffix.trans a₄)) y hy
  exact ⟨e, x, m, b, u, h⟩
/-- The same beside obedient cheaters whose rule picks tasks to sign. -/
theorem obedient_ends {ι : Type} {V : ι → τ.Id → S.State → Prop} {W : ι → τ.Id → Input S → S.Out → Prop} {F : ι → τ.Pub → Prop}
    (sw : ∀ x, Stepwise g (V x) (W x)) (none : IsEmpty S.Ask) (cmd : ∀ pub s t m, (K.lead pub s t m).Calls sends 0) {name next C n}
    (free : ∀ w i run x, K.link run = name → M.allows w i run x) (Inv : K.Mem → Mail S → List (Record S) → Config S → Prop)
    (init : ∀ r ∈ (fixed g S.setup).support, Inv K.fresh (fun _ => .none) [] (start C r) ∧ Bijective (S.card r.1) ∧
      ∃ x, F x r.1 ∧ ∀ i, V x i (r.2.1 i)) (signs : ∀ pub l, ∃ h P m, next pub l = .sign h P m)
    (session : ∀ m u l c t, Inv m u l c → Leads g K name M t l (K.lead c.log.pub name t m) (u, [], c) fun x z =>
      Inv x.2 z.1 (closing t l x.1 z) z.2.2) :
    ∀ y ∈ (fixed g (M.play C (K.beside (obedient name next) n))).support, y.1.length = n ∧ ∃ x m b u, F x y.2.log.pub ∧
      Inv m u y.1 y.2 ∧ Meek K (V x) (W x) name C b (y.1.flatMap (·.frames)) u y.2 ∧
      ∀ r l, r :: l <:+ y.1 → r.task = next y.2.log.pub l :=
  meek_ends (pick := (obedient name next).pick) sw none cmd free Inv Inv (fun _ c l t => t = next c.log.pub l) (fun _ p l r _ => r.task = next p l)
    init (fun x m b u l c _ f i mk y hy => by
      obtain rfl := (guarded_pure _ _ _).1 hy
      exact ⟨x, f, i, ⟨mk.set, mk.pub, mk.cards, mk.held, mk.bad, mk.empty, mk.states, mk.frames, mk.still⟩, rfl, signs _ _,
        by rw [mk.pub], fun _ _ _ _ _ h => h⟩) session (fun _ _ _ _ _ h _ => h) fun _ _ _ _ _ _ h _ => h
/-- A step in a run of another coordinator passes the guard and runs. -/
theorem guarded_foreign {s past i run x} {u : Mail S} {c : Config S} (hl : K.link run ≠ s) (may : May M c i run x) {y}
    (h : y ∈ (guarded g K s M past (call (Move.step i run x)) u c).support) :
    ∃ o, y.1 = (some o, u) ∧ Steps g c i run x o y.2 := by
  unfold guarded at h
  rw [Pg.serve_call] at h
  simp only [Coordinator.guard, hl, false_and, if_false, ne_eq, not_false_eq_true, true_or, if_true] at h
  rw [Pg.serve_map, Pg.serve_call, fixed_map, PMF.mem_support_map_iff] at h
  obtain ⟨a, ha, rfl⟩ := h
  rcases answer_step ha with ⟨-, n⟩ | ⟨-, o, e, st⟩
  exacts [(n may).elim, ⟨o, by rw [e], st⟩]
theorem Meek.foreign {V' : τ.Id → S.State → Prop} {W' : τ.Id → Input S → S.Out → Prop} {s C b u i run x o} {c c' : Config S}
    (h : Meek K V W s C b [] u c) (hl : K.link run ≠ s) (al : M.allows c.log i run x) (st : Steps g c i run x o c')
    (no : ∀ h c a, x ≠ .inl (.reshare h c a)) (v : ∀ j, V' j ((b.2.1 j).getD (c'.state j))) : Meek K V' W' s C b [] u c' := by
  have bad : ∀ j, c'.log.Corrupt j ↔ c.log.Corrupt j := fun j => by
    simp only [Log.Corrupt, st.events, List.mem_cons, reduceCtorEq, false_or]
  refine ⟨Settled.moves (a := (u, c)) (b := (u, c')) h.set (.foreign hl al st), h.pub.trans st.pub.symm, st.pub ▸ h.cards,
    fun j => (h.held j).trans (not_congr (bad j).symm), fun j => (bad j).trans (h.bad j), h.empty, v, fun _ q => by simp at q,
    fun j k h' c₁ a ⟨o', n, q⟩ => ?_⟩
  rw [st.events] at q
  rcases List.mem_cons.1 q with q | q
  · exact no _ _ _ (Event.step.inj q).2.2.1.symm
  · exact h.still j k h' c₁ a ⟨o', n, q⟩
theorem frame_of_heard {s t l ask rs} {u : Mail S} {said c o} (par : ∀ f ∈ rs.flatten, f.card ∈ t.parties)
    (h : heard K s t l ask rs u said c = some o) : ∃ f ∈ framesOf K s t l ask rs u said, f.card = c ∧ f.heard = some o := by
  obtain ⟨x, a, b⟩ := Option.bind_eq_some_iff.1 h
  refine ⟨⟨c, x.1, x.2, said c⟩, mem_framesOf.2 ⟨?_, a, rfl⟩, rfl, b⟩
  unfold due at a
  split_ifs at a with q
  rcases q with q | ⟨f, hf, rfl⟩
  · obtain ⟨x, q⟩ := Option.isSome_iff_exists.1 q; exact (sent_some.1 q).2.1
  · exact par f hf
end Common.Threshold.Rounds.Sigs
