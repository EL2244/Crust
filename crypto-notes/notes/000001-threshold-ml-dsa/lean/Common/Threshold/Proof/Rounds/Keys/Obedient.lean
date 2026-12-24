import Common.Threshold.Proof.Rounds.Obey
/-! # Obedient corrupt machines, matched by a game with nobody corrupt

If no call of a machine to a resource reads who is corrupt, a run beside obedient cheaters has a twin in which each machine
is honest. The coordinator hears the same replies in both. -/
noncomputable section
namespace Common.Threshold.Rounds
open Classical Finset Function Common Common.Threshold.Witness
variable {τ : Types} {O α : Type} {RO : O → Type} {S : Scheme τ O RO}
variable {g : (x : O) → RO x} {K : Coordinator S} {s : ℕ} {M : Model S}

/-- The second game has nobody corrupt, and its states are those that the cheaters hold, where they hold any. -/
structure Mirror (held : τ.Id → Option S.State) (c c' : Config S) : Prop where
  pub : c'.log.pub = c.log.pub
  bad : ∀ i, held i = none ↔ ¬ c.log.Corrupt i
  clean : ∀ i, ¬ c'.log.Corrupt i
  state : ∀ i, c'.state i = (held i).getD (c.state i)
  shared : c'.shared = c.shared
theorem link_of_even (even : Impartial S) (bad bad' : τ.Id → Prop) (i : τ.Id) : S.link bad i = S.link bad' i := by
  funext x z
  cases x with
  | inl x => rfl
  | inr x => exact even bad bad' i x z
theorem Steps.corrupt_iff {c c' : Config S} {i run x y} (h : Steps g c i run x y c') (j) : c'.log.Corrupt j ↔ c.log.Corrupt j := by
  simp only [Log.Corrupt, h.events, List.mem_cons, reduceCtorEq, false_or]
variable {ask : τ.Card → Option (Input S)}
theorem Obeys.mirror (even : Impartial S) {l z z₁} (h : Obeys g ask l z z₁) (nd : l.Nodup) {u' : Mail S} {c' : Config S}
    (m : Mirror z.held z.game c')
    (fresh : ∀ d ∈ l, ∀ x ∈ ask d, ∀ i, S.card c'.log.pub i = d → x.2.isLeft → ∀ t, ¬ c'.log.Started i x.1 t) :
    ∃ u₁ c₁, Mirror z₁.held z₁.game c₁ ∧ Obeys g ask l ⟨z.said, fun _ => none, u', c'⟩ ⟨z₁.said, fun _ => none, u₁, c₁⟩ := by
  have later : ∀ {d l i} {x : Input S} {y} {c' c₁ : Config S}, (d :: l).Nodup → S.card c'.log.pub i = d → Steps g c' i x.1 x.2 y c₁ →
      (∀ e ∈ d :: l, ∀ x ∈ ask e, ∀ i, S.card c'.log.pub i = e → x.2.isLeft → ∀ t, ¬ c'.log.Started i x.1 t) →
      ∀ e ∈ l, ∀ x ∈ ask e, ∀ i, S.card c₁.log.pub i = e → x.2.isLeft → ∀ t, ¬ c₁.log.Started i x.1 t := by
    intro d l i x y c' c₁ nd hd st fr e he x' hx' j hj hl t ⟨o', n', q⟩
    rw [st.pub] at hj; rw [st.events] at q
    rcases List.mem_cons.1 q with q | q
    · obtain rfl : j = i := by injection q
      exact (List.nodup_cons.1 nd).1 ((hj.symm.trans hd) ▸ he)
    · exact fr e (List.mem_cons_of_mem _ he) x' hx' j hj hl t ⟨o', n', q⟩
  induction h generalizing u' c' with
  | nil z => exact ⟨u', c', m, .nil _⟩
  | skip hs _ ih =>
    obtain ⟨u₁, c₁, a, b⟩ := ih (List.nodup_cons.1 nd).2 (u' := u') m fun e he => fresh e (List.mem_cons_of_mem _ he)
    exact ⟨u₁, c₁, a, .skip (by rw [show (Stage.mk _ _ u' c').game.log.pub = _ from m.pub]; exact hs) b⟩
  | @honest d l z z' x i y c hx hm hq st _ ih =>
    have hd : S.card c'.log.pub i = d := m.pub ▸ machine_card hm
    obtain ⟨-, -, k, hk, q, sh, hr, rfl⟩ := id st
    have st' : Steps g c' i x.1 x.2 y ⟨c'.log.add (.step i x.1 x.2 y.1 y.2), update c'.state i q, sh⟩ :=
      ⟨m.clean i, fresh d List.mem_cons_self x hx i hd, k, hk, q, sh, by
        rw [m.state, hq, m.shared, link_of_even even _ z.game.log.Corrupt]; exact hr, rfl⟩
    obtain ⟨u₁, c₁, a, b⟩ := ih (List.nodup_cons.1 nd).2 (u' := update u' d (some (x, some (some y))))
      (c' := ⟨c'.log.add (.step i x.1 x.2 y.1 y.2), update c'.state i q, sh⟩) ⟨m.pub, fun j => (m.bad j).trans (not_congr (st.corrupt_iff j).symm), fun j => mt (st'.corrupt_iff j).1 (m.clean j),
        fun j => by
          by_cases e : j = i
          · subst e; simp [hq]
          · simpa only [update_of_ne e] using m.state j, rfl⟩ (later nd hd st' fresh)
    exact ⟨u₁, c₁, a, .honest hx (m.pub ▸ hm) rfl st' b⟩
  | @corrupt d l z z' x i q k y q' sh hx hm hq hk hr _ ih =>
    have hd : S.card c'.log.pub i = d := m.pub ▸ machine_card hm
    have st' : Steps g c' i x.1 x.2 y ⟨c'.log.add (.step i x.1 x.2 y.1 y.2), update c'.state i q', sh⟩ :=
      ⟨m.clean i, fresh d List.mem_cons_self x hx i hd, k, hk, q', sh, by
        rw [m.state, hq, m.shared, link_of_even even _ z.game.log.Corrupt]; exact hr, rfl⟩
    obtain ⟨u₁, c₁, a, b⟩ := ih (List.nodup_cons.1 nd).2 (u' := update u' d (some (x, some (some y))))
      (c' := ⟨c'.log.add (.step i x.1 x.2 y.1 y.2), update c'.state i q', sh⟩) ⟨m.pub, fun j => by
          by_cases e : j = i
          · subst e
            simp only [update_self, reduceCtorEq, false_iff]
            exact fun n => by rw [(m.bad j).2 n] at hq; cases hq
          · simpa only [update_of_ne e] using m.bad j,
        fun j => mt (st'.corrupt_iff j).1 (m.clean j),
        fun j => by
          by_cases e : j = i
          · subst e; simp
          · simpa only [update_of_ne e] using m.state j, rfl⟩ (later nd hd st' fresh)
    exact ⟨u₁, c₁, a, .honest hx (m.pub ▸ hm) rfl st' b⟩
/-- With nobody corrupt, obedient cheaters only carry requests. -/
theorem Obeys.plays (free : ∀ w i run x, K.link run = s → M.allows w i run x) {l z z₁} (h : Obeys g ask l z z₁) (nd : l.Nodup)
    (hon : ∀ i, z.held i = none) (mail : ∀ d ∈ l, ∀ x ∈ ask d, K.link x.1 = s ∧ z.mail d = some (x, none)) :
    Plays g K s M (z.mail, z.game) (z₁.mail, z₁.game) := by
  induction h with
  | nil => exact .refl
  | skip _ _ ih => exact ih (List.nodup_cons.1 nd).2 hon fun e he => mail e (List.mem_cons_of_mem _ he)
  | @honest d l z z' x i y c hx hm hq st _ ih =>
    obtain ⟨a, b⟩ := mail d List.mem_cons_self x hx
    have hd := machine_card hm
    have := Moves.carry (g := g) (K := K) (M := M) (u := z.mail) a (hd ▸ b) (free _ _ _ _ a) st
    rw [hd] at this
    refine .head this (ih (List.nodup_cons.1 nd).2 hon fun e he x' hx' => ?_)
    have ne : e ≠ d := fun q => (List.nodup_cons.1 nd).1 (q ▸ he)
    simpa only [update_of_ne ne] using mail e (List.mem_cons_of_mem _ he) x' hx'
  | corrupt _ _ hq => rw [hon] at hq; cases hq

/-! ## A round from empty mail -/
/-- The party and the request of a frame. -/
def Frame.sign (f : Frame S) : τ.Card × Input S := (f.card, f.input)
theorem fits_congr {t : Task τ} {p p' : List (Frame S)} (h : p.map Frame.sign = p'.map Frame.sign) (c x) :
    K.Fits s t p c x ↔ K.Fits s t p' c x := by
  have one : ∀ {p p' : List (Frame S)}, p.map Frame.sign = p'.map Frame.sign → K.Fits s t p c x → K.Fits s t p' c x := by
    intro p p' h ⟨a, b, e⟩
    refine ⟨a, b, fun y hy => ⟨(e y hy).1, fun f' hf' q r => ?_⟩⟩
    obtain ⟨f, hf, m⟩ := List.mem_map.1 (h ▸ List.mem_map_of_mem (f := Frame.sign) hf')
    obtain ⟨m₁, m₂⟩ := Prod.ext_iff.1 m
    dsimp only [Frame.sign] at m₁ m₂
    rw [← m₂]; exact (e y hy).2 f hf (m₁.trans q) (by rw [m₂]; exact r)
  exact ⟨one h, one h.symm⟩
section
variable {t : Task τ} {l : List (Record S)} {rs : List (List (Frame S))} {u : Mail S} {a b : Config S} {said : τ.Card → Option S.Out}
theorem mail_unsent (p : Plays g K s M (opened K s t l ask rs fun _ => none, a) (u, b)) {c} (h : sent K s t l ask rs c = none) :
    u c = none := by
  have e : (opened K s t l ask rs fun _ => none, a).1 c = none := opened_none (u := fun _ => none) h
  rcases p.mail c with q | ⟨x, y, q, -⟩
  · exact q.trans e
  · rw [e] at q; cases q
theorem due_empty (p : Plays g K s M (opened K s t l ask rs fun _ => none, a) (u, b)) (c) :
    (due K s t l ask rs u c).map (·.1) = sent K s t l ask rs c := by
  cases q : sent K s t l ask rs c with
  | none => simp [due, mail_unsent p q]
  | some x => obtain ⟨y, e, -⟩ := frame_of_sent (said := fun _ => none) q p; rw [due_sent q, e]; rfl
theorem heard_empty (p : Plays g K s M (opened K s t l ask rs fun _ => none, a) (u, b)) :
    heard K s t l ask rs u said = fun c => (sent K s t l ask rs c).bind fun _ => said c := by
  funext c
  rw [heard, ← due_empty p c]; cases due K s t l ask rs u c <;> rfl
theorem frames_empty (p : Plays g K s M (opened K s t l ask rs fun _ => none, a) (u, b)) :
    (framesOf K s t l ask rs u said).map Frame.sign = t.parties.toList.filterMap fun c => (sent K s t l ask rs c).map (c, ·) := by
  rw [framesOf, List.map_filterMap]
  congr 1; funext c
  rw [← due_empty p c]; cases due K s t l ask rs u c <;> rfl
theorem closed_empty (p : Plays g K s M (opened K s t l ask rs fun _ => none, a) (u, b))
    (all : ∀ c x, sent K s t l ask rs c = some x → (said c).isSome) : closed K s t l ask rs u said = fun _ => none := by
  funext c
  rw [closed, heard_empty p]
  cases q : sent K s t l ask rs c with
  | none => simp [q, mail_unsent p q]
  | some x => simp [q, all c x q]
end

variable (K s) in
/-- What holds beside obedient cheaters between rounds: no request is open, each clean party kept each round, each command
was covered by the task, and each step after `base` was in a run of the coordinator. -/
structure Placid (base : List (Event S)) (t : Task τ) (l : List (Record S)) (z : Place S) : Prop where
  settled : Settled K s (z.2.1.flatten ++ l.flatMap (·.frames)) z.1 z.2.2
  empty : z.1 = fun _ => none
  kept : ∀ f ∈ z.2.1.flatten, z.2.2.log.Clean f.card → f.Kept
  covers : ∀ f ∈ z.2.1.flatten, ∀ y, f.input.2 = .inl y → t.Covers y ∧ ∀ f' ∈ l.flatMap (·.frames), f'.card = f.card →
    f'.input.1 = f.input.1 → f'.input.2.isRight
  own : ∀ i run x o n, .step i run x o n ∈ z.2.2.log.events → K.link run = s ∨ .step i run x o n ∈ base
  links : ∀ f ∈ z.2.1.flatten, K.link f.input.1 = s
theorem Placid.round {base t l} {z : Place S} (h : Placid K s base t l z) {held z₁}
    (bad : ∀ i, held i = none ↔ ¬ z.2.2.log.Corrupt i) (carried : ∀ d, (machine S z.2.2.log.pub d).isSome)
    (o : Obeys g (sent K s t l ask z.2.1) t.parties.toList ⟨fun _ => none, held, opened K s t l ask z.2.1 z.1, z.2.2⟩ z₁)
    (p : Plays g K s M (opened K s t l ask z.2.1 z.1, z.2.2) (z₁.mail, z₁.game)) :
    Placid K s base t l (after K s t l ask z.2.1 z₁.mail z₁.said z₁.game) := by
  have p' := p
  rw [h.empty] at p'
  have kept : ∀ c x, sent K s t l ask z.2.1 c = some x → ∃ i, S.card z.2.2.log.pub i = c ∧ (z₁.said c).isSome ∧
      (held i = none → ∃ y, z₁.mail c = some (x, some (some y)) ∧ z₁.said c = some y.1) := fun c x q => by
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 (carried c)
    exact ⟨i, machine_card hi, (o.kept (Finset.nodup_toList _) (Finset.mem_toList.2 (sent_some.1 q).2.1)).2 x q i hi⟩
  have clean : ∀ c, z₁.game.log.Clean c → z.2.2.log.Clean c := fun c => by
    simp only [Log.Clean, Log.Party, o.pub, o.corrupt_iff]; exact id
  have new : ∀ f ∈ framesOf K s t l ask z.2.1 z₁.mail z₁.said, sent K s t l ask z.2.1 f.card = some f.input := fun f hf => by
    rw [← due_empty p', (mem_framesOf.1 hf).2.1]; rfl
  refine ⟨h.settled.round p, closed_empty p' fun c x q => (kept c x q).elim fun _ r => r.2.1, fun f hf hc => ?_,
    fun f hf y hy => ?_, fun i run x o' n e => ?_, fun f hf => (List.mem_append.1 (show f ∈ framesOf .. ++ z.2.1.flatten from hf)).elim
      (fun hf => (sent_some.1 (new f hf)).2.2.1) (h.links f)⟩
  · rcases List.mem_append.1 (show f ∈ framesOf .. ++ z.2.1.flatten from hf) with hf | hf
    · obtain ⟨i, hi, -, r⟩ := kept _ _ (new f hf)
      obtain ⟨y, r₁, r₂⟩ := r ((bad i).2 fun q => (clean _ hc).2 ⟨i, hi, q⟩)
      obtain ⟨-, m₁, m₂⟩ := mem_framesOf.1 hf
      have := (due_sub m₁).symm.trans r₁
      simp only [Option.some.injEq, Prod.mk.injEq] at this
      simp [Frame.Kept, this.2, m₂, r₂]
    · exact h.kept f hf (clean _ hc)
  · rcases List.mem_append.1 (show f ∈ framesOf .. ++ z.2.1.flatten from hf) with hf | hf
    · have := (sent_some.1 (new f hf)).2.2.2 y hy
      exact ⟨this.1, fun f' hf' => this.2 f' (List.mem_append_right _ hf')⟩
    · exact h.covers f hf y hy
  · rcases o.events _ e with q | ⟨d, -, x', hx', j, -, o'', n', q⟩
    · exact h.own _ _ _ _ _ q
    · obtain rfl : run = x'.1 := by injection q
      exact .inl (sent_some.1 hx').2.2.1

variable (K s) in
/-- A place beside obedient cheaters with the state `b`, and its twin. -/
structure Matched (base base' : List (Event S)) (t : Task τ) (l l' : List (Record S)) (b : τ.Pub × (τ.Id → Option S.State) × List τ.Card) (z z' : Place S) : Prop where
  pub : b.1 = z.2.2.log.pub
  list : b.2.2 = t.parties.toList
  mirror : Mirror b.2.1 z.2.2 z'.2.2
  calm : Placid K s base t l z
  calm' : Placid K s base' t l' z'
  same : z.2.1.flatten.map Frame.sign = z'.2.1.flatten.map Frame.sign
/-- **The twin of a run.** What holds beside all cheaters holds of the twin. -/
theorem runs_twin (even : Impartial S) (free : ∀ w i run x, K.link run = s → M.allows w i run x) {next base base' t} {l l' : List (Record S)}
    (lp : (l.flatMap (·.frames)).map Frame.sign = (l'.flatMap (·.frames)).map Frame.sign) {Q : α → Place S → Prop}
    (p : Prog (Act S) Act.Reply α) (b) (z z' : Place S) (carried : ∀ d, (machine S z.2.2.log.pub d).isSome)
    (tw : Matched K s base base' t l l' b z z') (h : Leads g K s M t l' p z' Q) :
    Runs g K M t l (obedient s next) p b z fun a b z₁ => ∃ z₁', Matched K s base base' t l l' b z₁ z₁' ∧ Q a z₁' ∧
      (∀ i, z₁.2.2.log.Corrupt i ↔ z.2.2.log.Corrupt i) ∧ z.2.2.log.events <:+ z₁.2.2.log.events ∧
      z'.2.2.log.events <:+ z₁'.2.2.log.events := by
  induction p generalizing b z z' with
  | ret a => exact ⟨z', tw, h, fun _ => Iff.rfl, List.suffix_rfl, List.suffix_rfl⟩
  | draw p k ih => exact fun a ha => ih a b z z' carried tw (h a ha)
  | ask x k ih =>
    cases x with
    | oracle x => exact ih _ b z z' carried tw h
    | net x =>
      simp only [Runs, Leads] at h ⊢
      split_ifs at h ⊢ with hb
      · intro r hr
        refine ih _ b (z.1, [] :: z.2.1, { z.2.2 with shared := r.2 }) (z'.1, [] :: z'.2.1, { z'.2.2 with shared := r.2 }) carried
          ⟨tw.pub, tw.list, ⟨tw.mirror.pub, tw.mirror.bad, tw.mirror.clean, tw.mirror.state, rfl⟩,
            ⟨⟨⟨tw.calm.settled.1.mail, tw.calm.settled.1.frames, tw.calm.settled.1.started⟩, tw.calm.settled.2⟩, tw.calm.empty,
              tw.calm.kept, tw.calm.covers, tw.calm.own, tw.calm.links⟩,
            ⟨⟨⟨tw.calm'.settled.1.mail, tw.calm'.settled.1.frames, tw.calm'.settled.1.started⟩, tw.calm'.settled.2⟩, tw.calm'.empty,
              tw.calm'.kept, tw.calm'.covers, tw.calm'.own, tw.calm'.links⟩, tw.same⟩ (h r ?_)
        rw [tw.mirror.shared, hb _ z.2.2.log.Corrupt]; exact hr
      · exact ih _ b z z' carried tw h
    | round ask =>
      intro y hy
      obtain ⟨pub, held, list⟩ := b
      obtain rfl : pub = z.2.2.log.pub := tw.pub
      obtain rfl : list = t.parties.toList := tw.list
      have pl : Plays g K s M (opened K s t l ask z.2.1 z.1, z.2.2) (y.1.2, y.2) := plays_of_guarded _ _ _ y hy
      obtain ⟨e₁, e₂, o⟩ := obeys_round free tw.calm.settled tw.mirror.bad hy
      have es : sent K s t l' ask z'.2.1 = sent K s t l ask z.2.1 := by
        funext c
        have := fits_congr (K := K) (s := s) (t := t) (p := z'.2.1.flatten ++ l'.flatMap (·.frames))
          (p' := z.2.1.flatten ++ l.flatMap (·.frames)) (by rw [List.map_append, List.map_append, tw.same, lp]) c
        simp only [sent, this]
      obtain ⟨u₁, c₁, m, o'⟩ := o.mirror even (Finset.nodup_toList _) (u' := opened K s t l' ask z'.2.1 z'.1) tw.mirror
        fun d _ x hx i hi hl t' => by
          have f := (sent_some.1 (es ▸ hx : sent K s t l' ask z'.2.1 d = some x)).2
          obtain ⟨run, y | y⟩ := x
          · exact tw.calm'.settled.fresh (hi ▸ f) t'
          · cases hl
      rw [← es] at o'
      have pl' : Plays g K s M (opened K s t l' ask z'.2.1 z'.1, z'.2.2) (u₁, c₁) :=
        o'.plays free (Finset.nodup_toList _) (fun _ => rfl) fun d _ x hx => ⟨(sent_some.1 hx).2.2.1, opened_sent hx⟩
      have q := pl; rw [tw.calm.empty] at q
      have q' := pl'; rw [tw.calm'.empty] at q'
      have h' := h u₁ c₁ y.1.1.1 pl'
      rw [heard_empty q', es, ← heard_empty q] at h'
      refine (ih _ y.1.1.2 (after K s t l ask z.2.1 y.1.2 y.1.1.1 y.2) (after K s t l' ask z'.2.1 u₁ y.1.1.1 c₁) (fun d => by
          rw [show (after K s t l ask z.2.1 y.1.2 y.1.1.1 y.2).2.2.log.pub = _ from pl.pub]; exact carried d)
        ⟨e₁.trans pl.pub.symm, e₂, m, tw.calm.round tw.mirror.bad carried o pl,
          tw.calm'.round (fun i => ⟨fun _ => tw.mirror.clean i, fun _ => rfl⟩) (fun d => tw.mirror.pub ▸ carried d) o' pl', ?_⟩ h').mono
        fun a b z₁ ⟨z₁', r₁, r₂, r₃, r₄, r₅⟩ => ⟨z₁', r₁, r₂, fun i => (r₃ i).trans (o.corrupt_iff i), pl.suffix.trans r₄,
          pl'.suffix.trans r₅⟩
      simp only [after, List.flatten_cons, List.map_append]
      rw [frames_empty q, frames_empty q', es, tw.same]
end Common.Threshold.Rounds
