import Common.Threshold.Proof.Rounds.Tidy
/-! # A round beside obedient cheaters -/
noncomputable section
namespace Common.Threshold.Rounds
open Classical Finset Function Common Common.Threshold.Witness
variable {τ : Types} {O α β : Type} {RO : O → Type} {S : Scheme τ O RO}
variable {g : (x : O) → RO x} {K : Coordinator S} {s : ℕ} {M : Model S} {past : List (Frame S)}

/-- The replies so far, the states of the corrupt machines, the mail and the state of the game. -/
structure Stage (S : Scheme τ O RO) where
  (said : τ.Card → Option S.Out) (held : τ.Id → Option S.State) (mail : Mail S) (game : Config S)
/-- The machine that obedient cheaters use for a card. -/
def machine (S : Scheme τ O RO) (pub : τ.Pub) (d : τ.Card) : Option τ.Id := if h : ∃ i, S.card pub i = d then some h.choose else none
theorem machine_card {pub d i} (h : machine S pub d = some i) : S.card pub i = d := by
  unfold machine at h; split_ifs at h with e; cases h; exact e.choose_spec
theorem machine_of_sole {w : Log S} {d i} (h : ∀ j, S.card w.pub j = d ↔ j = i) : machine S w.pub d = some i := by
  have e : ∃ j, S.card w.pub j = d := ⟨i, (h i).2 rfl⟩
  rw [machine, dif_pos e, (h _).1 e.choose_spec]
variable (g) (ask : τ.Card → Option (Input S))
/-- The cards are served in order. An honest machine takes its step, and the code of a corrupt one runs on its state. -/
inductive Obeys : List τ.Card → Stage S → Stage S → Prop
  | nil (z) : Obeys [] z z
  | skip {d l z z'} : ask d = none ∨ machine S z.game.log.pub d = none → Obeys l z z' → Obeys (d :: l) z z'
  | honest {d l z z' x i y c} : ask d = some x → machine S z.game.log.pub d = some i → z.held i = none →
      Steps g z.game i x.1 x.2 y c → Obeys l ⟨update z.said d (some y.1), z.held, update z.mail d (some (x, some (some y))), c⟩ z' →
      Obeys (d :: l) z z'
  | corrupt {d l z z' x i q k y q' sh} : ask d = some x → machine S z.game.log.pub d = some i → z.held i = some q →
      k ∈ S.coins.support →
      ((y, q'), sh) ∈ (fixed g ((S.step i x.1 x.2 k q).serve (S.link z.game.log.Corrupt i) z.game.shared)).support →
      Obeys l ⟨update z.said d (some y.1), update z.held i (some q'), z.mail, { z.game with shared := sh }⟩ z' →
      Obeys (d :: l) z z'
variable {g ask}
theorem guarded_bind (p : Prog (Move S) Move.Reply α) (f : α → Prog (Move S) Move.Reply β) (u : Mail S) (c : Config S) {y} :
    y ∈ (guarded g K s M past (p >>= f) u c).support ↔ ∃ a ∈ (guarded g K s M past p u c).support,
      y ∈ (guarded g K s M past (f a.1.1) a.1.2 a.2).support := by
  unfold guarded
  rw [Pg.serve_bind, Pg.serve_bind, mem_support_fixed_bind]
  refine exists_congr fun a => and_congr_right fun ha => ?_
  rw [show a.2.log.pub = c.log.pub from (plays_of_guarded (g := g) (K := K) (s := s) (M := M) p u c a ha).pub]
theorem guarded_pure (a : α) (u : Mail S) (c : Config S) {y} : y ∈ (guarded g K s M past (pure a) u c).support ↔ y = ((a, u), c) := by
  simp [guarded, Prog.serve]
theorem guarded_map (f : α → β) (p : Prog (Move S) Move.Reply α) (u : Mail S) (c : Config S) {y} :
    y ∈ (guarded g K s M past (f <$> p) u c).support ↔ ∃ a ∈ (guarded g K s M past p u c).support, y = ((f a.1.1, a.1.2), a.2) := by
  rw [Pg.map_eq, guarded_bind]
  exact exists_congr fun a => and_congr_right fun _ => guarded_pure _ _ _
theorem guarded_sample (p : PMF α) (u : Mail S) (c : Config S) {y} :
    y ∈ (guarded g K s M past (sample p) u c).support ↔ ∃ a ∈ p.support, y = ((a, u), c) := by
  simp [guarded, sample, Prog.serve]
/-- The code of a corrupt machine runs as the game would run it. -/
theorem guarded_obey {i : τ.Id} (p : Prog (O ⊕ S.Ask) (Two RO S.Ans) α) (u : Mail S) (c : Config S) (hi : c.log.Corrupt i) {y}
    (h : y ∈ (guarded g K s M past (obey i p) u c).support) :
    ∃ r ∈ (fixed g (p.serve (S.link c.log.Corrupt i) c.shared)).support, y = ((some r.1, u), { c with shared := r.2 }) := by
  induction p generalizing c with
  | ret a => exact ⟨(a, c.shared), by simp [Prog.serve], (guarded_pure _ _ _).1 h⟩
  | draw p k ih =>
    obtain ⟨b, hb, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
    obtain ⟨r, hr, e⟩ := ih b c hi h
    exact ⟨r, (PMF.mem_support_bind_iff _ _ _).2 ⟨b, hb, hr⟩, e⟩
  | ask x k ih =>
    cases x with
    | inl x => exact ih (g x) c hi (by simpa [obey, guarded_ask, Coordinator.guard, Pg.map_eq, Prog.serve, Model.answer] using h)
    | inr x =>
      rw [obey, guarded_ask, PMF.mem_support_bind_iff] at h
      obtain ⟨a, ha, h⟩ := h
      simp only [Coordinator.guard] at ha
      rw [Pg.serve_map, Pg.serve_call, fixed_map, PMF.mem_support_map_iff] at ha
      obtain ⟨a', ha', rfl⟩ := ha
      simp only [Model.answer, Option.mem_def, Option.some.injEq, forall_eq', hi, if_true, fixed_map, PMF.mem_support_map_iff] at ha'
      obtain ⟨r, hr, rfl⟩ := ha'
      obtain ⟨r', hr', e⟩ := ih r.1 { c with shared := r.2 } hi h
      exact ⟨r', mem_support_fixed_bind g |>.2 ⟨r, hr, hr'⟩, e⟩
/-- An open request that fits, and that the rule allows, is carried, and its step runs. -/
theorem guarded_carry {i : τ.Id} {x : Input S} {u : Mail S} {c : Config S} (hl : K.link x.1 = s)
    (hu : u (S.card c.log.pub i) = some (x, none)) (hi : ¬ c.log.Corrupt i) (ha : M.allows c.log i x.1 x.2)
    (hx : x.2.isLeft → ∀ t, ¬ c.log.Started i x.1 t) {y}
    (h : y ∈ (guarded g K s M past (call (Move.step i x.1 x.2)) u c).support) :
    ∃ o, y.1 = (some o, update u (S.card c.log.pub i) (some (x, some (some o)))) ∧ Steps g c i x.1 x.2 o y.2 := by
  unfold guarded at h
  rw [Pg.serve_call] at h
  simp only [Coordinator.guard, hl, hu, and_self, if_true] at h
  rw [Pg.serve_map, Pg.serve_call, fixed_map, PMF.mem_support_map_iff] at h
  obtain ⟨a, h, rfl⟩ := h
  rcases answer_step h with ⟨-, e⟩ | ⟨-, o, e, st⟩
  · exact absurd ⟨hi, ha, hx⟩ e
  · exact ⟨o, by rw [e], st⟩
/-- What the fold of `obedient` does at one card. -/
def obeyAt (pub : τ.Pub) (ask : τ.Card → Option (Input S)) (y : (τ.Card → Option S.Out) × (τ.Id → Option S.State)) (c : τ.Card) :
    Prog (Move S) Move.Reply ((τ.Card → Option S.Out) × (τ.Id → Option S.State)) :=
  if h : (ask c).isSome ∧ ∃ i, S.card pub i = c then
    let x := (ask c).get h.1; let i := h.2.choose
    match y.2 i with
    | none => (fun o => (update y.1 c (o.map (·.1)), y.2)) <$> call (Move.step i x.1 x.2)
    | some z => do
      let o ← obey i (S.step i x.1 x.2 (← sample S.coins) z)
      pure (update y.1 c (o.map (·.1.1)), update y.2 i (some (o.elim z (·.2))))
  else pure y
theorem obeys_fold (free : ∀ w i run x, K.link run = s → M.allows w i run x) (l : List τ.Card) (nd : l.Nodup) (z : Stage S) (bad : ∀ i, z.held i = none ↔ ¬ z.game.log.Corrupt i)
    (fits : ∀ d ∈ l, ∀ x ∈ ask d, K.link x.1 = s ∧ z.mail d = some (x, none) ∧
      ∀ i, S.card z.game.log.pub i = d → x.2.isLeft → ∀ t, ¬ z.game.log.Started i x.1 t) {y}
    (h : y ∈ (guarded g K s M past (l.foldlM (obeyAt z.game.log.pub ask) (z.said, z.held)) z.mail z.game).support) :
    Obeys g ask l z ⟨y.1.1.1, y.1.1.2, y.1.2, y.2⟩ := by
  induction l generalizing z with
  | nil => rw [List.foldlM_nil, guarded_pure] at h; subst h; exact .nil _
  | cons d l ih =>
    rw [List.foldlM_cons, guarded_bind] at h
    obtain ⟨a, ha, h⟩ := h
    have nd' := (List.nodup_cons.1 nd).2
    have out : ∀ e ∈ l, e ≠ d := fun e he q => (List.nodup_cons.1 nd).1 (q ▸ he)
    unfold obeyAt at ha
    split_ifs at ha with hc
    · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hc.1
      have hm : machine S z.game.log.pub d = some hc.2.choose := dif_pos hc.2
      have hd := hc.2.choose_spec
      have ex : (ask d).get hc.1 = x := by simp [hx]
      obtain ⟨f₁, f₂, f₃⟩ := fits d List.mem_cons_self x hx
      dsimp only at ha
      rw [ex] at ha
      generalize hc.2.choose = i at *
      cases hq : z.held i with
      | none =>
        rw [hq, guarded_map] at ha
        obtain ⟨b, hb, rfl⟩ := ha
        obtain ⟨o, eb, st⟩ := guarded_carry f₁ (hd ▸ f₂) ((bad i).1 hq) (free _ _ _ _ f₁) (f₃ i hd) hb
        rw [eb, hd] at h
        refine .honest hx hm hq st (ih nd' ⟨_, _, _, _⟩ (fun j => ?_) (fun e he x' hx' => ?_) (by rw [st.pub]; exact h))
        · rw [bad j]; simp only [Log.Corrupt, st.events, List.mem_cons, reduceCtorEq, false_or]
        · obtain ⟨a₁, a₂, a₃⟩ := fits e (List.mem_cons_of_mem _ he) x' hx'
          refine ⟨a₁, by simpa only [update_of_ne (out e he)] using a₂, fun j hj hl t ⟨o', n', q⟩ => ?_⟩
          dsimp only at hj q
          rw [st.pub] at hj; rw [st.events] at q
          rcases List.mem_cons.1 q with q | q
          · obtain rfl : j = i := by injection q
            exact out e he (hj.symm.trans hd)
          · exact a₃ j hj hl t ⟨o', n', q⟩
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
        refine .corrupt hx hm hq hk hr (ih nd' ⟨_, _, _, _⟩ (fun j => ?_) (fun e he => fits e (List.mem_cons_of_mem _ he)) h)
        by_cases e : j = i
        · subst e; simp [hi]
        · simpa only [update_of_ne e] using bad j
    · rw [guarded_pure] at ha
      subst ha
      refine .skip ?_ (ih nd' z bad (fun e he => fits e (List.mem_cons_of_mem _ he)) h)
      by_cases e : (ask d).isSome
      · exact .inr (dif_neg fun q => hc ⟨e, q⟩)
      · exact .inl (by simpa using e)
/-- **A round beside obedient cheaters**, where the rule allows each step in the coordinator's runs. -/
theorem obeys_round (free : ∀ w i run x, K.link run = s → M.allows w i run x) {next t l ask} {z : Place S} {held} (set : Settled K s (z.2.1.flatten ++ l.flatMap (·.frames)) z.1 z.2.2)
    (bad : ∀ i, held i = none ↔ ¬ z.2.2.log.Corrupt i) {y}
    (h : y ∈ (guarded g K s M past ((obedient s next).answer (sent K s t l ask z.2.1) (z.2.2.log.pub, held, t.parties.toList))
      (opened K s t l ask z.2.1 z.1) z.2.2).support) :
    y.1.1.2.1 = z.2.2.log.pub ∧ y.1.1.2.2.2 = t.parties.toList ∧ Obeys g (sent K s t l ask z.2.1) t.parties.toList
      ⟨fun _ => none, held, opened K s t l ask z.2.1 z.1, z.2.2⟩ ⟨y.1.1.1, y.1.1.2.2.1, y.1.2, y.2⟩ := by
  obtain ⟨a, ha, rfl⟩ := (guarded_map (fun y : _ × _ => (y.1, z.2.2.log.pub, y.2, t.parties.toList))
    (t.parties.toList.foldlM (obeyAt z.2.2.log.pub (sent K s t l ask z.2.1)) (fun _ => none, held)) _ _).1 h
  refine ⟨rfl, rfl, obeys_fold free _ (Finset.nodup_toList _) ⟨_, _, _, _⟩ bad (fun d _ x hx => ?_) ha⟩
  have f := (sent_some.1 hx).2
  refine ⟨f.2.1, opened_sent hx, fun i hi hl t' => ?_⟩
  obtain ⟨run, y | y⟩ := x
  · exact set.fresh (hi ▸ f) t'
  · cases hl
theorem Obeys.pub {l z z'} (h : Obeys g ask l z z') : z'.game.log.pub = z.game.log.pub := by
  induction h with
  | honest _ _ _ st _ ih => exact ih.trans st.pub
  | nil => rfl
  | skip _ _ ih | corrupt _ _ _ _ _ _ ih => exact ih
theorem Obeys.corrupt_iff {l z z'} (h : Obeys g ask l z z') (i) : z'.game.log.Corrupt i ↔ z.game.log.Corrupt i := by
  induction h with
  | honest _ _ _ st _ ih => exact ih.trans (by simp only [Log.Corrupt, st.events, List.mem_cons, reduceCtorEq, false_or])
  | nil => rfl
  | skip _ _ ih | corrupt _ _ _ _ _ _ ih => exact ih
theorem Obeys.held_iff {l z z'} (h : Obeys g ask l z z') (i) : z'.held i = none ↔ z.held i = none := by
  induction h with
  | @corrupt d l z z' x j q k y q' sh _ _ hq _ _ _ ih =>
    refine ih.trans ?_
    by_cases e : i = j
    · subst e; simp [hq]
    · simp only [update_of_ne e]
  | nil => rfl
  | skip _ _ ih | honest _ _ _ _ _ ih => exact ih
/-- Cards outside the list keep their replies and their mail. -/
theorem Obeys.other {l z z'} (h : Obeys g ask l z z') {d} (hd : d ∉ l) : z'.said d = z.said d ∧ z'.mail d = z.mail d := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | skip _ _ ih => exact ih fun q => hd (List.mem_cons_of_mem _ q)
  | honest _ _ _ _ _ ih | corrupt _ _ _ _ _ _ ih =>
    have := ih fun q => hd (List.mem_cons_of_mem _ q)
    simpa only [update_of_ne (List.ne_of_not_mem_cons hd)] using this
/-- Each new event is the step of a request at the machine of its card. -/
theorem Obeys.events {l z z'} (h : Obeys g ask l z z') : ∀ e ∈ z'.game.log.events, e ∈ z.game.log.events ∨
    ∃ d ∈ l, ∃ x ∈ ask d, ∃ i ∈ machine S z.game.log.pub d, ∃ o n, e = .step i x.1 x.2 o n := by
  induction h with
  | nil => exact fun e h => .inl h
  | skip _ _ ih | corrupt _ _ _ _ _ _ ih =>
    exact fun e h => (ih e h).imp_right fun ⟨d, a, b⟩ => ⟨d, List.mem_cons_of_mem _ a, b⟩
  | honest hx hm _ st _ ih =>
    intro e h
    rcases ih e h with q | ⟨d, a, b⟩
    · rw [st.events] at q
      exact (List.mem_cons.1 q).elim (fun q => .inr ⟨_, List.mem_cons_self, _, hx, _, hm, _, _, q⟩) .inl
    · exact .inr ⟨d, List.mem_cons_of_mem _ a, by rw [st.pub] at b; exact b⟩
/-- A request to a card whose machine is honest is carried, and its reply is brought. A card with no request gets none. -/
theorem Obeys.kept {l z z'} (h : Obeys g ask l z z') (nd : l.Nodup) {d} (hd : d ∈ l) :
    (ask d = none → z'.said d = z.said d ∧ z'.mail d = z.mail d) ∧
    ∀ x ∈ ask d, ∀ i ∈ machine S z.game.log.pub d, (z'.said d).isSome ∧
      (z.held i = none → ∃ y, z'.mail d = some (x, some (some y)) ∧ z'.said d = some y.1) := by
  induction h with
  | nil => cases hd
  | @skip e l z z' hs o ih =>
    rcases List.mem_cons.1 hd with rfl | hd
    · exact ⟨fun _ => o.other (List.nodup_cons.1 nd).1, fun x hx i hi => by rcases hs with q | q <;> simp_all⟩
    · exact ih (List.nodup_cons.1 nd).2 hd
  | @honest e l z z' x i y c hx hm hq st o ih =>
    rcases List.mem_cons.1 hd with rfl | hd
    · have := o.other (List.nodup_cons.1 nd).1
      simp only [update_self] at this
      refine ⟨fun q => by simp [q] at hx, fun x' hx' i' _ => ⟨by simp [this.1], fun _ => ⟨y, ?_, this.1⟩⟩⟩
      rw [this.2, Option.some.inj (hx.symm.trans hx')]
    · have ne : d ≠ e := fun q => (List.nodup_cons.1 nd).1 (q ▸ hd)
      have := ih (List.nodup_cons.1 nd).2 hd
      simpa only [update_of_ne ne, st.pub] using this
  | @corrupt e l z z' x i q k y q' sh hx hm hq _ _ o ih =>
    rcases List.mem_cons.1 hd with rfl | hd
    · have := o.other (List.nodup_cons.1 nd).1
      simp only [update_self] at this
      refine ⟨fun q => by simp [q] at hx, fun x' _ i' hi' => ⟨by simp [this.1], fun n => ?_⟩⟩
      rw [← Option.some.inj (hm.symm.trans hi'), hq] at n; cases n
    · have ne : d ≠ e := fun q => (List.nodup_cons.1 nd).1 (q ▸ hd)
      have := ih (List.nodup_cons.1 nd).2 hd
      simp only [update_of_ne ne] at this
      refine ⟨this.1, fun x' hx' j hj => ⟨(this.2 x' hx' j hj).1, fun n => (this.2 x' hx' j hj).2 ?_⟩⟩
      rw [update_of_ne fun e' => by rw [e', hq] at n; cases n]; exact n
end Common.Threshold.Rounds
