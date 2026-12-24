import Common.Threshold.Proof.Rounds.ObedienceMask
/-! # The two runs in lockstep -/
noncomputable section
namespace Common.Threshold.Rounds
open Classical Finset Function Common Common.Threshold.Witness
variable {τ : Types} {O α β : Type} {RO : O → Type} {S : Scheme τ O RO}
variable {K : Coordinator S} {s : ℕ} {M : Model S} {pub : τ.Pub} {C : Finset τ.Id} {init : τ.Id → S.State}
variable {ask : τ.Card → Option (Input S)}

/-- The replies so far, the mail and the state of the game, with nobody corrupt. -/
structure Walk (S : Scheme τ O RO) where (said : τ.Card → Option S.Out) (mail : Mail S) (game : Config S)
variable (pub ask) in
/-- The cards are served in order, each by one step of its machine. -/
inductive Calm : List τ.Card → Walk S → Walk S → Prop
  | nil (z) : Calm [] z z
  | skip {d l z z'} : ask d = none ∨ machine S pub d = none → Calm l z z' → Calm (d :: l) z z'
  | step {d l z z' x i r} : ask d = some x → machine S pub d = some i →
      Calm l ⟨update z.said d (some r.1.1.1), update z.mail d (some (x, some (some r.1.1))), stepped z.game i x r⟩ z' → Calm (d :: l) z z'
theorem Calm.same_pub {l z z'} (h : Calm pub ask l z z') : z'.game.log.pub = z.game.log.pub := by
  induction h with
  | nil => rfl
  | skip _ _ ih | step _ _ _ ih => exact ih
theorem Calm.events {l z z'} (h : Calm pub ask l z z') : ∀ e ∈ z'.game.log.events, e ∈ z.game.log.events ∨
    ∃ d ∈ l, ∃ x ∈ ask d, ∃ i ∈ machine S pub d, ∃ o n, e = .step i x.1 x.2 o n := by
  induction h with
  | nil => exact fun e h => .inl h
  | skip _ _ ih => exact fun e h => (ih e h).imp_right fun ⟨d, a, b⟩ => ⟨d, List.mem_cons_of_mem _ a, b⟩
  | step hx hm _ ih =>
    intro e h
    rcases ih e h with q | ⟨d, a, b⟩
    · exact (List.mem_cons.1 q).elim (fun q => .inr ⟨_, List.mem_cons_self, _, hx, _, hm, _, _, q⟩) .inl
    · exact .inr ⟨d, List.mem_cons_of_mem _ a, b⟩
theorem Calm.other {l z z'} (h : Calm pub ask l z z') {d} (hd : d ∉ l ∨ ask d = none ∨ machine S pub d = none) :
    z'.said d = z.said d ∧ z'.mail d = z.mail d := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | skip _ _ ih => exact ih (hd.imp_left fun n q => n (List.mem_cons_of_mem _ q))
  | @step e l z z' x i r hx hm _ ih =>
    have ne : d ≠ e := by
      rintro rfl
      rcases hd with q | q | q
      exacts [q List.mem_cons_self, by simp [q] at hx, by simp [q] at hm]
    simpa only [update_of_ne ne] using ih (hd.imp_left fun n q => n (List.mem_cons_of_mem _ q))
theorem Calm.kept {l z z'} (h : Calm pub ask l z z') (nd : l.Nodup) {d} (hd : d ∈ l) {x} (hx : ask d = some x) {i}
    (hi : machine S pub d = some i) : ∃ y, z'.mail d = some (x, some (some y)) ∧ z'.said d = some y.1 := by
  induction h with
  | nil => cases hd
  | skip hs _ ih =>
    rcases List.mem_cons.1 hd with rfl | hd
    · rcases hs with q | q <;> simp_all
    · exact ih (List.nodup_cons.1 nd).2 hd
  | @step e l z z' x' j r hx' _ o ih =>
    rcases List.mem_cons.1 hd with rfl | hd
    · have := o.other (.inl (List.nodup_cons.1 nd).1)
      simp only [update_self] at this
      exact ⟨r.1.1, by rw [this.2, Option.some.inj (hx.symm.trans hx')], this.1⟩
    · exact ih (List.nodup_cons.1 nd).2 hd

theorem obeyAt_skip {y d} (h : ask d = none ∨ machine S pub d = none) : obeyAt pub ask y d = pure y := by
  refine dif_neg fun q => ?_
  rcases h with h | h
  · simp [h] at q
  · simp [machine, q.2] at h
theorem obeyAt_some {y d x i} (hx : ask d = some x) (hm : machine S pub d = some i) : obeyAt pub ask y d =
    (y.2 i).elim ((fun o => (update y.1 d (o.map (·.1)), y.2)) <$> call (Move.step i x.1 x.2)) fun z =>
      sample S.coins >>= fun k => (fun o => (update y.1 d (o.map (·.1.1)), update y.2 i (some (o.elim z (·.2))))) <$>
        obey i (S.step i x.1 x.2 k z) := by
  have hc : (ask d).isSome ∧ ∃ i, S.card pub i = d := ⟨by simp [hx], i, machine_card hm⟩
  have e : hc.2.choose = i := Option.some.inj ((dif_pos hc.2).symm.trans hm)
  have ex : (ask d).get hc.1 = x := by simp [hx]
  rw [obeyAt, dif_pos hc]
  dsimp only
  rw [ex, e]
  cases y.2 i <;> simp only [Option.elim, bind_pure_comp]

theorem hid_iff {d i} (hm : machine S pub d = some i) : Hid (S := S) pub C d ↔ i ∈ C := by simp [Hid, hm]
/-- One round of obedient replies, in both runs. -/
theorem twin_fold (ev : Impartial S) (free : K.Free M s) {past past' : List (Frame S)} (l : List τ.Card) (nd : l.Nodup) (z : Walk S)
    (clean : ∀ i, ¬ z.game.log.Corrupt i)
    (fits : ∀ d ∈ l, ∀ x ∈ ask d, K.link x.1 = s ∧ z.mail d = some (x, none) ∧
      ∀ i, S.card pub i = d → x.2.isLeft → ∀ t, ¬ z.game.log.Started i x.1 t) :
    Twin (fun a b => a = (((b.1.1.1, heldOf C b.2), maskMail pub C b.1.2), maskGame C init b.2) ∧ b.1.1.2 = (fun _ => none) ∧
        Calm pub ask l z ⟨b.1.1.1, b.1.2, b.2⟩)
      (under K s M pub past' (l.foldlM (obeyAt pub ask) (z.said, heldOf C z.game)) (maskMail pub C z.mail) (maskGame C init z.game))
      (under K s M pub past (l.foldlM (obeyAt pub ask) (z.said, fun _ => none)) z.mail z.game) := by
  induction l generalizing z with
  | nil => exact .ret ⟨rfl, rfl, .nil _⟩
  | cons d l ih =>
    have nd' := (List.nodup_cons.1 nd).2
    have out : ∀ e ∈ l, e ≠ d := fun e he q => (List.nodup_cons.1 nd).1 (q ▸ he)
    rw [List.foldlM_cons, List.foldlM_cons]
    by_cases hs : ask d = none ∨ machine S pub d = none
    · rw [obeyAt_skip hs, obeyAt_skip hs, pure_bind, pure_bind]
      exact (ih nd' z clean fun e he => fits e (List.mem_cons_of_mem _ he)).mono fun a b h => ⟨h.1, h.2.1, .skip hs h.2.2⟩
    · obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 (not_or.1 hs).1
      obtain ⟨i, hm⟩ := Option.ne_none_iff_exists'.1 (not_or.1 hs).2
      have hd := machine_card hm
      obtain ⟨f₁, f₂, f₃⟩ := fits d List.mem_cons_self x hx
      have next (r : ((S.Out × List (Note τ)) × S.State) × S.Shared) := ih nd'
        ⟨update z.said d (some r.1.1.1), update z.mail d (some (x, some (some r.1.1))), stepped z.game i x r⟩
        (fun j q => clean j ((corrupt_step _ _ _ _ _ _ _ _).1 q)) fun e he x' hx' => by
          obtain ⟨a₁, a₂, a₃⟩ := fits e (List.mem_cons_of_mem _ he) x' hx'
          refine ⟨a₁, by simpa only [update_of_ne (out e he)] using a₂, fun j hj hl t q => ?_⟩
          rcases (started_step _ _ _ _ _ _ _ _ _ _).1 q with q | q
          · exact out e he (hj.symm.trans (q.1 ▸ hd))
          · exact a₃ j hj hl t q
      rw [obeyAt_some hx hm, obeyAt_some hx hm, under_bind, under_bind]
      simp only [Option.elim_none]
      rw [under_map, under_carry ev free f₁ (hd ▸ f₂) (clean i) (f₃ i hd), hd]
      simp only [map_bind, bind_assoc, Functor.map_map, bind_map_left]
      by_cases hC : i ∈ C
      · have hh : heldOf C z.game i = some (z.game.state i) := if_pos hC
        rw [hh, Option.elim_some, under_bind, under_sample, bind_map_left, bind_assoc]
        refine (Twin.refl _).bind fun k k' e => ?_
        subst e
        rw [under_map, under_obey ev _ _ _ (maskGame C init z.game) ((mask_corrupt clean).2 hC), Functor.map_map, bind_map_left]
        refine (Twin.refl _).bind fun r r' e => ?_
        subst e
        have := (next r).mono (Rel'' := fun a b => a = (((b.1.1.1, heldOf C b.2), maskMail pub C b.1.2), maskGame C init b.2) ∧
          b.1.1.2 = (fun _ => none) ∧ Calm pub ask (d :: l) z ⟨b.1.1.1, b.1.2, b.2⟩) fun a b h => ⟨h.1, h.2.1, .step hx hm h.2.2⟩
        dsimp only at this
        rw [(mask_stepped_in hC).1, (mask_stepped_in (init := init) hC).2, maskMail_in ((hid_iff hm).2 hC) f₂] at this
        exact this
      · have hh : heldOf C z.game i = none := if_neg hC
        have nh : ¬ Hid (S := S) pub C d := fun q => hC ((hid_iff hm).1 q)
        rw [hh, Option.elim_none, under_map, under_carry (c := maskGame C init z.game) ev free f₁
          (by rw [hd, maskMail, if_neg nh]; exact f₂) (fun q => hC ((mask_corrupt clean).1 q))
          fun a t q => f₃ i hd a t (mask_started.1 q).1, hd]
        simp only [map_bind, bind_assoc, Functor.map_map, bind_map_left]
        rw [show (maskGame C init z.game).state i = z.game.state i from if_neg hC]
        refine (Twin.refl _).bind fun k k' e => ?_
        subst e
        refine (Twin.refl _).bind fun r r' e => ?_
        subst e
        have := (next r).mono (Rel'' := fun a b => a = (((b.1.1.1, heldOf C b.2), maskMail pub C b.1.2), maskGame C init b.2) ∧
          b.1.1.2 = (fun _ => none) ∧ Calm pub ask (d :: l) z ⟨b.1.1.1, b.1.2, b.2⟩) fun a b h => ⟨h.1, h.2.1, .step hx hm h.2.2⟩
        dsimp only at this
        rw [(mask_stepped_out hC).1, (mask_stepped_out (init := init) hC).2, maskMail_out nh] at this
        exact this

/-! ## Sessions -/
variable {next : τ.Pub → List (Record S) → Task τ} {t : Task τ} {l : List (Record S)}
variable (K s pub next) in
/-- What holds between rounds when nobody is corrupt. -/
structure Quiet (past : List (Frame S)) (u : Mail S) (c : Config S) : Prop where
  pub_eq : c.log.pub = pub
  clean : ∀ i, ¬ c.log.Corrupt i
  started : ∀ i run y, c.log.Started i run y →
    (∃ f ∈ past, f.card = S.card pub i ∧ f.input = (run, .inl y)) ∧ ∃ l, (next pub l).Covers y
  own : ∀ i run x o n, .step i run x o n ∈ c.log.events → K.link run = s
  mail : ∀ d x, u d = some x → machine S pub d = none
  kept : ∀ f ∈ past, (machine S pub f.card = none ∧ f.heard = none) ∨ f.Kept
theorem Quiet.round {rs u c z} (h : Quiet K s pub next (rs.flatten ++ l.flatMap (·.frames)) u c) (ht : ∃ l', t = next pub l')
    (w : Calm pub (sent K s t l ask rs) t.parties.toList ⟨fun _ => none, opened K s t l ask rs u, c⟩ z) :
    Quiet K s pub next ((framesOf K s t l ask rs z.mail z.said :: rs).flatten ++ l.flatMap (·.frames))
      (closed K s t l ask rs z.mail z.said) z.game := by
  have got : ∀ {d x i}, sent K s t l ask rs d = some x → machine S pub d = some i →
      ∃ y, z.mail d = some (x, some (some y)) ∧ z.said d = some y.1 := fun hx hi =>
    w.kept (Finset.nodup_toList _) (Finset.mem_toList.2 (sent_some.1 hx).2.1) hx hi
  have idle : ∀ {d x i}, sent K s t l ask rs d = none → machine S pub d = some i → z.mail d ≠ some x := fun hx hi e => by
    have := h.mail _ _ (((opened_none hx).symm.trans (w.other (.inr (.inl hx))).2.symm).trans e)
    rw [hi] at this; cases this
  have old : ∀ {f}, f ∈ rs.flatten ++ l.flatMap (·.frames) →
      f ∈ (framesOf K s t l ask rs z.mail z.said :: rs).flatten ++ l.flatMap (·.frames) := fun hf => by
    rw [List.flatten_cons, List.append_assoc]; exact List.mem_append_right _ hf
  refine ⟨w.same_pub.trans h.pub_eq, fun i q => ?_, fun i run y ⟨o, n, q⟩ => ?_, fun i run x o n q => ?_, fun d x e => ?_,
    fun f hf => ?_⟩
  · rcases w.events _ q with q | ⟨_, _, _, _, _, _, _, _, q⟩
    exacts [h.clean i q, nomatch q]
  · rcases w.events _ q with q | ⟨d, -, x, hx, j, hj, o', n', q⟩
    · obtain ⟨⟨f, hf, e⟩, b⟩ := h.started i run y ⟨o, n, q⟩
      exact ⟨⟨f, old hf, e⟩, b⟩
    · obtain ⟨run', x⟩ := x
      cases q
      obtain ⟨y', e, -⟩ := got hx hj
      obtain ⟨l', rfl⟩ := ht
      refine ⟨⟨⟨d, _, some (some y'), z.said d⟩, ?_, (machine_card hj).symm, rfl⟩, l', ((sent_some.1 hx).2.2.2 y rfl).1⟩
      rw [List.flatten_cons, List.append_assoc]
      exact List.mem_append_left _ (mem_framesOf.2 ⟨(sent_some.1 hx).2.1, (due_sent hx).trans e, rfl⟩)
  · rcases w.events _ q with q | ⟨d, -, x', hx, j, -, o', n', q⟩
    · exact h.own _ _ _ _ _ q
    · obtain rfl : run = x'.1 := by injection q
      exact (sent_some.1 hx).2.2.1
  · cases hi : machine S pub d with
    | none => rfl
    | some i =>
      cases hx : sent K s t l ask rs d with
      | none => exact absurd (closed_sub e) (idle hx hi)
      | some x' =>
        obtain ⟨y', e₁, e₂⟩ := got hx hi
        simp [closed, heard, due_sent hx, e₁, e₂] at e
  · rw [List.flatten_cons, List.append_assoc] at hf
    rcases List.mem_append.1 hf with hf | hf
    · obtain ⟨-, e₁, e₂⟩ := mem_framesOf.1 hf
      cases hi : machine S pub f.card with
      | none => exact .inl ⟨rfl, e₂.trans (w.other (.inr (.inr hi))).1⟩
      | some i =>
        cases hx : sent K s t l ask rs f.card with
        | none => exact absurd (due_sub e₁) (idle hx hi)
        | some x' =>
          obtain ⟨y', a, b⟩ := got hx hi
          have := (due_sub e₁).symm.trans a
          exact .inr (by rw [Frame.Kept, show f.step = _ from (Prod.ext_iff.1 (Option.some.inj this)).2, e₂, b]; rfl)
    · exact h.kept f hf
theorem host_round (B : Cheaters S) (b u rs) : K.host B pub t l (.round ask) (b, u, rs) =
    (fun y => (heard K B.name t l ask rs y.2 y.1.1, y.1.2, closed K B.name t l ask rs y.2 y.1.1,
      framesOf K B.name t l ask rs y.2 y.1.1 :: rs)) <$>
      (B.answer (sent K B.name t l ask rs) b).serve (K.guard B.name pub (rs.flatten ++ l.flatMap (·.frames)))
        (opened K B.name t l ask rs u) := rfl
variable (s next) in
/-- The state of obedient cheaters. -/
def mind (pub : τ.Pub) (held : τ.Id → Option S.State) (L : List τ.Card) : (obedient s next).σ := (pub, held, L)
variable (K s M next pub t l) in
/-- A program of the coordinator beside obedient cheaters, in the game. -/
def hosted (p : Prog (Act S) Act.Reply α) (b : (obedient s next).σ) (u : Mail S) (rs : List (List (Frame S))) (c : Config S) :
    Prog O RO ((α × (obedient s next).σ × Mail S × List (List (Frame S))) × Config S) :=
  (p.serve (K.host (obedient s next) pub t l) (b, u, rs)).serve M.answer c
theorem hosted_round (k : (τ.Card → Option S.Out) → Prog (Act S) Act.Reply α) (held L u rs) (c : Config S) :
    hosted K s M pub next t l (.ask (.round ask) k) (mind s next pub held L) u rs c =
      under K s M pub (rs.flatten ++ l.flatMap (·.frames)) (L.foldlM (obeyAt pub (sent K s t l ask rs)) (fun _ => none, held))
        (opened K s t l ask rs u) c >>= fun y =>
        hosted K s M pub next t l (k (heard K s t l ask rs y.1.2 y.1.1.1)) (mind s next pub y.1.1.2 L)
          (closed K s t l ask rs y.1.2 y.1.1.1) (framesOf K s t l ask rs y.1.2 y.1.1.1 :: rs) y.2 := by
  have e := under_map (K := K) (s := s) (M := M) (pub := pub) (past := rs.flatten ++ l.flatMap (·.frames))
    (fun y : _ × _ => (y.1, mind s next pub y.2 L))
    (L.foldlM (obeyAt pub (sent K s t l ask rs)) (fun _ => none, held)) (opened K s t l ask rs u) c
  refine (serve_seq M.answer (K.host (obedient s next) pub t l (.round ask) (mind s next pub held L, u, rs)) _ c).trans ?_
  rw [host_round, serve_map, bind_map_left]
  exact (congrArg (· >>= _) e).trans (bind_map_left ..)
theorem hosted_net (x : S.Ask) (k : Option (S.Ans x) → Prog (Act S) Act.Reply α) (b u rs) (c : Config S) :
    hosted K s M pub next t l (.ask (.net x) k) b u rs c = if Blind x then S.ideal (fun _ => False) none x c.shared >>= fun r =>
      hosted K s M pub next t l (k (some r.1)) b u ([] :: rs) { c with shared := r.2 } else hosted K s M pub next t l (k none) b u rs c := by
  refine (serve_seq M.answer (K.host (obedient s next) pub t l (.net x) (b, u, rs)) _ c).trans ?_
  simp only [Coordinator.host]
  split_ifs with hb
  · simp only [serve_map, serve_call, Model.answer, Option.mem_def, reduceCtorEq, false_imp_iff, implies_true, if_true, bind_map_left]
    rw [hb _ fun _ => False]; rfl
  · rfl
/-- A program of the coordinator, in both runs. -/
theorem twin_host (ev : Impartial S) (free : K.Free M s) (ht : ∃ l', t = next pub l')
    (p : Prog (Act S) Act.Reply α) (u rs) (c : Config S) (h : Quiet K s pub next (rs.flatten ++ l.flatMap (·.frames)) u c) :
    Twin (fun a b => a = ((b.1.1, mind s next pub (heldOf C b.2) t.parties.toList, maskMail pub C b.1.2.2.1,
        maskRounds pub C b.1.2.2.2), maskGame C init b.2) ∧ b.1.2.1 = mind s next pub (fun _ => none) t.parties.toList ∧
        Quiet K s pub next (b.1.2.2.2.flatten ++ l.flatMap (·.frames)) b.1.2.2.1 b.2)
      (hosted K s M pub next t (l.map (maskRecord pub C)) p (mind s next pub (heldOf C c) t.parties.toList) (maskMail pub C u)
        (maskRounds pub C rs) (maskGame C init c))
      (hosted K s M pub next t l p (mind s next pub (fun _ => none) t.parties.toList) u rs c) := by
  induction p generalizing u rs c with
  | ret a => exact .ret ⟨rfl, rfl, h⟩
  | draw p k ih => exact .draw p fun a => ih a u rs c h
  | ask x k ih =>
    cases x with
    | oracle x => exact .ask x fun y => ih y u rs c h
    | net x =>
      rw [hosted_net, hosted_net]
      split_ifs
      · exact (Twin.refl _).bind fun r r' e => e ▸ ih (some r.1) u ([] :: rs) { c with shared := r.2 }
          ⟨h.pub_eq, h.clean, h.started, h.own, h.mail, h.kept⟩
      · exact ih none u rs c h
    | round ask =>
      have fold := twin_fold (K := K) (s := s) (M := M) (pub := pub) (C := C) (init := init) (ask := sent K s t l ask rs)
        (past := rs.flatten ++ l.flatMap (·.frames))
        (past' := (maskRounds pub C rs).flatten ++ (l.map (maskRecord pub C)).flatMap (·.frames)) ev free t.parties.toList (Finset.nodup_toList _) ⟨fun _ => none, opened K s t l ask rs u, c⟩ h.clean fun d _ x hx => by
          have f := (sent_some.1 hx).2
          refine ⟨f.2.1, opened_sent hx, fun i hi hl y q => ?_⟩
          obtain ⟨f', hf, a, b⟩ := (h.started i x.1 y q).1
          obtain ⟨run, y' | y'⟩ := x
          · have := (f.2.2 y' rfl).2 f' hf (a.trans hi) (by rw [b])
            rw [b] at this; cases this
          · cases hl
      rw [hosted_round, hosted_round, sent_mask, opened_mask]
      refine fold.bind fun a b ⟨e₁, e₂, w⟩ => ?_
      subst e₁
      have := ih (heard K s t l ask rs b.1.2 b.1.1.1) _ _ _ (h.round ht w)
      dsimp only at this ⊢
      rw [e₂, heard_mask, closed_mask, framesOf_mask]
      exact this
variable (K s pub next) in
/-- What holds between sessions when nobody is corrupt. -/
def Still (l : List (Record S)) (c : Config S) : Prop :=
  (∃ u, Quiet K s pub next (l.flatMap (·.frames)) u c) ∧ ∀ r ∈ l, ∃ l', r.task = next pub l'
theorem life_succ (n : ℕ) (m held L u l) (c : Config S) :
    (K.life (obedient s next) pub (n + 1) m (mind s next pub held L) u l).serve M.answer c =
      hosted K s M pub next (next pub l) l (K.lead pub s (next pub l) m) (mind s next pub held (next pub l).parties.toList) u [] c >>=
        fun y => (K.life (obedient s next) pub n y.1.1.2 y.1.2.1 y.1.2.2.1 (⟨next pub l, y.1.2.2.2, y.1.1.1⟩ :: l)).serve M.answer y.2 :=
  serve_seq M.answer ((K.lead pub s (next pub l) m).serve (K.host (obedient s next) pub (next pub l) l)
    (mind s next pub held (next pub l).parties.toList, u, [])) _ c
theorem twin_life (ev : Impartial S) (free : K.Free M s) (out : Outward next) (n : ℕ) (m L L' u l)
    (c : Config S) (h : Quiet K s pub next (l.flatMap (·.frames)) u c) (ht : ∀ r ∈ l, ∃ l', r.task = next pub l') :
    Twin (fun a b => a = (b.1.map (maskRecord pub C), maskGame C init b.2) ∧ Still K s pub next b.1 b.2)
      ((K.life (obedient s next) pub n m (mind s next pub (heldOf C c) L) (maskMail pub C u) (l.map (maskRecord pub C))).serve
        M.answer (maskGame C init c))
      ((K.life (obedient s next) pub n m (mind s next pub (fun _ => none) L') u l).serve M.answer c) := by
  induction n generalizing m L L' u l c with
  | zero => exact .ret ⟨rfl, ⟨u, h⟩, ht⟩
  | succ n ih =>
    have e : next pub (l.map (maskRecord pub C)) = next pub l := out pub _ _ (by simp only [List.map_map, comp_def, bare_mask])
    rw [life_succ, life_succ, e]
    refine (twin_host (K := K) (s := s) (M := M) (C := C) (init := init) (l := l) ev free ⟨l, rfl⟩ (K.lead pub s (next pub l) m)
      u [] c h).bind fun a b ⟨e₁, e₂, q⟩ => ?_
    subst e₁
    dsimp only
    rw [e₂]
    exact ih _ _ _ _ (⟨next pub l, b.1.2.2.2, b.1.1.1⟩ :: l) b.2 q (List.forall_mem_cons.2 ⟨⟨l, rfl⟩, ht⟩)
/-- **The run beside `C` is the run with nobody corrupt, with the steps of `C` masked.** -/
theorem twin_play (ev : Impartial S) (free : K.Free M s) (out : Outward next) (n : ℕ) :
    Twin (fun a b => a.1 = b.1.map (maskRecord b.2.log.pub C) ∧ a.2.log = maskLog C b.2.log ∧ Still K s b.2.log.pub next b.1 b.2)
      (M.play C (K.beside (obedient s next) n)) (M.play ∅ (K.beside (obedient s next) n)) := by
  refine (Twin.refl S.setup).bind fun r r' e => ?_
  subst e
  obtain ⟨pub, st, sh⟩ := r
  have := twin_life (K := K) (s := s) (M := M) (pub := pub) (C := C) (init := st) ev free out n K.fresh [] [] (fun _ => none) []
    ⟨⟨pub, []⟩, st, sh⟩ ⟨rfl, fun i q => by simp [Log.Corrupt] at q, fun i run y ⟨o, n, q⟩ => by simp at q, nofun, nofun, nofun⟩ nofun
  have e₁ : maskGame C st (⟨⟨pub, []⟩, st, sh⟩ : Config S) = ⟨⟨pub, C.toList.map .corrupt⟩, st, sh⟩ := by
    simp [maskGame, maskLog]
  have e₂ : maskMail pub C (fun _ => none : Mail S) = fun _ => none := by funext d; simp [maskMail]
  rw [e₁, e₂] at this
  have e₃ : (fun i => if i ∈ (∅ : Finset τ.Id) then some (st i) else none) = fun _ => none := by simp
  simp only [Coordinator.beside, Finset.toList_empty, List.map_nil, e₃]
  refine this.mono fun a b ⟨x, y⟩ => ?_
  obtain ⟨u, q⟩ := y.1
  rw [q.pub_eq, x]
  exact ⟨rfl, rfl, y⟩
end Common.Threshold.Rounds
