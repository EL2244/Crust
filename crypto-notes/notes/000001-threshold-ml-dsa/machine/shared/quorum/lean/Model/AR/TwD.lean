import Model.AR.TwC
namespace E2E.AR
open Lean.Grind MM MM.Pg Fields Classical Skel E2E E2E.RO
variable {K : Kem1} {c : Cx} {s s' : RWorld K} {x y : SB K} {P Q : RProc K} {u u' : Msg} {ρ ρ' : Rec K}
attribute [local irreducible] keygen keygenShape form

theorem twCore_grow (h : Core c s x P u ρ) (e : Ext s s') (g : Grow x y) : Core c s' y P u ρ := by
  have tk : ∀ {P u ρ rid r sum rc th wd ok sd ω}, Core c s x P u ρ → Took c x P rid r sum rc th wd ok sd ω →
      Took c y P rid r sum rc th wd ok sd ω := fun h0 t => t.grow h0.pr.pk_lt h0.pr.static.sv_lt h0.pr.seeds_lt g
  induction h with
  | first st id ku hr sd fe hm sk Q hQ =>
    exact .first (twStatic_grow st e g) id (ku.grow st g) (e.rid hr) (sd.grow st.sv_lt g)
      (fe.grow (fcalls_lt (fun a b => (ku.rks a b).1) fun j a b => ku.pk_lt st j (S_others a b)) g) hm sk Q hQ
  | run h0 t hm Q hQ ih => exact .run ih (tk h0 t) hm Q hQ
  | pass h0 t hm hk hv Q hQ ih =>
    refine .pass ih (tk h0 t) hm hk ?_ Q hQ
    split
    · rename_i o; rw [if_pos o] at hv; exact ⟨e.kgs _ hv.1, hv.2⟩
    · rename_i o; rw [if_neg o] at hv; exact ⟨e.bats _ hv.1, hv.2⟩
  | seed h0 hk hc hl go e1 e2 e3 e4 Q hQ ih => exact .seed ih hk hc hl (go.grow h0.pr.pk_lt g) e1 e2 e3 e4 Q hQ
  | tz h0 hk hc hl go eo e1 e3 Q hQ ih => exact .tz ih hk hc hl (go.grow h0.pr.pk_lt g) (eo.grow h0.pr.pk_lt g) e1 (e3.grow g) Q hQ
  | tee h0 hk hc hl go eo e1 Q hQ ih => exact .tee ih hk hc hl (go.grow h0.pr.pk_lt g) (eo.grow h0.pr.pk_lt g) e1 Q hQ
  | loaded h0 hk hc hl go eo e1 Q hQ ih => exact .loaded ih hk hc hl (go.grow h0.pr.pk_lt g) (eo.grow h0.pr.pk_lt g) e1 Q hQ
  | storedK h0 hk hc hl go eo hd Q hQ ih => exact .storedK ih hk hc hl (go.grow h0.pr.pk_lt g) (eo.grow h0.pr.pk_lt g) (e.disk _ _ hd) Q hQ
  | storedR h0 t hm hk kh hd Q hQ ih => exact .storedR ih (tk h0 t) hm hk kh (e.disk _ _ hd) Q hQ
theorem twCore_setSk (h : Core c s x P u ρ) (k : Nat) : Core c s x { P with sk := k } u { ρ with P := { ρ.P with sk := k } } := by
  cases h with
  | first st id ku hr sd fe hm sk Q hQ => subst hQ; exact .first st id ku hr sd fe hm k _ rfl
  | run h0 t hm Q hQ => subst hQ; exact .run (sk := k) h0 t hm _ rfl
  | pass h0 t hm hk hv Q hQ => subst hQ; exact .pass (sk := k) h0 t hm hk hv _ rfl
  | seed h0 hk hc hl go e1 e2 e3 e4 Q hQ => subst hQ; exact .seed (sk := k) h0 hk hc hl go e1 e2 e3 e4 _ rfl
  | tz h0 hk hc hl go eo e1 e3 Q hQ => subst hQ; exact .tz (sk := k) h0 hk hc hl go eo e1 e3 _ rfl
  | tee h0 hk hc hl go eo e1 Q hQ => subst hQ; exact .tee (sk := k) h0 hk hc hl go eo e1 _ rfl
  | loaded h0 hk hc hl go eo e1 Q hQ => subst hQ; exact .loaded (sk := k) h0 hk hc hl go eo e1 _ rfl
  | storedK h0 hk hc hl go eo hd Q hQ => subst hQ; exact .storedK (sk := k) h0 hk hc hl go eo hd _ rfl
  | storedR h0 t hm hk kh hd Q hQ => subst hQ; exact .storedR (sk := k) h0 t hm hk kh hd _ rfl
theorem step_join_eq (R : Par) (ω : Om) (t : RunSt) (i : Id) (r : Reply) : (R.step ω t (.reply i r)).2.join = t.join := by
  unfold Par.step; dsimp only
  repeat' split
  all_goals first | rfl | (unfold Par.emit; dsimp only; split <;> rfl)
theorem twBefore (h : Core c s x P u ρ) (hr : 3 ≤ P.round) : ∃ P0 u0 ρ0 r sum rc, Core c s x P0 u0 ρ0 ∧ Got c x P0 r sum rc P.th ∧
    ρ0.rid = ρ.rid ∧ P0.i = P.i ∧ P0.hd = P.hd ∧ P0.name = P.name ∧ P0.p = P.p ∧ P0.sv = P.sv ∧ P0.pk = P.pk ∧ P0.rk = P.rk ∧
    P0.seeds = P.seeds ∧ P0.round + 1 = P.round ∧ P0.rc = P.rc ∧ P0.t.join P.i = P.t.join P.i := by
  cases h with
  | first st id ku hr' sd fe hm sk Q hQ => subst hQ; exact absurd hr (by dsimp only; omega)
  | run h0 t _ Q hQ | pass h0 t _ _ _ Q hQ | storedR h0 t _ _ _ _ Q hQ =>
    subst hQ; exact ⟨_, _, _, _, _, _, h0, t.got, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, (congrFun (step_join_eq ..) _).symm⟩
  | seed h0 _ _ _ go _ _ _ _ Q hQ | tz h0 _ _ _ go _ _ _ Q hQ | tee h0 _ _ _ go _ _ Q hQ | loaded h0 _ _ _ go _ _ Q hQ
  | storedK h0 _ _ _ go _ _ Q hQ => subst hQ; exact ⟨_, _, _, _, _, _, h0, go, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem isVal_iff {n : KN K} : isVal n = true ↔ ∃ v, n = .val v := by cases n <;> simp [isVal]
theorem Static.upright (st : Static c s x P) : ¬ Corrupted c.U P.p := Bool.eq_false_iff.1 st.slot.2
theorem key_places {R : Par} {i j : Id} (h : j ∈ keyPlaces R i) : j ∈ R.places := by
  unfold keyPlaces at h; split at h
  · cases h
  · exact List.mem_append_left _ (List.mem_filter.1 h).1
  · split at h
    · exact List.mem_append_right _ h
    · exact (List.mem_filter.1 h).1
/-- An honest place of the run is a party that is not corrupted. -/
theorem Static.far_stands (st : Static c s x P) {j : Id} (hj : j ∈ (c.U.par P.hd).places) (o : (c.U.par P.hd).C j = false) :
    ¬ Corrupted c.U (partyAt P.hd j) := fun f => by
  have lt : (partyAt P.hd j).2.val < (c.U.com (partyAt P.hd j).1).N := by
    have old : j ∈ P.hd.S.map oldId → (partyAt P.hd j).2.val < (c.U.com (partyAt P.hd j).1).N := fun m => by
      obtain ⟨a, ma, rfl⟩ := List.mem_map.1 m
      rw [show partyAt P.hd (oldId a) = (P.hd.desc, a) from dif_pos a.isLt]; exact st.admit.2.1 a ma
    by_cases k : P.hd.kind = .reshare
    · rcases List.mem_append.1 hj with m | m
      · exact old (by rw [← W_all (hd := P.hd) (by rw [k]; decide)]; exact m)
      · rw [show (c.U.par P.hd).N = (c.U.com P.hd.newDesc).parties.map newId from if_pos k] at m
        obtain ⟨a, ma, rfl⟩ := List.mem_map.1 m
        have : partyAt P.hd (newId a) = (P.hd.newDesc, a) := by
          unfold partyAt newId; rw [dif_neg (by simp)]; simp
        rw [this]; exact of_decide_eq_true (List.mem_filter.1 ma).2
    · exact old (places_old' c.U k ▸ hj)
  rw [C_eq, Cmt.bad, decide_eq_true lt, show (c.U.com _).cor _ = true from f] at o; cases o
/-- The own ciphertext for an honest place is shut. -/
theorem Static.outCold (st : Static c s x P) (so : Sound x) (ft : ∀ q ∈ x.2.L.n.corrupted, Corrupted c.U q) {e} (he : e ∈ P.cts)
    (o : (c.U.par P.hd).C e.1 = false) : ColdB x (x.1.name e.2.2) ∧
      look x.1.encs ((x.1.name P.sv, P.hd, P.name), P.i, e.1, .inl (partyAt P.hd e.1)) = some (e.2.1, x.1.name e.2.2) := by
  obtain ⟨_, _, _, _, _, _, sv, _, _, a7⟩ := st.draw
  obtain ⟨_, tg, b2, _, b3⟩ := a7 e he
  cases b3.resolve_right fun q => by rw [o] at q; cases q.1
  refine ⟨so.coldB b2 (fun q => st.far_stands (key_places (st.cts_places ▸ List.mem_map_of_mem he)) o (ft _ q)) fun q => ?_, b2⟩
  dsimp only at q; rw [sv] at q; exact st.upright (ft _ q)
theorem KeysUp.cold {ns cts rc rid th pk rk} (h : KeysUp c x P ns cts rc rid th pk rk) (st : Static c s x P) (so : Sound x)
    (ft : ∀ q ∈ x.2.L.n.corrupted, Corrupted c.U q) {j : Id} (hj : j ∈ keyPlaces (c.U.par P.hd) P.i) (o : (c.U.par P.hd).C j = false) :
    Cold x (x.1.name (pk j)) := by
  rw [← st.cts_places] at hj
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hj
  obtain ⟨tk, _, a⟩ := h.new
  obtain ⟨_, n, _, pn⟩ := a e he
  exact (pn.cold (.inl (st.outCold so ft he o).1)).2
theorem isPair_iff {n : KN K} : isPair n = true ↔ ∃ a b i j cx l r, n = .pair a b i j cx l r := by
  cases n <;> first | exact ⟨fun _ => ⟨_, _, _, _, _, _, _, rfl⟩, fun _ => rfl⟩ | exact ⟨nofun, fun ⟨_, _, _, _, _, _, _, h⟩ => nomatch h⟩
theorem KeyAt.shape {h b} (k : KeyAt x h b) : h < x.1.names.length ∧ (isVal (x.1.name h) = true ∨ isPair (x.1.name h) = true) :=
  ⟨k.1, k.2.2.imp_right isPair_iff.2⟩
theorem KeysUp.keyAt {ns cts rc rid th pk rk} (h : KeysUp c x P ns cts rc rid th pk rk) (st : Static c s x P) (so : Sound x)
    (ft : ∀ q ∈ x.2.L.n.corrupted, Corrupted c.U q) {j : Id} (hj : j ∈ keyPlaces (c.U.par P.hd) P.i) : KeyAt x (pk j) ((c.U.par P.hd).C j) := by
  have cd := h.cold st so ft hj
  rw [← st.cts_places] at hj
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hj
  obtain ⟨tk, _, a⟩ := h.new
  obtain ⟨a1, n, _, pn⟩ := a e he
  refine ⟨a1, fun v => ?_, pn.shape.imp_right isPair_iff.1⟩
  cases o : (c.U.par P.hd).C e.1
  · rw [(cd o).sec.1] at v; cases v
  · rfl
theorem old_case (st : Static c s x P) {j : Id} (hj : j ∈ others c.U P) (hk : j ∉ keyPlaces (c.U.par P.hd) P.i) :
    Old P ∧ P.p.1 = P.hd.desc ∧ oldId P.p.2 = P.i ∧ ∃ j0 : Fin 128, j = oldId j0 ∧ j0.val < (c.U.com P.p.1).N ∧ j0 ≠ P.p.2 ∧
      (c.U.par P.hd).C j = (c.U.com P.p.1).bad j0 := by
  have hj' := List.mem_filter.1 hj
  have a : P.hd.kind ≠ .keygen ∧ P.i ∈ P.hd.S.map oldId ∧ j ∈ P.hd.S.map oldId := by
    have pl := st.place
    unfold keyPlaces at hk
    cases k : P.hd.kind
    · have k' : (c.U.par P.hd).kind = .keygen := k
      rw [k'] at hk
      have := hj'.1; unfold Par.places at this; rw [st.ok.N_nil (by rw [k']; decide) (fun p => by have := p.1; rw [k'] at this; cases this), List.append_nil] at this
      exact absurd (List.mem_filter.2 ⟨this, hj'.2⟩) hk
    · have := hj'.1; rw [places_old' c.U (by rw [k]; decide)] at this pl
      exact ⟨by decide, pl, this⟩
    · have k' : (c.U.par P.hd).kind = .reshare := k
      rw [k'] at hk; dsimp only at hk
      split at hk
      · rename_i o
        have w : (c.U.par P.hd).S = P.hd.S.map oldId := congrArg (List.map oldId) (W_all (by rw [k]; decide))
        exact ⟨by decide, w ▸ o, w ▸ (List.mem_append.1 hj'.1).resolve_right hk⟩
      · exact absurd hj hk
  have il : P.i.val < 128 := by obtain ⟨i0, _, e⟩ := List.mem_map.1 a.2.1; rw [← e]; exact i0.isLt
  have pp : P.p = (P.hd.desc, ⟨P.i.val, il⟩) := by rw [st.party]; unfold partyAt; rw [dif_pos il]
  obtain ⟨j0, h0, rfl⟩ := List.mem_map.1 a.2.2
  refine ⟨⟨a.1, il⟩, by rw [pp], by rw [pp]; rfl, j0, rfl, by rw [pp]; exact st.admit.2.1 j0 h0, fun e => ?_, ?_⟩
  · have : oldId j0 = P.i := by rw [e, pp]; rfl
    simpa [this] using hj'.2
  · rw [pp]; exact dif_pos j0.isLt
theorem Pr.keyAt (h : Pr c s x P u ρ) (B : Base c s x) {j : Id} (hj : j ∈ AR.others c.U P) : KeyAt x (P.pk j) ((c.U.par P.hd).C j) := by
  by_cases k : j ∈ keyPlaces (c.U.par P.hd) P.i
  · obtain ⟨P0, ns, cts, th0, a, b, _, e, _⟩ := h.root
    rw [e.2.1, e.2.2.2.1] at k; rw [e.2.1]; exact b.keyAt a B.sound B.felt k
  · obtain ⟨o, _, _, j0, rfl, a, b, e⟩ := old_case h.static hj k
    obtain ⟨d, d1, _, _, _, _, d5⟩ := (twIte.1 h.static.load).1 o
    rw [d5 _ k, e]; exact B.keys _ h.static.upright d d1 j0 a b
theorem Pr.cold (h : Pr c s x P u ρ) (B : Base c s x) {j : Id} (hj : j ∈ AR.others c.U P) (o : (c.U.par P.hd).C j = false) :
    Cold x (x.1.name (P.pk j)) := by
  by_cases k : j ∈ keyPlaces (c.U.par P.hd) P.i
  · obtain ⟨P0, ns, cts, th0, a, b, _, e, _⟩ := h.root
    rw [e.2.1, e.2.2.2.1] at k; rw [e.2.1] at o; exact b.cold a B.sound B.felt k o
  · obtain ⟨q, _, _, j0, rfl, a, b, e⟩ := old_case h.static hj k
    obtain ⟨d, d1, _, _, _, _, d5⟩ := (twIte.1 h.static.load).1 q
    rw [d5 _ k]; exact B.cold _ h.static.upright d d1 j0 a b (e ▸ o)
theorem Pr.hrid (h : Pr c s x P u ρ) : ∃ (ns : Id → Y) (th₁ : Y), Hs x (.rid P.hd P.name ((c.U.par P.hd).places.map ns)) ρ.rid ∧
    ns P.i = P.nonce ∧ (∀ j ∈ (c.U.par P.hd).places, ns j ∈ x.1.seen) ∧
    Hs x (.first ρ.rid ((c.U.par P.hd).places.map ns) P.rc) th₁ ∧ Seeds c x P th₁ P.seeds ∧ (csOf P = [] → P.th = th₁) := by
  obtain ⟨P0, ns, cts, th0, _, b, d, e, q⟩ := h.root
  refine ⟨ns, th0, ?_⟩
  unfold Seeds at d ⊢
  rw [e.2.1, e.2.2.1, e.2.2.2.1, e.2.2.2.2.1, e.2.2.2.2.2.2.1]
  exact ⟨b.hrid, b.own, b.seen, b.hth, d, q⟩
theorem Pr.rk (h : Pr c s x P u ρ) : P.rk.map (·.1) = partners (c.U.par P.hd) P.i ∧
    ∀ e ∈ P.rk, e.2 < x.1.names.length ∧ DerN x (x.1.name (P.pk e.1)) (.run ρ.rid (lo P.i e.1) (hi P.i e.1)) (x.1.name e.2) := by
  obtain ⟨P0, ns, cts, th0, _, b, d, e, q⟩ := h.root
  rw [e.2.1, e.2.2.2.1]; exact ⟨b.rk_places, b.rks⟩
theorem twSays (B : Base c s x) (h : Core c s x P u ρ) : Says c s x P u ρ :=
  have p := h.pr
  ⟨p.static, p.entry, ⟨p.rid.1, p.rid.2, p.hrid⟩, p.round, p.chain, p.fresh, fun _ hj => p.keyAt B hj, p.rk, p.ent, p.join, p.tl,
    fun _ hj o => p.cold B hj o⟩
theorem Shape.sort (h : Shape c P u ρ) (h' : Shape c Q u' ρ') (e : P.hd = Q.hd) (r : P.round = Q.round) : ρ.x = none ↔ ρ'.x = none := by
  have l := last_mid (c.U.par Q.hd)
  unfold Shape at h h'; rw [e, r] at h
  rcases h with a | a | a <;> rcases h' with b | b | b <;>
    first | exact ⟨fun _ => b.2.1, fun _ => a.2.1⟩ | exact ⟨fun q => absurd q a.2.2.1, fun q => absurd q b.2.2.1⟩ | omega
theorem twSame (so : Sound x) (h : Core c s x P u ρ) (h' : Core c s x Q u' ρ') (et : P.th = Q.th) :
    ρ.rid = ρ'.rid ∧ P.hd = Q.hd ∧ P.name = Q.name ∧ P.round = Q.round ∧ csOf P = csOf Q := by
  have p := h.pr; have q := h'.pr
  obtain ⟨ns, t1, a1, _, _, a4, _, a5⟩ := p.hrid; obtain ⟨ns', t2, b1, _, _, b4, _, b5⟩ := q.hrid
  have iv : ∀ {P : RProc K} {u ρ}, Pr c s x P u ρ → csOf P ≠ [] → ∃ t a, Hs x (.view t a) P.th := fun p e => by
    have := p.chain e; split at this <;> exact this.isView
  have k : ρ.rid = ρ'.rid ∧ (csOf P).length = (csOf Q).length ∧ ((ρ.x = none ↔ ρ'.x = none) → csOf P = csOf Q) := by
    by_cases e : csOf P = [] <;> by_cases e' : csOf Q = []
    · rw [← a5 e, et] at a4; rw [← b5 e'] at b4
      exact ⟨(PCall.first.inj (a4.inj so b4)).1, by rw [e, e'], fun _ => e.trans e'.symm⟩
    · obtain ⟨_, _, g⟩ := iv q e'; rw [← a5 e, et] at a4; cases a4.inj so g
    · obtain ⟨_, _, g⟩ := iv p e; rw [← b5 e', ← et] at b4; cases b4.inj so g
    · have c1 := p.chain e; have c2 := q.chain e'; rw [← et] at c2
      by_cases o : ρ.x = none <;> by_cases o' : ρ'.x = none
      · rw [if_pos o] at c1; rw [if_pos o'] at c2; have := c1.inj so c2; exact ⟨this.1, by rw [this.2.2], fun _ => this.2.2⟩
      · rw [if_pos o] at c1; rw [if_neg o'] at c2; have := c1.mix so c2; exact ⟨this.1, this.2.2, fun i => absurd (i.1 o) o'⟩
      · rw [if_neg o] at c1; rw [if_pos o'] at c2; have := c2.mix so c1; exact ⟨this.1.symm, this.2.2.symm, fun i => absurd (i.2 o') o⟩
      · rw [if_neg o] at c1; rw [if_neg o'] at c2; have := c1.inj so c2; exact ⟨this.1, by rw [this.2.2], fun _ => this.2.2⟩
  have := PCall.rid.inj (a1.inj so (k.1 ▸ b1))
  have r : P.round = Q.round := by rw [p.round, q.round, k.2.1]
  exact ⟨k.1, this.1, this.2.1, r, k.2.2 (p.shape.sort q.shape this.1 r)⟩
theorem twRid (so : Sound x) (h : Core c s x P u ρ) (h' : Core c s x Q u' ρ') (e : ρ.rid = ρ'.rid) :
    P.hd = Q.hd ∧ P.name = Q.name ∧ (P.i = Q.i → P.nonce = Q.nonce ∧ P.p = Q.p) := by
  obtain ⟨ns, _, a1, a2, _⟩ := h.pr.hrid; obtain ⟨ns', _, b1, b2, _⟩ := h'.pr.hrid
  obtain ⟨e1, e2, e3⟩ := PCall.rid.inj (a1.inj so (e ▸ b1))
  refine ⟨e1, e2, fun ei => ⟨?_, by rw [h.pr.static.party, h'.pr.static.party, e1, ei]⟩⟩
  rw [← e1] at e3
  rw [← a2, ← b2, ← ei]; exact List.map_inj_left.1 e3 _ h.pr.static.place
theorem zip_fn {α β : Type} {p : α → β → Prop} (fn : ∀ a b b', p a b → p a b' → b = b') : ∀ {l : List α} {r r' : List β},
    r.length = l.length → r'.length = l.length → (∀ e ∈ l.zip r, p e.1 e.2) → (∀ e ∈ l.zip r', p e.1 e.2) → r = r'
  | [], [], [], _, _, _, _ => rfl
  | a :: l, b :: r, b' :: r', h1, h2, h3, h4 => by
    rw [fn a b b' (h3 (a, b) List.mem_cons_self) (h4 (a, b') List.mem_cons_self),
      zip_fn fn (l := l) (r := r) (r' := r') (by simpa using h1) (by simpa using h2) (fun e he => h3 e (List.mem_cons_of_mem _ he))
        fun e he => h4 e (List.mem_cons_of_mem _ he)]
  | [], _ :: _, _, h, _, _, _ => nomatch h
  | [], [], _ :: _, _, h, _, _ => nomatch h
  | _ :: _, [], _, h, _, _, _ => nomatch h
  | _ :: _, _ :: _, [], _, h, _, _ => nomatch h
theorem Twin.eqs {b : ISt K} (t : Twin c.U b P Q) : Q.hd = P.hd ∧ Q.i = P.i ∧ Q.th = P.th ∧ others c.U Q = others c.U P := by
  have := t.rest
  have a : Q.hd = P.hd := by rw [this]
  have b : Q.i = P.i := by rw [this]
  exact ⟨a, b, by rw [this], by unfold others; rw [a, b]⟩
theorem Twin.more {b : ISt K} (t : Twin c.U b P Q) : Q.round = P.round ∧ Q.cs = P.cs ∧ Q.t = P.t ∧ Q.name = P.name ∧ Q.p = P.p := by
  have := t.rest
  exact ⟨by rw [this], by rw [this], by rw [this], by rw [this], by rw [this]⟩
theorem twSealedSame {th w G k k'} (h : SealedAt x P th w G k) (h' : SealedAt x Q th w G k') (ei : Q.i = P.i)
    (e : ∀ j ∈ G, x.1.name (P.pk j) = x.1.name (Q.pk j)) : x.1.name k = x.1.name k' := by
  obtain ⟨r, r1, r2, r3⟩ := h.name; obtain ⟨r', q1, q2, q3⟩ := h'.name
  rw [ei] at q2 q3
  have : r = r' := zip_fn (p := fun j e => CompN x th P.i w (j, x.1.name (P.pk j)) e) (fun _ _ _ => CompN.fn) r1 q1 r2
    fun a ha => e _ (List.of_mem_zip ha).1 ▸ q2 a ha
  rw [r3, q3, this]
theorem Twin.sk (t : Twin c.U x.1 P Q) (h : Sealed c.U x P) (h' : Sealed c.U x Q) : x.1.name P.sk = x.1.name Q.sk := by
  unfold Sealed at h'; rw [t.eqs.1, t.eqs.2.1, t.eqs.2.2.1, t.more.1] at h'
  exact twSealedSame h h' t.eqs.2.1 fun j hj => t.pk j (peers_others hj)
theorem Twin.tags {b : ISt K} (t : Twin c.U b P Q) {th tl v tg tg'} (hl : ∀ e ∈ tl, e.2 ∈ others c.U P) (h : TagsOf c.U b P th tl v tg)
    (h' : TagsOf c.U b Q th tl v tg') : tg = tg' :=
  zip_fn (p := fun (e : Tn × Id) g => ∃ z, valAt b (b.name (P.pk e.2)) (.echo e.1 P.i e.2 th (tval (P.at c.U).f e.1 v e.2)) = some z ∧
      g = (e.2, z.take 32))
    (fun _ _ _ ⟨z, a, e⟩ ⟨z', a', e'⟩ => by rw [e, e', Option.some.inj (a.symm.trans a')]) h.1 h'.1 h.2
    fun e he => by
      have := h'.2 e he
      rwa [← t.pk _ (hl _ (List.of_mem_zip he).1), t.eqs.2.1, show (Q.at c.U).f = (P.at c.U).f by unfold RProc.at; rw [t.eqs.1]] at this

end E2E.AR
