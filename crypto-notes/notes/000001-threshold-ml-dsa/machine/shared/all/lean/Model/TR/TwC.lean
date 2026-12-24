import Model.TR.TwB
namespace E2E.TR
set_option linter.unusedSectionVars false
open Lean.Grind MM MM.Pg Fields Classical Skel E2E E2E.RO
open MM.Share (groups)
variable {K : Kem1} [Tb K] {c : Cx} {s s' : RWorld K} {x y : SB K} {P Q : RProc K} {u : Msg} {ρ : Rec K}
attribute [local irreducible] keygen keygenShape form

theorem peers_of {U : Setup} {r : Nat} {j : Id} (h : ¬ (P.hd.kind = .reshare ∧ r = 7))
    (h' : ¬ (P.hd.kind = .batch ∧ (U.par P.hd).k + 8 < r)) (hj : j ∈ others U P) : j ∈ peers U P.hd P.i r :=
  peers_eq h h' ▸ hj
theorem Pr.step (h : Pr c s x P u ρ) {r : RReply} {sum rc th wd ok sd ω} (g : Took c x P ρ.rid r sum rc th wd ok sd ω)
    (hq : (stepOf c P ω (inner P r rc wd ok)).1 ≠ .quiet) (hq' : ∀ j, (stepOf c P ω (inner P r rc wd ok)).1 ≠ .complaint j) :
    ∃ J, P.t.join P.i = some J ∧ J.link = (fun _ => true) ∧ J.key = P.share ∧
      Fetched x.1 ρ.rid (fcalls (c.U.par P.hd) P.i P.pk P.rk) J.known ∧ (P.t.tr P.i).length < (c.U.par P.hd).stop P.i ∧
      (c.U.par P.hd).Form P.i (P.t.tr P.i).length (inner P r rc wd ok) ∧
      stepOf c P ω (inner P r rc wd ok) = (alone (c.U.par P.hd) P.i).emit ω P.t J P.i (P.t.tr P.i ++ [inner P r rc wd ok]) ∧
      Chain x c.U ρ.rid P.hd ((P.t.tr P.i).map (·.com) ++ [{ (inner P r rc wd ok).com with
        aux := if (P.t.tr P.i).length = 0 then [P.rc, rc] else [rc] }]) th := by
  obtain ⟨J, a1, _, a3, a4, a6⟩ := step_alone_inv ω P.t _ hq hq'
  obtain ⟨J', b1, b2, b3, b4, _⟩ := h.join
  cases a1.symm.trans b1
  refine ⟨J, a1, b2, b3, b4, a3, (verdict_ok a4).1, a6, ?_⟩
  have l : (csOf P).length = (P.t.tr P.i).length := by rw [csOf_none g.pre, List.length_map]
  have := h.next (h.pre_le g.pre).1 g.got (a := { (inner P r rc wd ok).com with
    aux := if (P.t.tr P.i).length = 0 then [P.rc, rc] else [rc] }) (by rw [l]; exact g.word.2.aux _) g.word.1 (by rw [l]; rfl)
  rwa [csOf_none g.pre] at this
theorem inner_aux {r : RReply} {rc wd ok} (h : ¬ (P.hd.kind = .reshare ∧ (P.t.tr P.i).length = 4)) : ({ (inner P r rc wd ok).com with
    aux := if (P.t.tr P.i).length = 0 then [P.rc, rc] else [rc] } : Common) = (inner P r rc wd ok).com := by
  unfold inner innerCom; dsimp only; rw [if_neg h]
theorem Pr.dith (h : Pr c s x P u ρ) {r : RReply} {sum rc th wd ok sd ω} (g : Took c x P ρ.rid r sum rc th wd ok sd ω)
    (f : (c.U.par P.hd).Form P.i (P.t.tr P.i).length (inner P r rc wd ok)) (k : P.hd.kind = .batch) {Q : RProc K} (e1 : Q.seeds = P.seeds)
    (e2 : Q.i = P.i) (e3 : Q.t.tr P.i = P.t.tr P.i ++ [inner P r rc wd ok]) : Dithers x.1 Q ρ.rid (saltOf Q) ω := by
  have d := g.drawn
  unfold Drawn at d; rw [if_neg fun a => by rw [k] at a; cases a.1] at d
  have cg : ∀ b, Dithers x.1 P ρ.rid b ω → Dithers x.1 Q ρ.rid b ω := fun b a => by unfold Dithers at a ⊢; rw [e1, e2]; exact a
  by_cases e : P.t.tr P.i = []
  · have w1 := g.word.1
    obtain ⟨b0, w⟩ := (form_shape f k).1 (by rw [e]; rfl)
    rw [e] at d
    have sq : ∀ b, wd = .salt b → saltOf Q = b := fun b q => by unfold saltOf; rw [e2, e3, e]; simp [inner, innerCom, q]
    cases wd with
    | salt b =>
      have : r.x.com.word = .salt b := w1.symm
      rw [this] at d; have d2 := d.2; dsimp only at d2; rw [if_pos ⟨k, rfl⟩] at d2
      rw [sq b rfl]; exact cg b d2
    | _ => cases w
  · obtain ⟨_, _, _, _, _, j⟩ := h.join
    have d1 := (j g.pre).2 k e
    have ω1 : ω = P.ω := by
      have d2 := d.2
      have : (P.t.tr P.i).length ≠ 0 := fun z => e (List.eq_nil_of_length_eq_zero z)
      cases q : r.x.com.word <;> rw [q] at d2 <;> first | exact d2 | (dsimp only at d2; rwa [if_neg fun a => this a.2] at d2)
    have : saltOf Q = saltOf P := by
      unfold saltOf; rw [e2, e3]; cases q : P.t.tr P.i with
      | nil => exact absurd q e
      | cons => rfl
    rw [this]; exact cg _ (ω1 ▸ d1)
theorem Pr.post (h : Pr c s x P u ρ) {cs cm th v sk u' x' nm} (hc : P.cs = some cs) (hk : P.hd.kind ≠ .reshare)
    (hl : cs.length + 3 ≤ lastRound (c.U.par P.hd)) (ch : Chain x c.U ρ.rid P.hd (cs ++ [cm]) th) (hu : u'.ent = v) :
    Pr c s x (TR.next P (cs ++ [cm]) th v sk) u' { P := eraseP (TR.next P (cs ++ [cm]) th v sk), rid := ρ.rid, x := some x', tl := toG c.U P nm } := by
  have cq : csOf (TR.next P (cs ++ [cm]) th v sk) = cs ++ [cm] := rfl
  have ne : csOf (TR.next P (cs ++ [cm]) th v sk) ≠ [] := by rw [cq]; simp
  obtain ⟨P0, ns, cts, th0, r1, r2, r3, r4, _⟩ := h.root
  obtain ⟨J, a1, a2, a3, a4, _⟩ := h.join
  have rd := h.round; rw [csOf_some hc] at rd
  have pl := h.post_le hc (by omega)
  have st : (c.U.par P.hd).stop P.i ≤ cs.length := by
    rcases h.shape with a | a | a
    · rw [hc] at a; cases a.2.2.1
    · have := (a.2.2.2.2.1 (by rw [hc]; nofun)).2; rwa [csOf_some hc] at this
    · omega
  refine ⟨⟨P0, ns, cts, th0, r1, r2, r3, r4, fun e => absurd e ne⟩, h.rid, rfl, by rw [cq]; simp; show P.round + 1 = _; omega,
    fun _ => by rw [if_neg nofun]; exact ch, h.fresh, fun _ _ => hu, ⟨J, a1, a2, a3, a4, fun e => nomatch e⟩, fun e he => ?_,
    .inr (.inl ⟨by show 3 ≤ P.round + 1; omega, by show P.round + 1 ≤ lastRound (c.U.par P.hd); omega, nofun, pl.2,
      fun _ => ⟨hk, by rw [cq]; simp; exact Nat.le_succ_of_le st⟩, fun e => nomatch e⟩),
    fun _ => h.keep.1 (by rw [hc]; nofun), fun e => nomatch e⟩
  exact toG_peers (P := P) hk nm e he
theorem echo_word {a : At} {t nm sent len r e} (h : a.echo t nm sent len (· = .none) r = .ok e) :
    r.com.word = .none ∧ r.com.sum.Len (0, 0) ∧ e = r.com.ents := by
  unfold At.echo At.judge at h
  split at h
  · cases h
  rename_i q; have q := Classical.not_not.1 q
  split at h
  · cases h
  split at h
  · cases h; exact ⟨q.2.1, q.1, rfl⟩
  · cases h
theorem spread_word {a : At} {t nm sent r e} (h : a.spread t nm sent r = .ok e) : r.com.word = .none ∧ r.com.sum.Len (0, 0) := by
  unfold At.spread At.judge at h; dsimp only at h
  split at h
  · cases h
  rename_i q; have q := Classical.not_not.1 q
  exact ⟨q.2.1, q.1⟩
theorem wordAt_none {U rid} {hd : Head} {n} {a : Common} (h : a.word = .none) (h1 : n ≠ 1) (h2 : n ≠ 23) : WordAt x U rid hd n a := by
  unfold WordAt; rw [if_neg fun e => h1 e.2, if_neg fun e => h2 e.2, h]; rfl
theorem outer_none {a : Common} (h : a.word = .none) : (outer a).word = .none := by unfold outer; rw [h]
theorem Core.pr (h : Core c s x P u ρ) : Pr c s x P u ρ := by
  induction h with
  | @first P ns cts rc rid th pk rk seeds kn m st id ku hr sd fe hm sk Q hQ =>
    obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12⟩ := id
    rw [i2, step_join st.place] at hm hQ
    obtain ⟨e1, _, e3⟩ := emit_msg hm
    rw [e3] at hQ
    have cs : csOf Q = [] := by subst hQ; unfold csOf; simp [i4, tw_upd]
    have tr : Q.t.tr Q.i = [] := by subst hQ; exact tw_upd ..
    subst hQ
    refine ⟨⟨P, ns, cts, th, st, ku, sd, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, fun _ => rfl⟩, ⟨rfl, hr⟩, rfl, by rw [cs]; rfl,
      fun n => absurd cs n, ⟨i12, rfl, i9.1, i10, i11⟩, fun n => absurd i4 n, ⟨_, tw_upd .., rfl, rfl, fe, fun _ => ⟨?_, fun _ n => absurd tr n⟩⟩,
      fun _ a => (nomatch a), .inl ⟨rfl, rfl, i4, tr, rfl, rfl, i8⟩, fun n => absurd i4 n, fun _ => by rw [tr]; exact Nat.zero_le _⟩
    simpa [tw_upd] using e1
  | @run P m₀ ρ₀ r sum rc th wd ok sd ω m sk _ g hm Q hQ ih =>
    have hc := g.pre
    obtain ⟨J, a1, a2, a3, af, a4, fm, a5, a6⟩ := ih.step g (by rw [hm]; nofun) (by rw [hm]; nofun)
    rw [a5] at hm hQ
    obtain ⟨e1, e2, e3⟩ := emit_msg hm
    rw [e3] at hQ
    have tr : Q.t.tr P.i = P.t.tr P.i ++ [inner P r rc wd ok] := by subst hQ; exact tw_upd ..
    have cs : csOf Q = (P.t.tr P.i ++ [inner P r rc wd ok]).map (·.com) := by rw [← tr]; subst hQ; exact csOf_none hc
    have ne : csOf Q ≠ [] := by rw [cs]; simp
    have l : (csOf Q).length = (P.t.tr P.i).length + 1 := by rw [cs]; simp
    simp only [List.length_append, List.length_singleton] at e2
    have lt : (P.t.tr P.i).length + 1 < (c.U.par P.hd).stop P.i ∨ ¬ (c.U.par P.hd).keeps P.i :=
      byContradiction fun q => e2 ⟨by omega, byContradiction fun k => q (.inr k)⟩
    have lr : (P.t.tr P.i).length + 3 ≤ lastRound (c.U.par P.hd) := by
      cases k : P.hd.kind
      · rw [tw_stop_keygen (R := c.U.par P.hd) k] at a4; rw [last_kg (R := c.U.par P.hd) k]; omega
      · have := tw_stop_ba (R := c.U.par P.hd) k P.i; rw [last_ba (R := c.U.par P.hd) k]; omega
      · have st := tw_stop_reshare (R := c.U.par P.hd) k P.i
        rw [last_rs (R := c.U.par P.hd) k]
        by_cases o : P.i ∈ (c.U.par P.hd).S
        · rw [if_pos o] at st; omega
        · rw [if_neg o] at st; have := lt.resolve_right fun q => q ((keeps_rs (R := c.U.par P.hd) k _).2 o); omega
    have lb : P.hd.kind = .batch → (P.t.tr P.i).length + 1 ≤ (c.U.par P.hd).k + 6 := fun k => by
      have b := tw_stop_ba (R := c.U.par P.hd) k P.i
      rcases lt with q | q
      · omega
      · have := b.2.1 q; omega
    rw [inner_aux fun a => by rw [last_rs (R := c.U.par P.hd) a.1] at lr; omega] at a6
    obtain ⟨P0, ns, cts, th0, r1, r2, r3, r4, _⟩ := ih.root
    have rd := ih.round
    rw [csOf_none hc, List.length_map] at rd
    have dq := fun k => ih.dith g fm k (Q := Q) (by rw [hQ]) (by rw [hQ]) tr
    have tr' := tr
    subst hQ
    refine ⟨⟨P0, ns, cts, th0, r1, r2, r3, r4, fun e => absurd e ne⟩, ih.rid, rfl, by rw [l]; show P.round + 1 = _; omega,
      fun _ => by rw [if_neg nofun, cs, List.map_append]; exact a6, ih.fresh, fun n => absurd hc n,
      ⟨J, a1, a2, a3, af, fun _ => ⟨by rw [e1, a3]; exact congrArg _ tr'.symm, fun k _ => dq k⟩⟩, fun e he => ?_,
      .inr (.inl ⟨by show 3 ≤ P.round + 1; omega, by show P.round + 1 ≤ lastRound (c.U.par P.hd); omega, nofun, (ih.pre_le hc).2,
        fun n => absurd hc n, fun _ => by rw [tr']; simpa using lt⟩), fun n => absurd hc n, fun _ => by rw [tr', List.length_append]; exact a4⟩
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 he
    exact peers_of (P := P) (r := P.round + 1) (fun a => by have a2 := a.2; rw [last_rs (R := c.U.par P.hd) a.1] at lr; omega)
      (fun a => by have := lb a.1; have := a.2; omega) (newTags_others c.U P _ _ g hg)
  | @pass P m₀ ρ₀ r sum rc th wd ok sd ω o cs fst sk v _ g hm hk hv Q hQ ih =>
    have hc := g.pre
    obtain ⟨J, a1, a2, a3, af, a4, _, a5, a6⟩ := ih.step g (by rw [hm]; nofun) (by rw [hm]; nofun)
    rw [a5] at hm hQ
    obtain ⟨e1, e2, kp, _, _, e3⟩ := emit_pass hm
    rw [e3] at hQ
    rw [inner_aux fun a => hk a.1] at a6
    have cq : csOf Q = cs := by subst hQ; rfl
    have l : cs.length = (P.t.tr P.i).length + 1 := by rw [e1]; simp
    have ne : csOf Q ≠ [] := by rw [cq]; exact fun z => by rw [z] at l; cases l
    have l2 : cs.length = (c.U.par P.hd).stop P.i := by rw [← e2, e1, List.length_map]
    have l16 : cs.length + 2 ≤ lastRound (c.U.par P.hd) ∧ (P.hd.kind = .keygen → cs.length = 22) := by
      cases k : P.hd.kind
      · rw [l2, tw_stop_keygen (R := c.U.par P.hd) k, last_kg (R := c.U.par P.hd) k]; simp
      · have := tw_stop_ba (R := c.U.par P.hd) k P.i; rw [l2, last_ba (R := c.U.par P.hd) k]; exact ⟨by omega, nofun⟩
      · exact absurd k hk
    obtain ⟨P0, ns, cts, th0, r1, r2, r3, r4, _⟩ := ih.root
    have rd := ih.round
    rw [csOf_none hc, List.length_map] at rd
    subst hQ
    refine ⟨⟨P0, ns, cts, th0, r1, r2, r3, r4, fun e => absurd e ne⟩, ih.rid, rfl, by rw [cq]; show P.round + 1 = _; omega,
      fun _ => by rw [if_neg nofun, cq, e1, List.map_append]; exact a6, ih.fresh, fun _ n => ?_,
      ⟨J, a1, a2, a3, af, fun e => nomatch e⟩, fun e he => ?_,
      .inr (.inl ⟨by show 3 ≤ P.round + 1; omega, by show P.round + 1 ≤ lastRound (c.U.par P.hd); omega, nofun, (ih.pre_le hc).2,
        fun _ => ⟨hk, by rw [cq]; exact Nat.le_of_eq l2.symm⟩, fun e => nomatch e⟩), fun _ => kp, fun e => nomatch e⟩
    · have : P.hd.kind ≠ .keygen := fun k => n.elim (fun a => a (cq ▸ l16.2 k)) fun a => a k
      rw [if_neg this]; rfl
    · dsimp only at he
      split at he
      · cases he
      · exact toG_peers (P := P) hk _ e he
  | @seed P m₀ ρ₀ r sum rc th cs sk cm _ hk hc hl g e1 _ e3 _ Q hQ ih =>
    have ch := ih.next (ih.post_le hc (by rw [last_kg (R := c.U.par P.hd) hk, hl]; decide)).1 g (a := cm) (wordAt_none e3 (by rw [csOf_some hc]; omega)
      (by rw [csOf_some hc]; omega)) (by rw [outer_none e3, ← e3, e1]) (by rw [csOf_some hc, hl, e1]; rfl)
    rw [csOf_some hc] at ch
    subst hQ; exact ih.post hc (by rw [hk]; decide) (by rw [last_kg (R := c.U.par P.hd) hk, hl]; decide) ch rfl
  | @tz P m₀ ρ₀ r sum rc th cs sk ok e V cm _ hk hc hl g eo e1 e3 Q hQ ih =>
    have ch := ih.next (ih.post_le hc (by rw [last_kg (R := c.U.par P.hd) hk, hl]; decide)).1 g (a := cm) (by rw [csOf_some hc, hl]; exact e3)
      (by rw [(echo_word eo.2.2).1, e1]; rfl) (by rw [csOf_some hc, hl, e1]; rfl)
    rw [csOf_some hc] at ch
    subst hQ; exact ih.post hc (by rw [hk]; decide) (by rw [last_kg (R := c.U.par P.hd) hk, hl]; decide) ch rfl
  | @tee P m₀ ρ₀ r sum rc th cs sk ok e cm _ hk hc hl g eo e1 Q hQ ih =>
    have w0 : cm.word = .none := by rw [e1]; exact (spread_word eo.2.2).1
    have ch := ih.next (ih.post_le hc (by rw [last_kg (R := c.U.par P.hd) hk, hl]; decide)).1 g (a := cm) (wordAt_none w0 (by rw [csOf_some hc]; omega)
      (by rw [csOf_some hc]; omega)) (by rw [outer_none w0, ← w0, e1]) (by rw [csOf_some hc, hl, e1]; rfl)
    rw [csOf_some hc] at ch
    subst hQ; exact ih.post hc (by rw [hk]; decide) (by rw [last_kg (R := c.U.par P.hd) hk, hl]; decide) ch rfl
  | @loaded P m₀ ρ₀ r sum rc th cs sk ok e cm _ hk hc hl g eo e1 Q hQ ih =>
    have w0 : cm.word = .none := by rw [e1]; exact (spread_word eo.2.2).1
    have kk := k_batchL (R := c.U.par P.hd) hk; have lb := last_ba (R := c.U.par P.hd) hk
    have ch := ih.next (ih.post_le hc (by omega)).1 g (a := cm) (wordAt_none w0 (by rw [csOf_some hc]; omega)
      (by rw [csOf_some hc]; omega)) (by rw [outer_none w0, ← w0, e1]) (by rw [csOf_some hc, if_neg (by omega), e1])
    rw [csOf_some hc] at ch
    subst hQ; exact ih.post hc (by rw [hk]; decide) (by omega) ch rfl
  | @storedK P m₀ ρ₀ r sum rc th cs sk ok e _ hk hc hl g eo _ Q hQ ih =>
    have w0 : r.x.com.word = .none := (echo_word eo.2.2).1
    have ch := ih.next (ih.post_le hc (by rw [last_kg (R := c.U.par P.hd) hk, hl]; decide)).1 g (a := { r.x.com with aux := [rc] })
      (wordAt_none w0 (by rw [csOf_some hc]; omega) (by rw [csOf_some hc]; omega)) (by rw [outer_none (by exact w0), w0])
      (by rw [csOf_some hc, hl]; rfl)
    rw [csOf_some hc] at ch
    have cq : csOf Q = cs ++ [bare r.x.com] := by subst hQ; rfl
    have ne : csOf Q ≠ [] := by rw [cq]; simp
    obtain ⟨P0, ns, cts, th0, r1, r2, r3, r4, _⟩ := ih.root
    obtain ⟨J, a1, a2, a3, a4, _⟩ := ih.join
    have rd := ih.round; rw [csOf_some hc] at rd
    have nr : P.hd.kind ≠ .reshare := by rw [hk]; decide
    subst hQ
    refine ⟨⟨P0, ns, cts, th0, r1, r2, r3, r4, fun e => absurd e ne⟩, ih.rid, rfl, by rw [cq]; simp; show P.round + 1 = _; omega,
      fun _ => by rw [if_pos rfl, cq]; exact ⟨cs, r.x.com, rc, rfl, ch⟩, ih.fresh, fun _ _ => rfl, ⟨J, a1, a2, a3, a4, fun e => nomatch e⟩,
      fun e he => ?_, .inr (.inr ⟨by show P.round + 1 = lastRound (c.U.par P.hd) + 1; rw [last_kg (R := c.U.par P.hd) hk]; omega, rfl,
        by show P.hd.kind ≠ _; rw [hk]; decide, keeps_kg (R := c.U.par P.hd) hk _, fun o => o.1 hk, rfl, nofun, rfl, rfl, nofun⟩),
      fun _ => keeps_kg (R := c.U.par P.hd) hk _, fun e => nomatch e⟩
    exact toG_peers (P := P) nr _ e he
  | @storedR P m₀ ρ₀ r sum rc th wd ok sd ω o cs fst sk k _ g hm hk _ _ Q hQ ih =>
    have hc := g.pre
    obtain ⟨J, a1, a2, a3, af, a4, _, a5, a6⟩ := ih.step g (by rw [hm]; nofun) (by rw [hm]; nofun)
    rw [a5] at hm hQ
    obtain ⟨e1, e2, kp, _, _, e3⟩ := emit_pass hm
    rw [e3] at hQ
    have ni : P.i ∉ (c.U.par P.hd).S := kp.1.resolve_left fun q => q hk
    have l4 : (P.t.tr P.i).length = 4 := by rw [tw_stop_reshare hk, if_neg ni] at e2; simpa using e2
    rw [if_neg (by omega)] at a6
    have cq : csOf Q = cs := by subst hQ; rfl
    have ec : cs = (P.t.tr P.i).map (·.com) ++ [bare (inner P r rc wd ok).com] := by
      rw [e1, List.map_append]; refine congrArg (fun t => _ ++ [t]) ?_
      unfold bare inner innerCom; dsimp only; rw [if_neg (by omega), if_pos ⟨hk, l4⟩]
    have l : cs.length = 5 := by rw [e1]; simp [l4]
    have ne : csOf Q ≠ [] := by rw [cq]; exact fun z => by rw [z] at l; cases l
    obtain ⟨P0, ns, cts, th0, r1, r2, r3, r4, _⟩ := ih.root
    have rd := ih.round
    rw [csOf_none hc, List.length_map] at rd
    have st := ih.static
    have no : ¬ Old P := fun o => by
      have := (st.ok.N_ok hk).2.2.1 _ ((List.mem_append.1 st.place).resolve_left ni); have := o.2; omega
    subst hQ
    refine ⟨⟨P0, ns, cts, th0, r1, r2, r3, r4, fun e => absurd e ne⟩, ih.rid, rfl, by rw [cq]; show P.round + 1 = _; omega,
      fun _ => by rw [if_pos rfl, cq]; exact ⟨_, _, rc, ec, a6⟩, ih.fresh, fun _ _ => rfl, ⟨J, a1, a2, a3, af, fun e => nomatch e⟩,
      fun e he => ?_, .inr (.inr ⟨by show P.round + 1 = lastRound (c.U.par P.hd) + 1; rw [last_rs (R := c.U.par P.hd) hk]; omega, rfl,
        by show P.hd.kind ≠ _; rw [hk]; decide, kp, no, rfl, nofun, rfl, rfl, nofun⟩), fun _ => kp, fun e => nomatch e⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 he
    show j ∈ peers c.U P.hd P.i (P.round + 1)
    unfold peers; rw [if_pos ⟨hk, by omega⟩]
    unfold RProc.at at hj; dsimp only at hj; rwa [if_pos hk] at hj

end E2E.TR
