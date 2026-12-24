import Model.TC.Store
namespace E2E.TK.C
set_option linter.unusedSectionVars false
open MM Classical Skel Skel.Dist Skel.Prog E2E E2E.RO E2E.SK E2E.SK.N E2E.SK.L E2E.SK.G E2E.SC
variable {K : Kem1} [Tb K] {U : Setup} {named : Bool} {C : Clock} {c c' : CSt} {s s' : RWorld K} {b b' : ISt K}

def Hit (C : Clock) (c : CSt) (p : Party) (F : Nat) : Prop :=
  (∃ t, F ≤ t ∧ t < F + max C.per C.life ∧ (p, t) ∈ c.acts) ∧ ∃ t, F + 1 ≤ t + C.life ∧ t < F + max C.per C.life ∧ (p, t) ∈ c.hits
theorem Hit.mono {p F} (h : Hit C c p F) (a : c.acts ⊆ c'.acts) (d : c.hits ⊆ c'.hits) : Hit C c' p F :=
  ⟨let ⟨t, x, y, z⟩ := h.1; ⟨t, x, y, a z⟩, let ⟨t, x, y, z⟩ := h.2; ⟨t, x, y, d z⟩⟩
def At2 (c : CSt) (s : RWorld K) (h : Nat) (P : RProc K) (X : CProc) : Prop := s.procs[h]? = some P ∧ c.procs[h]? = some X
def Knows (C : Clock) (c : CSt) (b : ISt K) (h : Nat) (P : RProc K) (X : CProc) : Prop :=
  X.p = P.p ∧ X.born ≤ c.now ∧ (∃ seed, Own b P (X.born / C.per) seed ∧ drawOf P (X.born / C.per) seed ∈ c.draws) ∧
    (h ∈ c.idle → X.second = true) ∧ (X.second = true → h ∉ c.idle → ∃ t, X.born ≤ t ∧ t ≤ c.now ∧ (X.p, t) ∈ c.hits)
def Timed (C : Clock) (c : CSt) (s : RWorld K) (b : ISt K) (rid : Y) (F : Nat) : Prop :=
  F ≤ c.now ∧ 0 < C.life ∧ (∃ hd name nl, Tab b (.rid hd name nl) rid ∧
    ∀ y ∈ nl, y ∈ b.seen ∧ ∀ h Q X, At2 c s h Q X → Q.nonce = y → X.born ≤ F ∨ Hit C c X.p F) ∧
    ∀ i h P X, Holds s rid i h P → c.procs[h]? = some X → X.second = true → Hit C c X.p F
structure CI (U : Setup) (named : Bool) (C : Clock) (c : CSt) (s : RWorld K) (b : ISt K) : Prop where
  j : J U s b
  w : W U s
  r : RInv U named (fun _ _ _ => True) s
  len : c.procs.length = s.procs.length
  idle : c.idle = s.idle ∧ ∀ h ∈ c.idle, h < c.procs.length
  own : ∀ h P X, At2 c s h P X → Knows C c b h P X
  uniq : ∀ h h' P Q X Z, At2 c s h P X → At2 c s h' Q Z → P.nonce = Q.nonce → X.second = false → Z.second = false → h = h'
  non : ∀ n e l y, Non b n e l y → ∃ Q ∈ s.procs, Q.nonce = y
  rid : ∀ rid, (∃ P ∈ s.procs, P.rid = some rid) → ∃ F, Timed C c s b rid F

theorem own_fix {P P' : RProc K} {per seed} (f : L.Fix P P') (o : Own b P per seed) : Own b P' per seed ∧ drawOf P' per seed = drawOf P per seed := by
  obtain ⟨f1, f2, _, _, f5⟩ := f
  exact ⟨by unfold TK.Own at *; rw [f1, f2, f5]; exact o, by unfold drawOf; rw [f1, f2]⟩
theorem nonce_in (j : J U s b) (w : W U s) {P : RProc K} (m : P ∈ s.procs) {rid hd name nl} (e : P.rid = some rid)
    (t : Tab b (.rid hd name nl) rid) : P.nonce ∈ nl := by
  obtain ⟨ns, t1, n1⟩ := j.2 P m rid e
  have := j.1.pinj _ _ _ t t1
  injection this with _ _ e3
  rw [e3, ← n1]; exact List.mem_map_of_mem (w.proc P m).2.2

theorem CI.move (I : CI U named C c s b) (tgt : Option Nat) (j : J U s' b') (w : W U s') (r : RInv U named (fun _ _ _ => True) s')
    (af : Aft b b') (kp : Kp b b') (e1 : c'.procs = c.procs) (e2 : c'.draws = c.draws) (e3 : c.now ≤ c'.now) (e4 : c.acts ⊆ c'.acts)
    (e5 : c.hits ⊆ c'.hits) (e6 : c'.idle = s'.idle) (e7 : c'.idle ⊆ c.idle) (e8 : ∀ h ∈ c.idle, h ∉ c'.idle → tgt = some h)
    (act : ∀ h X, tgt = some h → c.procs[h]? = some X → c'.now = c.now ∧ c.now < X.born + C.life ∧
      (X.second = true → (X.p, c.now) ∈ c'.acts) ∧ (h ∈ c.idle → (X.p, c.now) ∈ c'.hits))
    (len : s'.procs.length = s.procs.length)
    (pr : ∀ (h : Nat) P', s'.procs[h]? = some P' → ∃ P, s.procs[h]? = some P ∧ L.Fix P P' ∧ (P'.rid = P.rid ∨ (tgt = some h ∧
      ∀ rid hd name nl, P'.rid = some rid → Tab b' (.rid hd name nl) rid → ∀ y ∈ nl, y ∈ b'.seen))) : CI U named C c' s' b' := by
  have bk : ∀ {h P' X}, At2 c' s' h P' X → ∃ P, At2 c s h P X ∧ L.Fix P P' := fun a =>
    let ⟨P, x, f, _⟩ := pr _ _ a.1; ⟨P, ⟨x, e1 ▸ a.2⟩, f⟩
  have own : ∀ h P X, At2 c' s' h P X → Knows C c' b' h P X := fun h P' X a => by
    obtain ⟨P, x, f⟩ := bk a
    obtain ⟨k1, k2, ⟨seed, k3, k4⟩, k5, k6⟩ := I.own h P X x
    have o := own_fix f (k3.aft af)
    refine ⟨k1.trans f.1.symm, Nat.le_trans k2 e3, ⟨seed, o.1, by rw [o.2, e2]; exact k4⟩, fun m => k5 (e7 m), fun y n => ?_⟩
    by_cases m : h ∈ c.idle
    · obtain ⟨u1, _, _, u4⟩ := act h X (e8 h m n) x.2
      exact ⟨c.now, k2, e3, u4 m⟩
    · obtain ⟨t, a1, a2, a3⟩ := k6 y m; exact ⟨t, a1, Nat.le_trans a2 e3, e5 a3⟩
  refine ⟨j, w, r, by rw [e1, len]; exact I.len, ⟨e6, fun h m => e1 ▸ I.idle.2 h (e7 m)⟩, own, fun h h' P Q X Z a d n x z => ?_,
    fun n e l y a => ?_, fun rid ⟨P', m, e⟩ => ?_⟩
  · obtain ⟨P0, a0, f⟩ := bk a; obtain ⟨Q0, d0, g⟩ := bk d
    exact I.uniq h h' P0 Q0 X Z a0 d0 (f.2.2.2.2.symm.trans (n.trans g.2.2.2.2)) x z
  · obtain ⟨Q, m, e⟩ := I.non n e l y (kp.non _ _ _ _ a)
    obtain ⟨h, hh⟩ := List.mem_iff_getElem?.1 m
    have lt : h < s'.procs.length := len ▸ (List.getElem?_eq_some_iff.1 hh).1
    obtain ⟨P, x, f, _⟩ := pr h _ (List.getElem?_eq_getElem lt)
    cases Option.some.inj (x.symm.trans hh)
    exact ⟨_, List.getElem_mem lt, f.2.2.2.2.trans e⟩
  have now : ∀ F h Q X, F ≤ c.now → At2 c' s' h Q X → tgt = some h → h ∉ c'.idle → X.second = true → X.born ≤ F → Hit C c' X.p F :=
    fun F h Q X le a t n y bf => by
      obtain ⟨u1, u2, u3, _⟩ := act h X t (e1 ▸ a.2)
      obtain ⟨t0, v1, v2, v3⟩ := (own h Q X a).2.2.2.2 y n
      exact ⟨⟨c.now, le, by omega, u3 y⟩, t0, by omega, by omega, v3⟩
  by_cases old : ∃ P ∈ s.procs, P.rid = some rid
  · obtain ⟨F, f1, f2, ⟨hd, name, nl, f3, f4⟩, f5⟩ := I.rid rid old
    have g4 : ∀ y ∈ nl, y ∈ b'.seen ∧ ∀ h Q X, At2 c' s' h Q X → Q.nonce = y → X.born ≤ F ∨ Hit C c' X.p F := fun y hy =>
      ⟨kp.seen (f4 y hy).1, fun h Q X a n => let ⟨Q0, a0, f⟩ := bk a
        ((f4 y hy).2 h Q0 X a0 (f.2.2.2.2.symm.trans n)).imp_right fun z => z.mono e4 e5⟩
    refine ⟨F, Nat.le_trans f1 e3, f2, ⟨hd, name, nl, af.tab _ _ f3, g4⟩, fun i h Q X H x y => ?_⟩
    by_cases t : tgt = some h
    · rcases (g4 _ (nonce_in j w (List.mem_of_getElem? H.1) H.2.2.1 (af.tab _ _ f3))).2 h Q X ⟨H.1, x⟩ rfl with z | z
      · exact now F h Q X f1 ⟨H.1, x⟩ t (e6 ▸ H.2.1) y z
      · exact z
    · obtain ⟨P, a, f, d⟩ := pr h Q H.1
      refine (f5 i h P X ⟨a, fun m => t (e8 h (I.idle.1 ▸ m) (e6 ▸ H.2.1)), ?_, f.2.2.2.1.symm.trans H.2.2.2⟩ (e1 ▸ x) y).mono e4 e5
      exact (d.resolve_right fun z => t z.1).symm.trans H.2.2.1
  · have new : ∀ (h : Nat) Q, s'.procs[h]? = some Q → Q.rid = some rid → tgt = some h ∧
        ∀ hd name nl, Tab b' (.rid hd name nl) rid → ∀ y ∈ nl, y ∈ b'.seen := fun h Q a q => by
      obtain ⟨P, x, _, d⟩ := pr h Q a
      rcases d with d | d
      · exact absurd ⟨P, List.mem_of_getElem? x, d.symm.trans q⟩ old
      · exact ⟨d.1, fun _ _ _ => d.2 rid _ _ _ q⟩
    obtain ⟨h, hh⟩ := List.mem_iff_getElem?.1 m
    obtain ⟨t, sn⟩ := new h P' hh e
    have lt : h < c.procs.length := by rw [I.len, ← len]; exact (List.getElem?_eq_some_iff.1 hh).1
    obtain ⟨u1, u2, _⟩ := act h _ t (List.getElem?_eq_getElem lt)
    have u3 := (own h P' _ ⟨hh, by rw [e1]; exact List.getElem?_eq_getElem lt⟩).2.1
    obtain ⟨ns, t1, _⟩ := j.2 P' m rid e
    refine ⟨c.now, e3, by omega, ⟨_, _, _, t1, fun y hy => ⟨sn _ _ _ t1 y hy, fun h Q X a _ => .inl (u1 ▸ (own h Q X a).2.1)⟩⟩,
      fun i h Q X H x y => now _ h Q X (Nat.le_refl _) ⟨H.1, x⟩ (new h Q H.1 H.2.2.1).1 (e6 ▸ H.2.1) y (u1 ▸ (own h Q X ⟨H.1, x⟩).2.1)⟩

theorem CI.add (I : CI U named C c s b) {Z : RProc K} {Y₀ : CProc} (j : J U s' b') (w : W U s') (r : RInv U named (fun _ _ _ => True) s')
    (af : Aft b b') (sn : b.seen ⊆ b'.seen) (nn : ∀ m e l y, Non b' m e l y → Non b m e l y ∨ y = Z.nonce)
    (e1 : c'.procs = c.procs ++ [Y₀]) (e2 : c.draws ⊆ c'.draws) (e3 : c'.now = c.now) (e4 : c.acts ⊆ c'.acts) (e5 : c.hits ⊆ c'.hits)
    (e6 : c'.idle = s'.idle) (e7 : c'.idle = c.idle ∨ c'.idle = c.procs.length :: c.idle) (p : s'.procs = s.procs ++ [Z])
    (kn : Knows C c' b' c.procs.length Z Y₀) (un : Y₀.second = false → ∀ Q ∈ s.procs, Q.nonce ≠ Z.nonce)
    (rd : Z.rid = none ∨ (c.procs.length ∈ c'.idle ∧ Z ∈ s.procs))
    (tm : ∀ F, F ≤ c.now → 0 < C.life → Z.nonce ∈ b.seen → (∀ h Q X, At2 c s h Q X → Q.nonce = Z.nonce → X.born ≤ F ∨ Hit C c X.p F) →
      Y₀.born ≤ F ∨ Hit C c' Y₀.p F) : CI U named C c' s' b' := by
  have cs : ∀ {h P X}, At2 c' s' h P X → (At2 c s h P X ∧ h < c.procs.length) ∨ (h = c.procs.length ∧ P = Z ∧ X = Y₀) := fun {h P X} a => by
    obtain ⟨a1, a2⟩ := a
    rw [p] at a1; rw [e1] at a2
    by_cases lt : h < c.procs.length
    · rw [List.getElem?_append_left (I.len ▸ lt)] at a1; rw [List.getElem?_append_left lt] at a2; exact .inl ⟨⟨a1, a2⟩, lt⟩
    · have l := (List.getElem?_eq_some_iff.1 a2).1
      have e : h = c.procs.length := by simp at l; omega
      subst e
      rw [I.len] at a1; simp at a1 a2; exact .inr ⟨rfl, a1.symm, a2.symm⟩
  have id : ∀ h, h < c.procs.length → (h ∈ c'.idle ↔ h ∈ c.idle) := fun h lt => by
    rcases e7 with e | e <;> rw [e]
    rw [List.mem_cons]; exact ⟨fun x => x.resolve_left (by omega), .inr⟩
  refine ⟨j, w, r, by rw [e1, p]; simp [I.len], ⟨e6, fun h m => ?_⟩, fun h P X a => ?_, fun h h' P Q X X' a d n x z => ?_,
    fun n e l y a => ?_, fun rid ⟨P', m, e⟩ => ?_⟩
  · rw [e1, List.length_append]
    rcases e7 with e | e <;> rw [e] at m
    · have := I.idle.2 h m; omega
    · rcases List.mem_cons.1 m with m | m
      · simp [m]
      · have := I.idle.2 h m; omega
  · rcases cs a with ⟨a, lt⟩ | ⟨rfl, rfl, rfl⟩
    · obtain ⟨k1, k2, ⟨seed, k3, k4⟩, k5, k6⟩ := I.own h P X a
      exact ⟨k1, e3 ▸ k2, ⟨seed, k3.aft af, e2 k4⟩, fun m => k5 ((id h lt).1 m), fun y n =>
        let ⟨t, a1, a2, a3⟩ := k6 y fun m => n ((id h lt).2 m); ⟨t, a1, e3 ▸ a2, e5 a3⟩⟩
    · exact kn
  · rcases cs a with ⟨a, _⟩ | ⟨a1, a2, a3⟩ <;> rcases cs d with ⟨d, _⟩ | ⟨d1, d2, d3⟩
    · exact I.uniq _ _ _ _ _ _ a d n x z
    · exact absurd (d2 ▸ n) (un (d3 ▸ z) P (List.mem_of_getElem? a.1))
    · exact absurd (a2 ▸ n.symm) (un (a3 ▸ x) Q (List.mem_of_getElem? d.1))
    · exact a1.trans d1.symm
  · rw [p]
    rcases nn _ _ _ _ a with a | a
    · obtain ⟨Q, m, e⟩ := I.non _ _ _ _ a; exact ⟨Q, List.mem_append_left _ m, e⟩
    · exact ⟨Z, List.mem_append_right _ List.mem_cons_self, a.symm⟩
  have old : ∃ P ∈ s.procs, P.rid = some rid := by
    rcases List.mem_append.1 (p ▸ m) with m | m
    · exact ⟨P', m, e⟩
    · cases List.mem_singleton.1 m
      exact rd.elim (fun x => absurd (x.symm.trans e) nofun) fun x => ⟨_, x.2, e⟩
  obtain ⟨F, f1, f2, ⟨hd, name, nl, f3, f4⟩, f5⟩ := I.rid rid old
  refine ⟨F, e3 ▸ f1, f2, ⟨hd, name, nl, af.tab _ _ f3, fun y hy => ⟨sn (f4 y hy).1, fun h Q X a n => ?_⟩⟩, fun i h Q X H x y => ?_⟩
  · rcases cs a with ⟨a, _⟩ | ⟨_, rfl, rfl⟩
    · exact ((f4 y hy).2 h Q X a n).imp_right fun z => z.mono e4 e5
    · exact tm F f1 f2 (n ▸ (f4 y hy).1) (n ▸ (f4 y hy).2)
  · rcases cs ⟨H.1, x⟩ with ⟨a, lt⟩ | ⟨rfl, rfl, rfl⟩
    · exact (f5 i h Q X ⟨a.1, fun m => H.2.1 (e6 ▸ (id h lt).2 (I.idle.1 ▸ m)), H.2.2⟩ a.2 y).mono e4 e5
    · exact rd.elim (fun z => absurd (z.symm.trans H.2.2.1) nofun) fun z => absurd (e6 ▸ z.1) H.2.1

theorem CI.borne (I : CI U named C c s b) (m : Dated) (h : ∀ P ∈ s.procs, m.holds C (U.com P.hd.desc) P.hd.desc c) : Borne U s :=
  fun hd rid o => by
  have hold : ∀ i ∈ (U.par hd).hon (U.par hd).places, ∃ h P, Holds s rid i h P ∧ P.hd = hd := fun i hi => by
    rcases o.2 with ⟨r, th, a⟩ | a
    · obtain ⟨h, P, x, y, _⟩ := I.w.tag _ _ _ _ _ (a i hi); exact ⟨h, P, x, y⟩
    · obtain ⟨h, P, x, y, _⟩ := I.w.fl _ _ _ (a i hi); exact ⟨h, P, x, y⟩
  obtain ⟨i0, h0⟩ := List.exists_mem_of_ne_nil _ o.1
  have q := (I.r.heads hd rid i0 (o.2.imp (fun ⟨r, th, a⟩ => ⟨r, th, a i0 h0⟩) fun a => a i0 h0)).quorum
  obtain ⟨_, P0, H0, e0⟩ := hold i0 h0
  have m0 := List.mem_of_getElem? H0.1
  obtain ⟨F, _, l0, _, f5⟩ := I.rid rid ⟨P0, m0, H0.2.2.1⟩
  have win := h P0 m0
  rw [e0] at win
  have pick : ∀ Λ l t, Window (U.com hd.desc) hd.desc Λ l → ∃ i ∈ hd.W, (U.com hd.desc).cor i = false ∧
      ¬ ∃ u, t ≤ u ∧ u < t + Λ ∧ ((hd.desc, i), u) ∈ l := fun Λ l t wn => by
    refine Classical.byContradiction fun n => ?_
    have := q.1.length_le_of_subset (l₂ := (U.com hd.desc).parties.filter fun i => (U.com hd.desc).cor i ∨
        ∃ u, t ≤ u ∧ u < t + Λ ∧ ((hd.desc, i), u) ∈ l) fun i hi => List.mem_filter.2 ⟨q.2.1 hi, decide_eq_true (by
      cases e : (U.com hd.desc).cor i
      · exact .inr (Classical.byContradiction fun x => n ⟨i, hi, e, x⟩)
      · exact .inl rfl)⟩
    have a := wn t; have d := q.2.2; omega
  obtain ⟨i, hi, hc, no⟩ : ∃ i ∈ hd.W, (U.com hd.desc).cor i = false ∧ ¬ Hit C c (hd.desc, i) F := by
    cases m
    · obtain ⟨i, a, d, n⟩ := pick _ _ F win; exact ⟨i, a, d, fun x => n x.1⟩
    · obtain ⟨i, a, d, n⟩ := pick _ _ (F + 1 - C.life) win
      exact ⟨i, a, d, fun ⟨_, t, x, y, z⟩ => n ⟨t, by omega, by omega, z⟩⟩
  have hb : oldId i ∈ bearers U hd := by
    unfold bearers; split
    · exact mem_hon hi hc
    · exact List.mem_filter.2 ⟨List.mem_append_left _ (List.mem_filter.1 (mem_hon hi hc)).1, (List.mem_filter.1 (mem_hon hi hc)).2⟩
  obtain ⟨_, P1, H1, e1⟩ := hold _ (bearers_sub U hb)
  have p1 : P1.p = (hd.desc, i) := by
    rw [(I.w.proc P1 (List.mem_of_getElem? H1.1)).2.1, e1, H1.2.2.2]; unfold partyAt; rw [dif_pos (show (oldId i).val < 128 from i.isLt)]; rfl
  have first : ∀ h P, Holds s rid (oldId i) h P → ∃ X, At2 c s h P X ∧ X.second = false := fun h P H => by
    have lt : h < c.procs.length := I.len ▸ (List.getElem?_eq_some_iff.1 H.1).1
    have x := List.getElem?_eq_getElem lt
    refine ⟨_, ⟨H.1, x⟩, Bool.eq_false_iff.2 fun y => no ?_⟩
    have := f5 _ h P _ H x y
    rwa [(I.own h P _ ⟨H.1, x⟩).1, (same_draw I.j I.w H1 H).1, p1] at this
  refine ⟨oldId i, hb, I.w.line fun h h' P Q x y => ?_⟩
  obtain ⟨X, a, d⟩ := first h P x; obtain ⟨Z, a', d'⟩ := first h' Q y
  exact I.uniq h h' P Q X Z a a' (same_draw I.j I.w y x).2 d d'

end E2E.TK.C
