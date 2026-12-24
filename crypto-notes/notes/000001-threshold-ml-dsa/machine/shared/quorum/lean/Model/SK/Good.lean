import Model.SK.Levels
namespace E2E.SK.G
open MM Classical Skel Skel.Dist Skel.Prog E2E E2E.RO E2E.SK E2E.SK.N E2E.SK.L
variable {K : Kem1} {U : Setup} {named : Bool} {q : RCmd K} {s t : RWorld K}

def Holds (s : RWorld K) (rid : Y) (i : Id) (h : Nat) (P : RProc K) : Prop := s.procs[h]? = some P ∧ h ∉ s.idle ∧ P.rid = some rid ∧ P.i = i
def Sole (s : RWorld K) (rid : Y) (i : Id) : Prop := ∀ h h' P Q, Holds s rid i h P → Holds s rid i h' Q → h = h'
structure Later (P P' : RProc K) : Prop where
  hd : P'.hd = P.hd
  round : P.round ≤ P'.round
  dead : P.dead = true → P'.dead = true ∧ P'.round = P.round
  rdy : Rdy P → Rdy P' ∧ ∀ a, Gone P a → Gone P' a
theorem Later.refl (P : RProc K) : Later P P := ⟨rfl, Nat.le_refl _, fun d => ⟨d, rfl⟩, fun r => ⟨r, fun _ a => a⟩⟩
theorem Later.of {P P' : RProc K} (e : Same P P') : Later P P' :=
  ⟨e.fix.2.1, Nat.le_of_eq e.round.symm, fun d => ⟨e.dead d, e.round⟩, e.rdy⟩

theorem holds_set {h : Nat} {P P' : RProc K} (hP : s.procs[h]? = some P) (e : t.procs = s.procs.set h P') (ei : t.idle = s.idle)
    (l : P.rid ≠ none → Later P P' ∧ P'.rid = P.rid ∧ P'.i = P.i) {rid i j X} (H : Holds s rid i j X) : ∃ X', Holds t rid i j X' ∧ Later X X' := by
  obtain ⟨a, b, c, d⟩ := H
  by_cases z : h = j
  · subst z; cases Option.some.inj (a.symm.trans hP)
    obtain ⟨l1, l2, l3⟩ := l (by rw [c]; nofun)
    exact ⟨P', ⟨by rw [e, List.getElem?_set_self (List.getElem?_eq_some_iff.1 hP).1], ei ▸ b, l2.trans c, l3.trans d⟩, l1⟩
  · exact ⟨X, ⟨by rw [e, List.getElem?_set_ne z]; exact a, ei ▸ b, c, d⟩, .refl X⟩
theorem holds_here {h : Nat} {P P' : RProc K} {rid} (hP : s.procs[h]? = some P) (e : t.procs = s.procs.set h P') (ei : t.idle = s.idle)
    (hi : h ∉ s.idle) (r : P'.rid = some rid) (f : L.Fix P P') : Holds t rid P.i h P' :=
  ⟨by rw [e, List.getElem?_set_self (List.getElem?_eq_some_iff.1 hP).1], ei ▸ hi, r, f.2.2.2.1⟩
theorem holds_step (h : Eff U named q s t) {rid i j X} (H : Holds s rid i j X) : ∃ X', Holds t rid i j X' ∧ Later X X' := by
  have same : t.procs = s.procs → t.idle = s.idle → ∃ X', Holds t rid i j X' ∧ Later X X' := fun a b =>
    ⟨X, ⟨a ▸ H.1, b ▸ H.2.1, H.2.2⟩, .refl X⟩
  have lt := (List.getElem?_eq_some_iff.1 H.1).1
  cases h with
  | same a b => exact same a b
  | approve _ _ _ _ a b => exact same a b
  | task P _ _ _ _ _ _ _ _ _ a b => exact ⟨X, ⟨by rw [a, List.getElem?_append_left lt]; exact H.1, b ▸ H.2.1, H.2.2⟩, .refl X⟩
  | copy _ P _ _ a b =>
    refine ⟨X, ⟨by rw [a, List.getElem?_append_left lt]; exact H.1, fun m => ?_, H.2.2⟩, .refl X⟩
    rcases List.mem_cons.1 (b ▸ m) with m | m
    · omega
    · exact H.2.1 m
  | put _ _ _ hP sm a b => exact holds_set hP a b (fun _ => ⟨.of sm, sm.rid, sm.fix.2.2.2.1⟩) H
  | first _ _ _ _ _ _ _ hP r _ _ _ _ _ a b => exact holds_set hP a b (fun n => absurd r n) H
  | emit _ _ _ _ _ _ _ hP _ fx r e lv nr _ _ a b =>
    exact holds_set hP a b (fun _ => ⟨⟨fx.2.1, by omega, fun d => absurd (lv.symm.trans d) nofun, fun x => absurd x nr⟩, r, fx.2.2.2.1⟩) H
  | fail _ _ _ _ _ hP _ sm _ _ _ a b => exact holds_set hP a b (fun _ => ⟨.of sm, sm.rid, sm.fix.2.2.2.1⟩) H
  | begin _ P P' _ _ _ _ _ _ _ hP _ fx r e d c _ rd _ eu _ _ _ a b =>
    refine holds_set hP a b (fun _ => ⟨⟨fx.2.1, Nat.le_of_eq e.symm, fun x => ⟨d.trans x, e⟩, fun _ => ⟨?_, ?_⟩⟩, r, fx.2.2.2.1⟩) H
    · unfold Rdy; rw [fx.2.1, c]; exact rd
    · exact eu.1

structure News (U : Setup) (s t : RWorld K) (y : Y) : Prop where
  tag : ∀ hd rid i r th, .tagged hd rid i r th ∈ t.log → .tagged hd rid i r th ∈ s.log ∨
    ∃ h P P', Holds s rid i h P ∧ Holds t rid i h P' ∧ P'.hd = hd ∧ P.round < r ∧ r ≤ P'.round ∧ th = y
  fl : ∀ hd rid i, .failed hd rid i ∈ t.log → .failed hd rid i ∈ s.log ∨
    ∃ h P', Holds t rid i h P' ∧ P'.hd = hd ∧ P'.dead = true ∧ P'.round < (U.par hd).k + 8
  sta : ∀ rid i a th, .started rid i a th ∈ t.log → .started rid i a th ∈ s.log ∨
    ∃ h P P', Holds s rid i h P ∧ Holds t rid i h P' ∧ ¬ Gone P a ∧ Rdy P' ∧ Gone P' a ∧ th = y
theorem news (rn : ∀ P ∈ s.procs, Rnd P) (h : Eff U named q s t) : ∃ y, News U s t y := by
  have z : Y := fun _ => 0
  have same : t.log = s.log → ∃ y, News U s t y := fun d =>
    ⟨z, fun _ _ _ _ _ x => .inl (d ▸ x), fun _ _ _ x => .inl (d ▸ x), fun _ _ _ _ x => .inl (d ▸ x)⟩
  cases h with
  | same _ _ _ d => exact same d
  | put _ _ _ _ _ _ _ _ d => exact same d
  | task _ _ _ _ _ _ _ _ _ _ _ _ _ d => exact same d
  | copy _ _ _ _ _ _ _ d => exact same d
  | first _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ d => exact same d
  | approve _ _ _ _ _ _ _ d =>
    exact ⟨z, fun _ _ _ _ _ x => .inl (by rw [d] at x; simpa using x), fun _ _ _ x => .inl (by rw [d] at x; simpa using x),
      fun _ _ _ _ x => .inl (by rw [d] at x; simpa using x)⟩
  | emit h P P' rid th l hi hP hr fx r e _ _ _ hl a b _ d =>
    have no : ∀ x, x ∈ l ++ s.log → (∀ a b c, x ≠ .wrote a b c) → x ∈ s.log := fun x m n =>
      (List.mem_append.1 m).resolve_left fun z => let ⟨a, b, c, e⟩ := hl x z; n a b c e
    refine ⟨th, fun _ _ _ _ _ x => ?_, fun _ _ _ x => .inl (no _ (tl d x nofun) nofun),
      fun _ _ _ _ x => .inl (no _ (tl d x nofun) nofun)⟩
    rcases List.mem_cons.1 (d ▸ x) with x | x
    · cases x
      exact .inr ⟨h, P, P', ⟨hP, hi, hr, rfl⟩, holds_here hP a b hi (r.trans hr) fx, fx.2.1, Nat.lt_succ_self _, Nat.le_of_eq e.symm, rfl⟩
    · exact .inl (no _ x nofun)
  | fail h P P' rid hi hP hr sm dd hc lt a b _ d =>
    refine ⟨z, fun _ _ _ _ _ x => .inl (by rw [d] at x; simpa using x), fun _ _ _ x => ?_, fun _ _ _ _ x => .inl (by rw [d] at x; simpa using x)⟩
    rcases List.mem_cons.1 (d ▸ x) with x | x
    · cases x
      have := (rn P (List.mem_of_getElem? hP)).1 hc
      exact .inr ⟨h, P', holds_here hP a b hi (sm.rid.trans hr) sm.fix, sm.fix.2.1, dd, by rw [sm.round]; omega⟩
    · exact .inl x
  | begin h P P' rid th1 k nm I M hi hP hr fx r _ _ c _ rd hI eu _ _ _ a b _ d =>
    refine ⟨th1, fun _ _ _ _ _ x => .inl ?_, fun _ _ _ x => .inl ?_, fun _ _ _ _ x => ?_⟩
    · rw [d] at x; simpa using x
    · rw [d] at x; simpa using x
    · rw [d] at x
      rcases List.mem_append.1 x with x | x
      · rcases List.mem_cons.1 x with x | x
        · cases x
        · obtain ⟨u, hu, y⟩ := List.mem_map.1 x
          cases y
          have g := (eu.2 (rn P (List.mem_of_getElem? hP))).2 _ hu
          exact .inr ⟨h, P, P', ⟨hP, hi, hr, rfl⟩, holds_here hP a b hi (r.trans hr) fx, g.1, by unfold Rdy; rw [fx.2.1, c]; exact rd, g.2, rfl⟩
      · exact .inl x

def Placed (U : Setup) (P : RProc K) : Prop := P.p = partyAt P.hd P.i ∧ P.i ∈ (U.par P.hd).places
theorem placed_of_admit {p : Party} {hd name} (ad : RAdmit U s p hd name) (lt : p.2.val < (U.com p.1).N) :
    p = partyAt hd (placeOf p hd) ∧ placeOf p hd ∈ (U.par hd).places := by
  have ld : (rloads s p hd name).isSome → p.1 = hd.desc ∧ p.2 ∈ hd.S := fun x => by
    unfold rloads at x; split at x
    · assumption
    · cases x
  have mm : ∀ d, p.2.val < (U.com d).N → p.2 ∈ (U.com d).parties := fun d x => List.mem_filter.2 ⟨List.mem_finRange _, decide_eq_true x⟩
  unfold placeOf
  split
  · next c =>
    refine ⟨?_, List.mem_append_right _ ?_⟩
    · unfold partyAt; rw [dif_neg (by simp [newId])]; exact Prod.ext c.2 (Fin.ext (by simp [newId]))
    · rw [show (U.par hd).N = _ from if_pos c.1]; exact List.mem_map_of_mem (mm _ (c.2 ▸ lt))
  · next c =>
    have : p.1 = hd.desc ∧ p.2 ∈ hd.S := by
      have a := ad.2.2.2
      cases k : hd.kind <;> rw [k] at a
      · exact ⟨a.1, a.2.1 ▸ mm _ (a.1 ▸ lt)⟩
      · exact ld a.1
      · exact ld (a.2.2.resolve_right fun x => c ⟨k, x.1⟩)
    refine ⟨?_, ?_⟩
    · unfold partyAt; rw [dif_pos (show (oldId p.2).val < 128 from p.2.isLt)]; exact Prod.ext this.1 rfl
    · by_cases k : hd.kind = .reshare
      · exact List.mem_append_left _ (S_eq U (hd := hd) (by rw [k]; exact fun e => nomatch e) ▸ List.mem_map_of_mem this.2)
      · exact places_old U k ▸ List.mem_map_of_mem this.2

structure W (U : Setup) (s : RWorld K) : Prop where
  proc : ∀ P ∈ s.procs, Rnd P ∧ Placed U P
  tag : ∀ hd rid i r th, .tagged hd rid i r th ∈ s.log → ∃ h P, Holds s rid i h P ∧ P.hd = hd ∧ r ≤ P.round
  fl : ∀ hd rid i, .failed hd rid i ∈ s.log → ∃ h P, Holds s rid i h P ∧ P.hd = hd ∧ P.dead = true ∧ P.round < (U.par hd).k + 8
  sta : ∀ rid i a th, .started rid i a th ∈ s.log → ∃ h P, Holds s rid i h P ∧ Rdy P ∧ Gone P a
  good : ∀ rid i, Sole s rid i → (∀ hd hd' r th th', .tagged hd rid i r th ∈ s.log → .tagged hd' rid i r th' ∈ s.log → th = th') ∧
    ∀ a th th', .started rid i a th ∈ s.log → .started rid i a th' ∈ s.log → th = th'
theorem W.init : W U ({} : RWorld K) :=
  ⟨fun _ m => (nomatch m), fun _ _ _ _ _ m => (nomatch m), fun _ _ _ m => (nomatch m), fun _ _ _ _ m => (nomatch m),
    fun _ _ _ => ⟨fun _ _ _ _ _ m => (nomatch m), fun _ _ _ m => nomatch m⟩⟩
theorem W.wake (w : W U s) (q : RCmd K) : W U (s.wake q) := by
  obtain ⟨l, sub, e⟩ := wake_eq s q
  have up : ∀ {rid i h P}, Holds s rid i h P → Holds { s with idle := l } rid i h P := fun a => ⟨a.1, fun m => a.2.1 (sub m), a.2.2⟩
  rw [e]
  exact ⟨w.proc, fun _ _ _ _ _ m => let ⟨h, P, a, b⟩ := w.tag _ _ _ _ _ m; ⟨h, P, up a, b⟩,
    fun _ _ _ m => let ⟨h, P, a, b⟩ := w.fl _ _ _ m; ⟨h, P, up a, b⟩, fun _ _ _ _ m => let ⟨h, P, a, b⟩ := w.sta _ _ _ _ m; ⟨h, P, up a, b⟩,
    fun rid i so => w.good rid i fun _ _ _ _ a b => so _ _ _ _ (up a) (up b)⟩
theorem proc_step (w : ∀ P ∈ s.procs, Rnd P ∧ Placed U P) (h : Eff U named q s t) : ∀ P ∈ t.procs, Rnd P ∧ Placed U P := fun X m => by
  have pl : ∀ {P P' : RProc K}, L.Fix P P' → Placed U P → Placed U P' := fun f a => by
    unfold Placed; rw [f.1, f.2.1, f.2.2.2.1]; exact a
  have set : ∀ {h P P'}, s.procs[h]? = some P → L.Fix P P' → (Rnd P → Rnd P') → t.procs = s.procs.set h P' → Rnd X ∧ Placed U X :=
    fun hP fx r a => (List.mem_or_eq_of_mem_set (a ▸ m)).elim (w X) fun x =>
      let o := w _ (List.mem_of_getElem? hP); x ▸ ⟨r o.1, pl fx o.2⟩
  cases h with
  | same a => exact w X (a ▸ m)
  | approve _ _ _ _ a => exact w X (a ▸ m)
  | copy _ P _ hP a => exact (List.mem_append.1 (a ▸ m)).elim (w X) fun x => List.mem_singleton.1 x ▸ w P (List.mem_of_getElem? hP)
  | task P _ _ _ ad lt hi _ r p a =>
    refine (List.mem_append.1 (a ▸ m)).elim (w X) fun x => List.mem_singleton.1 x ▸ ⟨⟨fun _ => by omega, phOk_nil p⟩, ?_⟩
    unfold Placed; rw [hi]; exact placed_of_admit ad lt
  | put _ _ _ hP sm a => exact set hP sm.fix sm.rnd a
  | first _ _ _ _ _ _ _ hP n fx r _ _ p a => exact set hP fx (fun y => ⟨fun _ => by omega, phOk_nil (p.trans (y.2.early (.inr n)))⟩) a
  | emit _ _ _ _ _ _ _ hP _ fx _ _ _ _ r _ a => exact set hP fx r a
  | fail _ _ _ _ _ hP _ sm _ _ _ a => exact set hP sm.fix sm.rnd a
  | begin _ P P' _ _ _ _ _ _ _ hP _ fx _ _ _ _ _ _ _ eu _ _ _ a => exact set hP fx (fun r => (eu.2 r).1) a
theorem W.step (w : W U s) (h : Eff U named q s t) : W U t := by
  obtain ⟨y, N⟩ := news (fun P m => (w.proc P m).1) h
  have one : ∀ {rid i}, Sole t rid i → Sole s rid i := fun so _ _ _ _ a b =>
    let ⟨_, a', _⟩ := holds_step h a; let ⟨_, b', _⟩ := holds_step h b; so _ _ _ _ a' b'
  have eq : ∀ {rid i h h' P Q}, Sole s rid i → Holds s rid i h P → Holds s rid i h' Q → P = Q := fun so a b => by
    have := so _ _ _ _ a b; subst this; exact Option.some.inj (a.1.symm.trans b.1)
  refine ⟨proc_step w.proc h, fun _ _ _ _ _ m => ?_, fun _ _ _ m => ?_, fun _ _ _ _ m => ?_, fun rid i so => ⟨fun _ _ _ _ _ a b => ?_, fun _ _ _ a b => ?_⟩⟩
  · rcases N.tag _ _ _ _ _ m with m | ⟨j, _, P', _, a, b, _, c, _⟩
    · obtain ⟨j, P, a, b, c⟩ := w.tag _ _ _ _ _ m
      obtain ⟨P', a', l⟩ := holds_step h a
      exact ⟨j, P', a', l.hd.trans b, Nat.le_trans c l.round⟩
    · exact ⟨j, P', a, b, c⟩
  · rcases N.fl _ _ _ m with m | m
    · obtain ⟨j, P, a, b, c, d⟩ := w.fl _ _ _ m
      obtain ⟨P', a', l⟩ := holds_step h a
      exact ⟨j, P', a', l.hd.trans b, (l.dead c).1, (l.dead c).2 ▸ d⟩
    · exact m
  · rcases N.sta _ _ _ _ m with m | ⟨j, _, P', _, a, _, b, c, _⟩
    · obtain ⟨j, P, a, b, c⟩ := w.sta _ _ _ _ m
      obtain ⟨P', a', l⟩ := holds_step h a
      exact ⟨j, P', a', (l.rdy b).1, (l.rdy b).2 _ c⟩
    · exact ⟨j, P', a, b, c⟩
  · rcases N.tag _ _ _ _ _ a with a | ⟨_, P, _, a1, _, _, a2, _, a3⟩ <;> rcases N.tag _ _ _ _ _ b with b | ⟨_, Q, _, b1, _, _, b2, _, b3⟩
    · exact (w.good rid i (one so)).1 _ _ _ _ _ a b
    · obtain ⟨_, X, x1, _, x3⟩ := w.tag _ _ _ _ _ a
      cases eq (one so) x1 b1; omega
    · obtain ⟨_, X, x1, _, x3⟩ := w.tag _ _ _ _ _ b
      cases eq (one so) x1 a1; omega
    · exact a3.trans b3.symm
  · rcases N.sta _ _ _ _ a with a | ⟨_, P, _, a1, _, a2, _, _, a3⟩ <;> rcases N.sta _ _ _ _ b with b | ⟨_, Q, _, b1, _, b2, _, _, b3⟩
    · exact (w.good rid i (one so)).2 _ _ _ a b
    · obtain ⟨_, X, x1, _, x3⟩ := w.sta _ _ _ _ a
      cases eq (one so) x1 b1; exact absurd x3 b2
    · obtain ⟨_, X, x1, _, x3⟩ := w.sta _ _ _ _ b
      cases eq (one so) x1 a1; exact absurd x3 a2
    · exact a3.trans b3.symm
theorem W.line (w : W U s) {rid i} (so : Sole s rid i) : OneLine U s rid i := by
  refine ⟨(w.good rid i so).1, fun _ _ _ a b => ?_, (w.good rid i so).2⟩
  obtain ⟨_, P, a1, a3, _, a2⟩ := w.fl _ _ _ a
  obtain ⟨_, Q, b1, b3, b2⟩ := w.tag _ _ _ _ _ b
  have := so _ _ _ _ a1 b1; subst this
  cases Option.some.inj (a1.1.symm.trans b1.1)
  rw [← a3] at a2; rw [← b3] at b2; omega
theorem same_draw {b : ISt K} (j : J U s b) (w : W U s) {rid i h h' P Q} (a : Holds s rid i h P) (c : Holds s rid i h' Q) :
    Q.p = P.p ∧ Q.nonce = P.nonce := by
  have mP := List.mem_of_getElem? a.1; have mQ := List.mem_of_getElem? c.1
  obtain ⟨ns, t1, n1⟩ := j.2 P mP rid a.2.2.1
  obtain ⟨ns', t2, n2⟩ := j.2 Q mQ rid c.2.2.1
  have e := j.1.pinj _ _ _ t2 t1
  injection e with e1 _ e3
  have ei : Q.i = P.i := c.2.2.2.trans a.2.2.2.symm
  refine ⟨by rw [(w.proc Q mQ).2.1, (w.proc P mP).2.1, e1, ei], ?_⟩
  rw [e1] at e3
  rw [← n1, ← n2, ei]
  exact List.map_inj_left.1 e3 _ (w.proc P mP).2.2
theorem borne {b : ISt K} (j : J U s b) (w : W U s) (g : HoldsGood U s) : Borne U s := fun hd rid L o bl => by
  obtain ⟨i, hi, h0, P0, a1, a2, _, a4, a5, un⟩ := g hd rid L o bl
  have H0 : Holds s rid i h0 P0 := ⟨a1, a2, a4, a5⟩
  refine ⟨i, hi, w.line fun h h' P Q x y => ?_⟩
  exact (un h P x.1 x.2.1 (same_draw j w H0 x).1 (same_draw j w H0 x).2).trans
    (un h' Q y.1 y.2.1 (same_draw j w H0 y).1 (same_draw j w H0 y).2).symm

theorem parties_len {c : Cmt} (h : c.N ≤ 128) : c.N ≤ c.parties.length := by
  have h1 : (List.range c.N).Nodup := List.nodup_range
  have h2 := h1.length_le_of_subset (l₂ := c.parties.map Fin.val) fun k hk =>
    List.mem_map.2 ⟨⟨k, by have := List.mem_range.1 hk; omega⟩,
      List.mem_filter.2 ⟨List.mem_finRange _, decide_eq_true (List.mem_range.1 hk)⟩, rfl⟩
  simpa using h2
theorem holds_of_few {T} (I : RInv U named T s) (f : FewHits U s) : HoldsGood U s := fun hd rid L o bl => by
  have pick : ∀ (l G : List Id), l.Nodup → l ⊆ L → l ⊆ G → (G.filter fun i => (U.par hd).C i ∨ ¬ GoodParty s hd rid i).length < l.length →
      ∃ i ∈ (U.par hd).hon L, GoodParty s hd rid i := fun l G nd sub sg lt => by
    have : ∃ i ∈ l, ¬ ((U.par hd).C i ∨ ¬ GoodParty s hd rid i) := Classical.byContradiction fun c => by
      have := nd.length_le_of_subset (l₂ := G.filter fun i => (U.par hd).C i ∨ ¬ GoodParty s hd rid i) fun i hi =>
        List.mem_filter.2 ⟨sg hi, decide_eq_true (Classical.byContradiction fun x => c ⟨i, hi, x⟩)⟩
      omega
    obtain ⟨i, hi, x⟩ := this
    exact ⟨i, List.mem_filter.2 ⟨sub hi, by simpa using fun y => x (.inl y)⟩, Classical.byContradiction fun y => x (.inr y)⟩
  obtain ⟨i0, h0⟩ := List.exists_mem_of_ne_nil _ o.1
  have ok : HeadOk U hd := I.heads hd rid i0 (o.2.imp (fun ⟨r, th, a⟩ => ⟨r, th, a i0 h0⟩) fun a => a i0 h0)
  rcases f hd rid o with lt | ⟨k, lt⟩
  · obtain ⟨l, nd, _, le, m⟩ := ok.crew bl
    refine pick (l.map oldId) _ (List.Pairwise.map _ (fun _ _ n e => n (oldId_inj e)) nd) (fun x hx => ?_) (fun x hx => ?_)
      (by rw [List.length_map]; exact Nat.lt_of_lt_of_le lt le) <;> obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
    · exact (m j hj).1
    · exact (m j hj).2
  · have e : L = (U.par hd).places := by unfold Supports at bl; rwa [if_neg (by rw [k]; exact fun e => nomatch e)] at bl
    have eN : (U.par hd).N = (U.com hd.newDesc).parties.map newId := if_pos k
    refine pick (U.par hd).N _ ?_ (e ▸ List.subset_append_right _ _) (List.Subset.refl _) (Nat.lt_of_lt_of_le lt ?_)
    · rw [eN]
      exact List.Pairwise.map _ (fun a b n e => n (Fin.ext (by have := congrArg (·.val) e; simp only [newId] at this; omega)))
        ((List.nodup_finRange 128).filter _)
    · have a := U.fit hd.newDesc; have b := U.fit2 hd.newDesc; have := parties_len a.2.2.1
      rw [eN, List.length_map]; omega

theorem prem_le {σ : Type} (st : Step σ (BQ K) (BA K)) (z : σ) {a b : Prop} (h : a → b) (X : BP K Bool) :
    (((if a then X else .ret false : BP K Bool).run st z).E fun r => ind r.1) ≤
      ((if b then X else .ret false : BP K Bool).run st z).E fun r => ind r.1 := by
  split
  · next c => rw [if_pos (h c)]; exact Rat.le_refl
  · simp only [run, E_pure, ind_false]; exact E_nonneg _ fun _ => ind_nonneg _
end E2E.SK.G

namespace E2E.RO
open Skel Skel.Dist SK SK.N SK.L SK.G
theorem hopGood (K : Kem1) : StmtGood K := fun cd U cap np nk cm named α A fin => by
  refine ⟨?_, fun S => ?_⟩ <;> unfold rplay rprog <;> refine E_mono _ fun E => ?_ <;> rw [Pr_out_bind, Pr_out_bind]
  · refine E_mono_supp fun v hv => ?_
    exact (Hr.via (I := fun s (σ : (boxISys K cd nk cm true false).σ) => J U s σ.1 ∧ W U s) (fun s q σ ⟨a, b⟩ =>
      (step_hr cap E np s a q).mono fun r t ⟨x, _, z, _⟩ => ⟨z, (b.wake q).step x⟩) (A E) {} v
      ⟨⟨inv_init hv, fun _ h => nomatch h⟩, W.init⟩).E_le fun x t ⟨a, b⟩ => prem_le _ _ (borne a b) _
  · exact E_mono _ fun v => (rinv_all cap E np (A E)).E_le _ _ fun x t I => prem_le _ _ (holds_of_few I) _

end E2E.RO
