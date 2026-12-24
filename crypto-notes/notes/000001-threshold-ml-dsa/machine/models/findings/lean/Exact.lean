import Outage
/-! The count of failed sets with honest silences, with the skew bound on pairs as its first term. -/
namespace Moulin.Ident
open Classical

variable {N : Nat}

/-- m failures, each with a pair of D or a single party of O that its left-out set misses and all later ones meet. -/
def Skew (e : Nat) (O : PSet N) (D : List (Pair N)) (m : Nat) : Prop :=
  ∃ L : List (Pair N × PSet N), L.length = m ∧ (∀ a ∈ L, card a.2 ≤ e) ∧ (∀ a ∈ L, meets a.2 a.1 = false) ∧
    L.Pairwise (fun earlier later => meets later.2 earlier.1 = true) ∧
    ∀ a ∈ L, (a.1.1 = a.1.2 ∧ O a.1.1 = true) ∨ a.1 ∈ D

theorem Skew.nil (e : Nat) (O : PSet N) (D) : Skew e O D 0 := ⟨[], rfl, by simp, by simp, by simp, by simp⟩

theorem Skew.mono {e : Nat} {O O' : PSet N} {D ex m} (h : Skew e O D m) (hO : Sub O O') : Skew e O' (D ++ ex) m := by
  obtain ⟨L, a, b, c, d, r⟩ := h
  refine ⟨L, a, b, c, d, fun x hx => ?_⟩
  rcases r x hx with ⟨r1, r2⟩ | r1
  · exact Or.inl ⟨r1, hO _ r2⟩
  · exact Or.inr (by simp [r1])

theorem recorded_meets {O X : PSet N} {D} (hO : Sub O X) (hD : Covers X D) {p : Pair N}
    (h : (p.1 = p.2 ∧ O p.1 = true) ∨ p ∈ D) : meets X p = true := by
  rcases h with ⟨_, r⟩ | r
  · simp [meets, hO _ r]
  · exact hD _ r

theorem Skew.snoc {e : Nat} {O O' X : PSet N} {D ex m} (h : Skew e O D m) (hO : Sub O O') (hX : Sub O X)
    (hD : Covers X D) (hc : card X ≤ e) {A : Pair N} (hA : meets X A = false)
    (hr : (A.1 = A.2 ∧ O' A.1 = true) ∨ A ∈ D ++ ex) : Skew e O' (D ++ ex) (m + 1) := by
  obtain ⟨L, a, b, c, d, r⟩ := h
  refine ⟨L ++ [(A, X)], by simp [a], ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact b x hx
    · simp only [List.mem_singleton] at hx; subst hx; exact hc
  · intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact c x hx
    · simp only [List.mem_singleton] at hx; subst hx; exact hA
  · refine List.pairwise_append.2 ⟨d, by simp, fun x hx y hy => ?_⟩
    simp only [List.mem_singleton] at hy; subst hy
    exact recorded_meets hX hD (r x hx)
  · intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · rcases r x hx with ⟨r1, r2⟩ | r1
      · exact Or.inl ⟨r1, hO _ r2⟩
      · exact Or.inr (by simp [r1])
    · simp only [List.mem_singleton] at hx; subst hx; exact hr

theorem Skew.le {e : Nat} {O C : PSet N} {D m} (h : Skew e O D m) (hO : Sub O C) (hD : Covers C D)
    (hc : card C ≤ e) : m + 1 ≤ binom2 (e + 2) := by
  obtain ⟨L, a, b, c, d, r⟩ := h
  have := skew_pairs e L b c d C hc (fun x hx => recorded_meets hO hD (r x hx))
  have e1 : (e + 2) * (e + 2 - 1) = (e + 1) * (e + 2) := Nat.mul_comm _ _
  simp only [binom2, e1]; omega

theorem before_outage (C : PSet N) (R z : List (Fin N)) (hR : R.Nodup) (hzn : z.Nodup)
    (hd : ∀ x ∈ z, x ∉ R.takeWhile C) :
    ((z.reverse ++ R.filter (fun x => decide (x ∉ z))).dropWhile C).length ≤
      phi3 C R + (z.filter (fun x => !C x)).length + card C := by
  have h1 : ((z.reverse ++ R.filter (fun x => decide (x ∉ z))).dropWhile C).length ≤ z.length + R.length := by
    have a := (List.dropWhile_sublist C (l := z.reverse ++ R.filter (fun x => decide (x ∉ z)))).length_le
    have b := List.length_filter_le (fun x => decide (x ∉ z)) R
    simp only [List.length_append, List.length_reverse] at a; omega
  have h2 : (R.takeWhile C).length + (R.dropWhile C).length = R.length := by
    rw [← List.length_append, List.takeWhile_append_dropWhile]
  have htw : (R.takeWhile C).Nodup := List.Nodup.sublist (List.takeWhile_sublist C) hR
  have h4 := card_diff_add (a := C) (b := ofList (R.takeWhile C)) (fun x hx => mem_takeWhile (by simpa [ofList] using hx))
  rw [card_ofList_nodup _ htw] at h4
  have h5 : (z.filter C).length ≤ card (diff C (ofList (R.takeWhile C))) :=
    length_nodup_le (List.Nodup.sublist List.filter_sublist hzn) (fun x hx => by
      have := List.mem_filter.1 hx
      simp [diff, ofList, this.2, hd x this.1])
  have h6 : z.length = (z.filter C).length + (z.filter (fun x => !C x)).length := by
    rw [List.length_eq_countP_add_countP C, List.countP_eq_length_filter, List.countP_eq_length_filter]
    congr 2; apply List.filter_congr; intro x _; cases C x <;> simp
  simp only [phi3]; omega

theorem tail_pop (C : PSet N) (R : List (Fin N)) (x : Fin N) (h : ∃ y ∈ R ++ [x], C y = false) :
    (R ++ [x]).takeWhile C = R.takeWhile C ∧ ((R ++ [x]).dropWhile C).length = (R.dropWhile C).length + 1 := by
  induction R with
  | nil => obtain ⟨y, hy, hc⟩ := h; simp at hy; subst hy; simp [hc]
  | cons a R ih =>
    cases ha : C a
    · simp [ha]
    · obtain ⟨y, hy, hc⟩ := h
      have : y ∈ R ++ [x] := by
        rcases List.mem_cons.1 hy with e | e
        · subst e; simp [ha] at hc
        · exact e
      have := ih ⟨y, this, hc⟩
      simp [ha, this.1, this.2]

/-- The three kinds of failure with a finding: something is added, the queue loses its front, or suspects are spent. -/
theorem step_kinds {P : Params} {wd : World N} (hT : 2 * P.f + 1 ≤ P.T) (hN : P.T ≤ N)
    (hf : card wd.C ≤ P.f) (hC : card wd.C ≤ P.e N) {t pl k fd u}
    (hi : Inv0 P wd t) (hsp : IsEmpty t.Susp ∨ t.psi ≤ P.j0 N) (hp : PlanOK P t pl k)
    (hs : Sound wd pl fd) (hh : HasFinding fd) (hn : Notes P t pl fd u) :
    Sub t.Id u.Id ∧ (∃ ex, u.Disp = t.Disp ++ ex) ∧ phi2 P u ≤ phi2 P t ∧
    ((u.Late = (note1 P t fd).Late ∧ (fd.silent ≠ [] ∨
        ∃ A : Pair N, meets pl.X A = false ∧ ((A.1 = A.2 ∧ u.Id A.1 = true) ∨ A ∈ u.Disp))) ∨
      (∃ x, t.Late.reverse = u.Late.reverse ++ [x] ∧ ∃ y ∈ u.Late.reverse ++ [x], wd.C y = false) ∨
      (u.Late = t.Late ∧ phi2 P u + 1 ≤ phi2 P t)) := by
  obtain ⟨ex, h1⟩ := note1_ok hf hi hp hs
  have hst := notes_notStuck hT hN hf hC hi hp hs hn
  have diffW : diff pl.W t.Id = pl.W := by
    funext x; have a := hp.SX x; have b := hp.WS x; have c := hp.IdX x
    simp only [diff]; cases h1 : pl.W x <;> cases h2 : t.Id x <;> simp_all
  have hS : card t.Susp ≤ P.j0 N := by
    rcases hsp with h | h
    · rw [card_eq_zero_iff.2 h]; omega
    · have : card t.Susp ≤ card t.O1 := card_mono (fun x hx => by simp [State.O1, union, hx])
      rw [State.psi_eq] at h; omega
  cases hn with
  | noList hL =>
    refine ⟨h1.idSub, ⟨ex, h1.disp⟩, phi2_le rfl rfl h1.idSub, Or.inl ⟨rfl, ?_⟩⟩
    rcases hh with h | h | h | h
    · exact Or.inl h
    · obtain ⟨p, hp'⟩ := List.exists_mem_of_ne_nil _ (h1.exNe h)
      obtain ⟨q1, q2, _, _⟩ := h1.exS p hp'
      exact Or.inr ⟨p, by simp [meets, hp.SX _ q1, hp.SX _ q2], Or.inr (by rw [h1.disp]; simp [hp'])⟩
    · have : ∃ x, fd.cheaters x = true := Classical.byContradiction fun hn => h fun x => by
        cases e : fd.cheaters x
        · rfl
        · exact absurd ⟨x, e⟩ hn
      obtain ⟨x, hx⟩ := this
      exact Or.inr ⟨(x, x), by simp [meets, hp.SX x (hs.cheaters x hx).1], Or.inl ⟨rfl, by simp [note1, union, hx]⟩⟩
    · simp [hL] at h
  | stop L Id' r hL hJ hr =>
    have hI : Sub t.Id Id' := fun x hx => (judge_sub hJ).1 x (h1.idSub x hx)
    refine ⟨hI, ⟨ex, h1.disp⟩, phi2_le rfl rfl hI, Or.inl ⟨rfl, Or.inr ?_⟩⟩
    rw [(note1_list hi hs hL).1] at hJ
    have hg : Grew t.Id Id' := by
      apply Classical.byContradiction; intro hg
      rcases hr with hr | hr
      · obtain ⟨_, h | ⟨w, e, _⟩⟩ := judge_first hJ hg
        · obtain ⟨w, hw, hw'⟩ := (hs.list L hL).2.2.2.2
          have := h.2 w hw
          rw [diffW] at this
          exact hw' this
        · simp [hr] at e
      · exact hg hr
    obtain ⟨x, a, b⟩ := hg
    have w : pl.W x = true := by
      have := (judge_sub hJ).2 x a
      simpa [union, b] using this
    exact ⟨(x, x), by simp [meets, hp.SX x (hp.WS x w)], Or.inl ⟨rfl, a⟩⟩
  | pop L Id' w x rest hL hJ hg hw hl =>
    obtain ⟨e1, _, e3, e4⟩ := open_facts hi hs hL hJ hg
    have e := note1_list hi hs hL
    rw [e.2.2] at hl
    have hI : Sub t.Id Id' := by rw [e1]; exact fun _ h => h
    refine ⟨hI, ⟨ex, h1.disp⟩, phi2_le rfl rfl hI, Or.inr (Or.inl ⟨x, by simp [hl], ?_⟩)⟩
    apply Classical.byContradiction; intro hno
    refine e4 (passes_wide hT hN hf hi hp hw (B' := wd.C) (fun _ h => h) hC (fun y hy => ?_) L e3)
    have := addLate_sub _ _ _ _ y hy
    simp only [union, ofList, hi.wideSusp hw y, Bool.or_false, Bool.or_eq_true, decide_eq_true_eq] at this
    rcases this with h | h
    · exact hi.idC y h
    · cases c : wd.C y
      · exact absurd ⟨y, by simpa [hl] using h, c⟩ hno
      · rfl
  | setStuck => simp at hst
  | suspect L Id' w p hL hJ hg hw hd =>
    obtain ⟨e1, e2, e3, e4⟩ := open_facts hi hs hL hJ hg
    have e := note1_list hi hs hL
    have ns : ¬ Settled P t := fun h => by
      rcases h with h | h
      · simp [hw] at h
      · exact e4 (passes_half hT hN hf hi hp h L e3)
    rw [diffW] at e2
    obtain ⟨x, hx⟩ := off_nonempty hd.1 e2.notFit
    have a0 : card t.Susp + 1 ≤ card (union t.Susp (off pl.W p w)) :=
      card_lt_of_sub (fun y hy => by simp [union, hy]) x (by simp [union, hx]) (by
        simp only [off, Bool.and_eq_true] at hx
        have a := hp.SX x (hp.WS x hx.1); have b := hp.SuspX x
        cases h : t.Susp x <;> simp_all)
    have a2 : phi2 P { note1 P t fd with Id := Id', Susp := union t.Susp (off pl.W p w) } + 1 ≤ phi2 P t := by
      simp only [phi2, ns, if_false]; split <;> omega
    exact ⟨by rw [e1]; exact fun _ h => h, ⟨ex, h1.disp⟩, by omega, Or.inr (Or.inr ⟨e.2.2, a2⟩)⟩
  | widen L Id' w hL hJ hg hw hd =>
    obtain ⟨e1, e2, e3, e4⟩ := open_facts hi hs hL hJ hg
    have e := note1_list hi hs hL
    have ns : ¬ Settled P t := fun h => by
      rcases h with h | h
      · simp [hw] at h
      · exact e4 (passes_half hT hN hf hi hp h L e3)
    have a2 : phi2 P { note1 P t fd with Id := Id', wide := true, Susp := emp } + 1 ≤ phi2 P t := by
      have s' : Settled P { note1 P t fd with Id := Id', wide := true, Susp := emp } := Or.inl rfl
      simp only [phi2, ns, s', if_false, if_true]; omega
    exact ⟨by rw [e1]; exact fun _ h => h, ⟨ex, h1.disp⟩, by omega, Or.inr (Or.inr ⟨e.2.2, a2⟩)⟩

/-- the identified parties and the cheaters at the end of the queue -/
def held (C : PSet N) (s : State N) : PSet N := union s.Id (ofList (s.Late.reverse.takeWhile C))

/-- Two counts: one on pairs and identified parties, and one that adds the silent cheaters since the last honest silence. -/
def Count (P : Params) (C : PSet N) (s : State N) (n h : Nat) : Prop :=
  s.Late.Nodup ∧
  (∃ m, Skew (P.e N) s.Id s.Disp m ∧
    n + phi2 P s + phi3 C s.Late.reverse ≤ m + P.j0 N + 1 + card C + (2 * card C + 2) * h) ∧
  (∃ m, Skew (P.e N) (held C s) s.Disp m ∧
    n + phi2 P s + (s.Late.reverse.dropWhile C).length ≤ m + P.j0 N + 1 + (2 * card C + 2) * h)

theorem Count.choose1 {P : Params} {C : PSet N} {s n h} (c : Count P C s n h) : Count P C (choose1 P s) n h := by
  have a := mu_choose1 P C s
  simp only [mu, phi1, choose1_Id, choose1_Disp, choose1_Late] at a
  obtain ⟨c0, ⟨m0, c1, c2⟩, ⟨m1, c3, c4⟩⟩ := c
  simp only [Count, held, choose1_Id, choose1_Disp, choose1_Late]
  exact ⟨c0, ⟨m0, c1, by omega⟩, ⟨m1, c3, by omega⟩⟩

theorem Count.step {P : Params} {wd : World N} (hT : 2 * P.f + 1 ≤ P.T) (hN : P.T ≤ N)
    (hf : card wd.C ≤ P.f) (hC : card wd.C ≤ P.e N) {t pl k fd u n h}
    (hi : Inv0 P wd t) (hsp : IsEmpty t.Susp ∨ t.psi ≤ P.j0 N) (hp : PlanOK P t pl k)
    (hs : Sound wd pl fd) (hz : fd.silent.Nodup) (hh : HasFinding fd) (hn : Notes P t pl fd u)
    (c : Count P wd.C t n h) : Count P wd.C u (n + 1) (h + honestSilent wd.C fd) := by
  obtain ⟨c0, ⟨m0, c1, c2⟩, ⟨m1, c3, c4⟩⟩ := c
  obtain ⟨hI, ⟨ex, hD⟩, h2, kind⟩ := step_kinds hT hN hf hC hi hsp hp hs hh hn
  refine ⟨(mu_step hT hN hf hC hi hsp hp c0 hs hz hh hn).1, ?_⟩
  have tl := tail_in_X hC hi hsp hp
  have hX : Sub (held wd.C t) pl.X := fun x hx => by
    simp only [held, union, ofList, Bool.or_eq_true, decide_eq_true_eq] at hx
    rcases hx with hx | hx
    · exact hp.IdX x hx
    · exact tl x hx
  have idH : Sub u.Id (held wd.C u) := fun x hx => by simp [held, union, hx]
  have keep : (∀ x ∈ t.Late.reverse.takeWhile wd.C, x ∈ u.Late.reverse.takeWhile wd.C) →
      Sub (held wd.C t) (held wd.C u) := fun a x hx => by
    simp only [held, union, ofList, Bool.or_eq_true, decide_eq_true_eq] at hx ⊢
    rcases hx with hx | hx
    · exact Or.inl (hI x hx)
    · exact Or.inr (a x hx)
  rw [hD, Nat.mul_add (2 * card wd.C + 2)]
  rcases kind with ⟨eL, new⟩ | ⟨x, eL, hon⟩ | ⟨eL, less⟩
  · have e3 : u.Late.reverse = fd.silent.reverse ++ t.Late.reverse.filter (fun x => decide (x ∉ fd.silent)) := by
      rw [eL]; exact late_reverse _ _
    have hdis : ∀ x ∈ fd.silent, x ∉ t.Late.reverse.takeWhile wd.C := fun x hx h => by
      have := hp.SX x (hs.silent x hx).1; rw [tl x h] at this; simp at this
    by_cases hon : honestSilent wd.C fd = 0
    · have hall : ∀ x ∈ fd.silent, wd.C x = true := fun x hx => by
        have := List.eq_nil_of_length_eq_zero hon
        rw [List.filter_eq_nil_iff] at this
        simpa using this x hx
      have hall' : ∀ x ∈ fd.silent.reverse, wd.C x = true := fun x hx => hall x (List.mem_reverse.1 hx)
      have a3 := phi3_corrupt wd.C t.Late.reverse fd.silent hall hdis
      have a4 := dropWhile_filter_le wd.C (fun x => decide (x ∉ fd.silent)) t.Late.reverse
      have a5 : (u.Late.reverse.dropWhile wd.C).length ≤ (t.Late.reverse.dropWhile wd.C).length := by
        rw [e3, List.dropWhile_append_of_pos hall']; exact a4
      have sub := keep (fun x hx => by
        rw [e3, List.takeWhile_append_of_pos hall']
        exact List.mem_append.2 (Or.inr (mem_takeWhile_filter _ _ _ hx (by
          simp only [decide_eq_true_eq]; exact fun h => hdis x h hx))))
      rw [← e3] at a3
      rcases new with new | ⟨A, n1, n2⟩
      · obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ new
        have := List.length_pos_iff.2 new
        refine ⟨⟨m0, c1.mono hI, by omega⟩, ⟨m1 + 1, c3.snoc (A := (y, y)) sub hX hp.covers hp.cardX
          (by simp [meets, hp.SX y (hs.silent y hy).1]) (Or.inl ⟨rfl, ?_⟩), by omega⟩⟩
        simp only [held, union, ofList, Bool.or_eq_true, decide_eq_true_eq]
        right; rw [e3, List.takeWhile_append_of_pos hall']; simp [hy]
      · rw [hD] at n2
        refine ⟨⟨m0 + 1, c1.snoc hI hp.IdX hp.covers hp.cardX n1 n2, by omega⟩,
          ⟨m1 + 1, c3.snoc sub hX hp.covers hp.cardX n1 ?_, by omega⟩⟩
        rcases n2 with ⟨a, b⟩ | a
        · exact Or.inl ⟨a, idH _ b⟩
        · exact Or.inr a
    · have nd : t.Late.reverse.Nodup := List.pairwise_reverse.2 (c0.imp (fun h => h.symm))
      have a3 := phi3_outage wd.C t.Late.reverse fd.silent nd hz hdis
      have a4 := before_outage wd.C t.Late.reverse fd.silent nd hz hdis
      rw [← e3] at a3 a4
      obtain ⟨h', e'⟩ : ∃ h', honestSilent wd.C fd = h' + 1 := ⟨honestSilent wd.C fd - 1, by omega⟩
      have e'' := e'
      simp only [honestSilent] at e''
      rw [e''] at a3 a4
      rw [e']
      have : (2 * card wd.C + 2) * (h' + 1) = (2 * card wd.C + 1) * h' + h' + 2 * card wd.C + 2 := by grind
      exact ⟨⟨m0, c1.mono hI, by omega⟩, ⟨m0, c1.mono (fun x hx => idH x (hI x hx)), by omega⟩⟩
  · have a1 := tail_pop wd.C u.Late.reverse x hon
    have a2 := phi3_pop wd.C u.Late.reverse x hon
    rw [← eL] at a1 a2
    exact ⟨⟨m0, c1.mono hI, by omega⟩, ⟨m1, c3.mono (keep (fun y hy => a1.1 ▸ hy)), by omega⟩⟩
  · rw [eL]
    exact ⟨⟨m0, c1.mono hI, by omega⟩, ⟨m1, c3.mono (keep (fun y hy => eL ▸ hy)), by omega⟩⟩

theorem outage_exact {P : Params} {C : PSet N} (hT : 2 * P.f + 1 ≤ P.T) (hN : P.T ≤ N)
    (hf : card C ≤ P.f) (hC : card C ≤ P.e N) {s n h} (r : RunH P C s n h) :
    n ≤ binom2 (P.e N + 2) + P.j0 N + (2 * card C + 2) * h := by
  have key : Count P C s n h := by
    induction r with
    | init =>
      have a2 : phi2 P (State.init : State N) ≤ P.j0 N + 1 := by simp only [phi2]; split <;> omega
      have a3 : phi3 C ([] : List (Fin N)) ≤ card C := by
        simp only [phi3, List.dropWhile_nil, List.length_nil, Nat.zero_add]
        exact card_mono (fun x hx => by simp only [diff, Bool.and_eq_true] at hx; exact hx.1)
      have a4 : (State.init : State N).Late.reverse = [] := rfl
      exact ⟨by simp [State.init], ⟨0, Skew.nil _ _ _, by rw [a4]; omega⟩,
        ⟨0, Skew.nil _ _ _, by rw [a4]; simp only [List.dropWhile_nil, List.length_nil]; omega⟩⟩
    | finding fd hr hc hs hz hh hn ih =>
      obtain ⟨k, hp⟩ := hc.planOK
      have e := hc.eq_choose1
      subst e
      exact Count.step (wd := anyLate C) hT hN hf hC (hr.run.inv0 hf).choose1 (choose1_susp _ _) hp hs hz hh hn ih.choose1
    | noFinding hr hc hn ih =>
      have e := hc.eq_choose1
      subst e
      rw [notes_none (hr.run.inv0 hf).choose1 hn]
      exact ih.choose1
    | retire _ hc ih => rw [hc.eq_choose1]; exact ih.choose1
    | signed _ ih => exact ih
  obtain ⟨_, _, m, a, b⟩ := key
  have i := r.run.inv0 (wd := anyLate C) hf
  have := a.le (C := C) (fun x hx => by
    simp only [held, union, ofList, Bool.or_eq_true, decide_eq_true_eq] at hx
    rcases hx with hx | hx
    · exact i.idC x hx
    · exact mem_takeWhile hx) (fun p hp => (i.pairs p hp).2) hC
  omega

theorem exact_values : binom2 ((majority 17).e 25 + 2) + (majority 17).j0 25 = 49 ∧
    binom2 ((majority 67).e 100 + 2) + (majority 67).j0 100 = 611 ∧
    binom2 ((majority 86).e 128 + 2) + (majority 86).j0 128 = 967 := by decide

#print axioms outage_exact
#print axioms exact_values

end Moulin.Ident
