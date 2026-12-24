import Main
namespace Moulin.Ident
open Classical

variable {N : Nat}

def wsum (g : Fin N → Nat) : Nat := ((List.finRange N).map g).sum

theorem sum_map_le {α} (l : List α) (g h : α → Nat) (H : ∀ x, g x ≤ h x) : (l.map g).sum ≤ (l.map h).sum := by
  induction l with
  | nil => simp
  | cons a l ih => have := H a; simp; omega

theorem sum_map_lt {α} (l : List α) (g h : α → Nat) (H : ∀ x, g x ≤ h x) (y) (hy : y ∈ l) (hl : g y < h y) :
    (l.map g).sum < (l.map h).sum := by
  induction l with
  | nil => simp at hy
  | cons a l ih =>
    have := H a; have := sum_map_le l g h H
    rcases List.mem_cons.1 hy with e | e
    · subst e; simp; omega
    · have := ih e; simp; omega

theorem sum_map_ite {α} (l : List α) (c : α → Bool) (k : Nat) :
    (l.map (fun x => if c x then k else 0)).sum = l.countP c * k := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.map_cons, List.sum_cons, ih, List.countP_cons]; cases c a <;> simp [Nat.add_mul]; omega

def phi1 (f : Nat) (C : PSet N) (s : State N) : Nat :=
  wsum (fun x => if C x && !s.Id x then f + 1 - degree s.Disp x else 0)
noncomputable def phi2 (P : Params) (s : State N) : Nat := if Settled P s then 0 else P.j0 N + 1 - card s.Susp
def phi3 (C : PSet N) (R : List (Fin N)) : Nat :=
  (R.dropWhile C).length + card (diff C (ofList (R.takeWhile C)))
noncomputable def mu (P : Params) (C : PSet N) (s : State N) : Nat :=
  phi1 P.f C s + phi2 P s + phi3 C s.Late.reverse

theorem mem_takeWhile {α} {q : α → Bool} {l : List α} {x} (h : x ∈ l.takeWhile q) : q x = true :=
  List.all_eq_true.1 List.all_takeWhile x h

theorem dropWhile_filter_le {α} (q p : α → Bool) (l : List α) :
    ((l.filter p).dropWhile q).length ≤ (l.dropWhile q).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h1 : ((l.filter p).dropWhile q).length ≤ l.length :=
      Nat.le_trans (List.dropWhile_sublist q).length_le (List.length_filter_le _ _)
    have h2 := List.length_filter_le p l
    rw [List.filter_cons]
    cases hp : p a <;> cases hq : q a <;> simp [hq] <;> omega

theorem mem_takeWhile_filter {α} (q p : α → Bool) (l : List α) {x} (h : x ∈ l.takeWhile q) (hp : p x = true) :
    x ∈ (l.filter p).takeWhile q := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rw [List.takeWhile_cons] at h
    cases hq : q a
    · simp [hq] at h
    · simp only [hq, if_true] at h
      rw [List.filter_cons]
      rcases List.mem_cons.1 h with e | e
      · subst e; simp [hp, hq]
      · cases hpa : p a
        · simpa using ih e
        · simp [hq, ih e]

theorem late_reverse (l z : List (Fin N)) :
    (l.filter (fun x => decide (x ∉ z)) ++ z).reverse = z.reverse ++ l.reverse.filter (fun x => decide (x ∉ z)) := by
  simp [List.filter_reverse]

theorem phi3_corrupt (C : PSet N) (R z : List (Fin N)) (hz : ∀ x ∈ z, C x = true)
    (hd : ∀ x ∈ z, x ∉ R.takeWhile C) :
    phi3 C (z.reverse ++ R.filter (fun x => decide (x ∉ z))) + min z.length 1 ≤ phi3 C R := by
  have hz' : ∀ x ∈ z.reverse, C x = true := fun x hx => hz x (List.mem_reverse.1 hx)
  simp only [phi3, List.takeWhile_append_of_pos hz', List.dropWhile_append_of_pos hz']
  have h1 := dropWhile_filter_le C (fun x => decide (x ∉ z)) R
  have hsub : Sub (diff C (ofList (z.reverse ++ (R.filter (fun x => decide (x ∉ z))).takeWhile C)))
      (diff C (ofList (R.takeWhile C))) := by
    intro x hx
    simp only [diff, ofList, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.mem_append,
      List.mem_reverse, not_or] at hx ⊢
    exact ⟨hx.1, fun h => hx.2.2 (mem_takeWhile_filter _ _ _ h (by simpa using hx.2.1))⟩
  cases z with
  | nil => have := card_mono hsub; simp at *; omega
  | cons y z =>
    have := card_lt_of_sub hsub y (by simp [diff, ofList, hz y (by simp), hd y (by simp)]) (by simp [diff, ofList])
    simp only [List.length_cons] at *; omega

theorem length_nodup_le {l : List (Fin N)} (h : l.Nodup) {a : PSet N} (ha : ∀ x ∈ l, a x = true) :
    l.length ≤ card a := by
  rw [← card_ofList_nodup l h]; exact card_mono (fun x hx => ha x (by simpa [ofList] using hx))

theorem phi3_outage (C : PSet N) (R z : List (Fin N)) (hR : R.Nodup) (hzn : z.Nodup)
    (hd : ∀ x ∈ z, x ∉ R.takeWhile C) :
    phi3 C (z.reverse ++ R.filter (fun x => decide (x ∉ z))) ≤
      phi3 C R + (z.filter (fun x => !C x)).length + 2 * card C := by
  have h1 : ((z.reverse ++ R.filter (fun x => decide (x ∉ z))).dropWhile C).length ≤ z.length + R.length := by
    have a := (List.dropWhile_sublist C (l := z.reverse ++ R.filter (fun x => decide (x ∉ z)))).length_le
    have b := List.length_filter_le (fun x => decide (x ∉ z)) R
    simp only [List.length_append, List.length_reverse] at a; omega
  have h2 : (R.takeWhile C).length + (R.dropWhile C).length = R.length := by
    rw [← List.length_append, List.takeWhile_append_dropWhile]
  have h3 : ∀ a : PSet N, card (diff C a) ≤ card C := fun a => card_mono (fun x hx => by
    simp only [diff, Bool.and_eq_true] at hx; exact hx.1)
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
  have := h3 (ofList ((z.reverse ++ R.filter (fun x => decide (x ∉ z))).takeWhile C))
  simp only [phi3]; omega

theorem phi3_pop (C : PSet N) (R : List (Fin N)) (x : Fin N) (h : ∃ y ∈ R ++ [x], C y = false) :
    phi3 C R + 1 ≤ phi3 C (R ++ [x]) := by
  have : (R ++ [x]).takeWhile C = R.takeWhile C ∧ ((R ++ [x]).dropWhile C).length = (R.dropWhile C).length + 1 := by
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
  simp only [phi3, this.1, this.2]; omega

theorem addLate_prefix {e : Nat} {D : List (Pair N)} {Z O : PSet N} (hZ : Covers Z D) (he : card Z ≤ e)
    (r1 r2 : List (Fin N)) (hO : Sub (union O (ofList r1)) Z) : Sub (ofList r1) (addLate e D O (r1 ++ r2)) := by
  induction r1 generalizing O with
  | nil => intro x hx; simp [ofList] at hx
  | cons i r ih =>
    have e1 : union (union O (single i)) (ofList r) = union O (ofList (i :: r)) := by
      funext x; simp [union, single, ofList, Bool.or_assoc]
    have hf : Fits e D (union O (single i)) := fits_of_cover hZ (fun x hx => hO x (by
      rw [← e1]; simp only [union] at hx ⊢; simp [hx])) he
    simp only [List.cons_append, addLate, hf, if_true]
    intro x hx
    simp only [ofList, List.mem_cons, decide_eq_true_eq] at hx
    rcases hx with hx | hx
    · exact sub_addLate _ _ _ _ x (by simp [union, single, hx])
    · exact ih (by rw [e1]; exact hO) x (by simpa [ofList] using hx)

theorem tail_in_X {P : Params} {wd : World N} (hC : card wd.C ≤ P.e N) {t pl k} (hi : Inv0 P wd t)
    (hsp : IsEmpty t.Susp ∨ t.psi ≤ P.j0 N) (hp : PlanOK P t pl k) :
    ∀ x ∈ t.Late.reverse.takeWhile wd.C, pl.X x = true := by
  intro x hx
  apply hp.O2X
  rw [State.O2, ← List.takeWhile_append_dropWhile (p := wd.C) (l := t.Late.reverse)]
  rcases hsp with hs | hs
  · refine addLate_prefix (Z := wd.C) (fun p hp => (hi.pairs p hp).2) hC _ _ (fun y hy => ?_) x (by simpa [ofList] using hx)
    simp only [union, ofList, hs y, Bool.or_false, Bool.or_eq_true, decide_eq_true_eq] at hy
    rcases hy with h | h
    · exact hi.idC y h
    · exact mem_takeWhile h
  · refine addLate_prefix (covers_apartB t.O1 t.Disp) (by have := card_O1_apart t; have := two_j0_le_e P N; omega)
      _ _ (fun y hy => ?_) x (by simpa [ofList] using hx)
    simp only [union, ofList, State.O1, Bool.or_eq_true, decide_eq_true_eq] at hy ⊢
    rcases hy with (h | h) | h
    · simp [h]
    · simp [h]
    · have := List.mem_reverse.1 (List.takeWhile_subset _ h); simp [this]

theorem degree_mono (D ex : List (Pair N)) (x) : degree D x ≤ degree (D ++ ex) x :=
  card_mono (fun y hy => by rw [List.any_append]; simp [hy])

theorem phi1_le {f : Nat} {C : PSet N} {t u : State N} {ex} (hd : u.Disp = t.Disp ++ ex) (hI : Sub t.Id u.Id) (x) :
    (if C x && !u.Id x then f + 1 - degree u.Disp x else 0) ≤
      (if C x && !t.Id x then f + 1 - degree t.Disp x else 0) := by
  have a := degree_mono t.Disp ex x; have b := hI x
  rw [hd]
  cases C x <;> cases h1 : t.Id x <;> cases h2 : u.Id x <;> simp_all <;> omega

theorem phi2_le {P : Params} {t u : State N} (hs : u.Susp = t.Susp) (hw : u.wide = t.wide) (hI : Sub t.Id u.Id) :
    phi2 P u ≤ phi2 P t := by
  have := card_mono hI
  by_cases h : Settled P t
  · have h' : Settled P u := by
      rcases h with h | h
      · exact Or.inl (hw ▸ h)
      · exact Or.inr (by omega)
    simp [phi2, h']
  · simp only [phi2, h, hs, if_false]; split <;> omega

theorem mu_choose1 (P : Params) (C : PSet N) (s : State N) : mu P C (choose1 P s) ≤ mu P C s := by
  have : phi2 P (choose1 P s) ≤ phi2 P s := by
    simp only [phi2, Settled, choose1_Id]
    by_cases hh : P.f ≤ 2 * card s.Id
    · simp [hh]
    · rcases choose1_cases P s with ⟨_, _, h2⟩ | ⟨_, h1, h2⟩
      · simp [h2, hh]
      · simp [h1, h2, hh]
  simp only [mu, phi1, choose1_Id, choose1_Disp, choose1_Late]; omega

/-- the number of honest parties among the silent ones -/
def honestSilent {f} (C : PSet N) (fd : Finding N f) : Nat := (fd.silent.filter (fun x => !C x)).length

theorem mu_step {P : Params} {wd : World N} (hT : 2 * P.f + 1 ≤ P.T) (hN : P.T ≤ N)
    (hf : card wd.C ≤ P.f) (hC : card wd.C ≤ P.e N) {t pl k fd u}
    (hi : Inv0 P wd t) (hsp : IsEmpty t.Susp ∨ t.psi ≤ P.j0 N) (hp : PlanOK P t pl k) (hnd : t.Late.Nodup)
    (hs : Sound wd pl fd) (hz : fd.silent.Nodup) (hh : HasFinding fd) (hn : Notes P t pl fd u) :
    u.Late.Nodup ∧ mu P wd.C u + 1 ≤ mu P wd.C t + (2 * card wd.C + 2) * honestSilent wd.C fd := by
  obtain ⟨ex, h1⟩ := note1_ok hf hi hp hs
  have hu := Inv0.notes hf hi hp hs hn
  have hst := notes_notStuck hT hN hf hC hi hp hs hn
  have hdis : ∀ x ∈ fd.silent, x ∉ t.Late.reverse.takeWhile wd.C := fun x hx h => by
    have := hp.SX x (hs.silent x hx).1; rw [tail_in_X hC hi hsp hp x h] at this; simp at this
  have nd1 : (note1 P t fd).Late.Nodup := by
    simp only [note1]
    refine List.nodup_append.2 ⟨List.Nodup.sublist List.filter_sublist hnd, hz, fun a ha b hb e => ?_⟩
    subst e; have := (List.mem_filter.1 ha).2; simp [hb] at this
  have diffW : diff pl.W t.Id = pl.W := by
    funext x; have a := hp.SX x; have b := hp.WS x; have c := hp.IdX x
    simp only [diff]; cases h1 : pl.W x <;> cases h2 : t.Id x <;> simp_all
  have hS : ¬ Settled P t → card t.Susp ≤ P.j0 N := fun _ => by
    rcases hsp with h | h
    · rw [card_eq_zero_iff.2 h]; omega
    · have : card t.Susp ≤ card t.O1 := card_mono (fun x hx => by simp [State.O1, union, hx])
      rw [State.psi_eq] at h; omega
  have grow : ∀ (Id' : PSet N), Sub (note1 P t fd).Id Id' → Sub Id' wd.C →
      ((fd.silent ≠ [] ∨ fd.pairs ≠ [] ∨ ¬ IsEmpty fd.cheaters) ∨ Grew t.Id Id') →
      mu P wd.C { note1 P t fd with Id := Id' } + 1 ≤
        mu P wd.C t + (2 * card wd.C + 2) * honestSilent wd.C fd := by
    intro Id' g1 g2 g3
    let u : State N := { note1 P t fd with Id := Id' }
    have hI : Sub t.Id u.Id := fun x hx => g1 x (h1.idSub x hx)
    have p1 := phi1_le (f := P.f) (C := wd.C) (t := t) (u := u) h1.disp hI
    have a1 : phi1 P.f wd.C u ≤ phi1 P.f wd.C t := sum_map_le _ _ _ p1
    have a2 : phi2 P u ≤ phi2 P t := phi2_le rfl rfl hI
    have e3 : u.Late.reverse = fd.silent.reverse ++ t.Late.reverse.filter (fun x => decide (x ∉ fd.silent)) :=
      late_reverse _ _
    have strict : ∀ x, wd.C x = true → t.Id x = false →
        (Id' x = true ∨ degree t.Disp x < degree (t.Disp ++ ex) x) → phi1 P.f wd.C u < phi1 P.f wd.C t := by
      intro x c1 c2 c3
      refine sum_map_lt _ _ _ p1 x (List.mem_finRange x) ?_
      have d : ¬ P.f < degree t.Disp x := fun h => by have := hi.deg x h; simp [c2] at this
      have ed : u.Disp = t.Disp ++ ex := h1.disp
      have ei : u.Id = Id' := rfl
      rw [ed, ei]
      cases c4 : Id' x <;> simp_all <;> omega
    show mu P wd.C u + 1 ≤ _
    simp only [mu, e3]
    by_cases hon : honestSilent wd.C fd = 0
    · have hall : ∀ x ∈ fd.silent, wd.C x = true := fun x hx => by
        have := List.eq_nil_of_length_eq_zero hon
        rw [List.filter_eq_nil_iff] at this
        simpa using this x hx
      have a3 := phi3_corrupt wd.C t.Late.reverse fd.silent hall hdis
      have : fd.silent ≠ [] ∨ phi1 P.f wd.C u < phi1 P.f wd.C t := by
        rcases g3 with (h | h | h) | ⟨x, a, b⟩
        · exact Or.inl h
        · right
          obtain ⟨p, hp'⟩ := List.exists_mem_of_ne_nil _ (h1.exNe h)
          obtain ⟨q1, q2, _, q4⟩ := h1.exS p hp'
          have nX1 := hp.SX _ q1; have nX2 := hp.SX _ q2
          have fresh : ∀ q : Pair N, samePair q p = true → t.Disp.any (samePair q) = false := fun q hq => by
            rw [List.any_eq_false]; intro r hr hs'
            have a := meets_of_samePair hs' pl.X; have b := meets_of_samePair hq pl.X
            rw [hp.covers r hr] at a; rw [a] at b; simp [meets, nX1, nX2] at b
          have notId : ∀ y, pl.X y = false → t.Id y = false := fun y hy => by
            have := hp.IdX y; cases h : t.Id y <;> simp_all
          simp only [meets, Bool.or_eq_true] at q4
          rcases q4 with c | c
          · refine strict p.1 c (notId _ nX1) (Or.inr (card_lt_of_sub (fun y hy => by rw [List.any_append]; simp [hy]) p.2
              (List.any_eq_true.2 ⟨p, by simp [hp'], samePair_refl p⟩) (fresh _ (samePair_refl p))))
          · refine strict p.2 c (notId _ nX2) (Or.inr (card_lt_of_sub (fun y hy => by rw [List.any_append]; simp [hy]) p.1
              (List.any_eq_true.2 ⟨p, by simp [hp'], by simp [samePair]⟩) (fresh _ (by simp [samePair]))))
        · right
          have : ∃ x, fd.cheaters x = true := Classical.byContradiction fun hn => h fun x => by
            cases e : fd.cheaters x
            · rfl
            · exact absurd ⟨x, e⟩ hn
          obtain ⟨x, hx⟩ := this
          have a := hp.SX x (hs.cheaters x hx).1; have b := hp.IdX x
          exact strict x (hs.cheaters x hx).2 (by cases h : t.Id x <;> simp_all)
            (Or.inl (g1 x (by simp [note1, union, hx])))
        · exact Or.inr (strict x (g2 x a) b (Or.inl a))
      rcases this with h | h
      · have := List.length_pos_iff.2 h; omega
      · omega
    · have a3 := phi3_outage wd.C t.Late.reverse fd.silent (List.pairwise_reverse.2 (hnd.imp (fun h => h.symm))) hz hdis
      obtain ⟨h', e'⟩ : ∃ h', honestSilent wd.C fd = h' + 1 := ⟨honestSilent wd.C fd - 1, by omega⟩
      simp only [honestSilent] at e' ⊢
      rw [e'] at a3 ⊢
      have : (2 * card wd.C + 2) * (h' + 1) = (2 * card wd.C + 1) * h' + h' + 2 * card wd.C + 2 := by grind
      omega
  have same : ∀ {L} {v : State N}, fd.list = some L → v.Id = t.Id → v.Disp = (note1 P t fd).Disp →
      phi1 P.f wd.C v = phi1 P.f wd.C t := by
    intro L v hL a b; simp only [phi1, a, b, (note1_list hi hs hL).2.1]
  cases hn with
  | noList hL =>
    refine ⟨nd1, grow _ (fun _ h => h) h1.idC (Or.inl ?_)⟩
    rcases hh with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · simp [hL] at h
  | stop L Id' r hL hJ hr =>
    refine ⟨nd1, grow Id' (judge_sub hJ).1 hu.idC (Or.inr ?_)⟩
    apply Classical.byContradiction; intro hg
    rcases hr with hr | hr
    · rw [(note1_list hi hs hL).1] at hJ
      obtain ⟨_, h | ⟨w, e, _⟩⟩ := judge_first hJ hg
      · obtain ⟨w, hw, hw'⟩ := (hs.list L hL).2.2.2.2
        have := h.2 w hw
        rw [diffW] at this
        exact hw' this
      · simp [hr] at e
    · exact hg hr
  | pop L Id' w x rest hL hJ hg hw hl =>
    obtain ⟨e1, _, e3, e4⟩ := open_facts hi hs hL hJ hg
    have e := note1_list hi hs hL
    refine ⟨(List.nodup_cons.1 (hl ▸ nd1)).2, ?_⟩
    rw [e.2.2] at hl
    have hon : ∃ y ∈ rest.reverse ++ [x], wd.C y = false := by
      apply Classical.byContradiction; intro hno
      refine e4 (passes_wide hT hN hf hi hp hw (B' := wd.C) (fun _ h => h) hC (fun y hy => ?_) L e3)
      have := addLate_sub _ _ _ _ y hy
      simp only [union, ofList, hi.wideSusp hw y, Bool.or_false, Bool.or_eq_true, decide_eq_true_eq] at this
      rcases this with h | h
      · exact hi.idC y h
      · cases c : wd.C y
        · exact absurd ⟨y, by simpa [hl] using h, c⟩ hno
        · rfl
    have a3 := phi3_pop wd.C rest.reverse x hon
    have a1 := same (v := { note1 P t fd with Id := Id', Late := rest }) hL e1 rfl
    have a2 : phi2 P { note1 P t fd with Id := Id', Late := rest } ≤ phi2 P t :=
      phi2_le rfl rfl (by rw [show ({ note1 P t fd with Id := Id', Late := rest } : State N).Id = t.Id from e1]; exact fun _ h => h)
    simp only [mu, hl, List.reverse_cons] at a1 a2 ⊢; omega
  | setStuck => simp at hst
  | suspect L Id' w p hL hJ hg hw hd =>
    obtain ⟨e1, e2, e3, e4⟩ := open_facts hi hs hL hJ hg
    have e := note1_list hi hs hL
    refine ⟨nd1, ?_⟩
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
    have a1 := same (v := { note1 P t fd with Id := Id', Susp := union t.Susp (off pl.W p w) }) hL e1 rfl
    have a2 : phi2 P { note1 P t fd with Id := Id', Susp := union t.Susp (off pl.W p w) } + 1 ≤ phi2 P t := by
      have := hS ns
      simp only [phi2, ns, if_false]; split <;> omega
    simp only [mu, e.2.2] at a1 a2 ⊢; omega
  | widen L Id' w hL hJ hg hw hd =>
    obtain ⟨e1, e2, e3, e4⟩ := open_facts hi hs hL hJ hg
    have e := note1_list hi hs hL
    refine ⟨nd1, ?_⟩
    have ns : ¬ Settled P t := fun h => by
      rcases h with h | h
      · simp [hw] at h
      · exact e4 (passes_half hT hN hf hi hp h L e3)
    have a1 := same (v := { note1 P t fd with Id := Id', wide := true, Susp := emp }) hL e1 rfl
    have a2 : phi2 P { note1 P t fd with Id := Id', wide := true, Susp := emp } + 1 ≤ phi2 P t := by
      have := hS ns
      have s' : Settled P { note1 P t fd with Id := Id', wide := true, Susp := emp } := Or.inl rfl
      simp only [phi2, ns, s', if_false, if_true]; omega
    simp only [mu, e.2.2] at a1 a2 ⊢; omega

/-- every party may be late -/
def anyLate (C : PSet N) : World N := ⟨C, fun _ => true, fun _ _ => rfl⟩

inductive RunH (P : Params) (C : PSet N) : State N → Nat → Nat → Prop
  | init : RunH P C State.init 0 0
  | finding {s n h t pl u} (fd : Finding N P.f) : RunH P C s n h → Chooses P s t (some pl) →
      Sound (anyLate C) pl fd → fd.silent.Nodup → HasFinding fd → Notes P t pl fd u →
      RunH P C u (n + 1) (h + honestSilent C fd)
  | noFinding {s n h t pl u} : RunH P C s n h → Chooses P s t (some pl) →
      Notes P t pl Finding.none u → RunH P C u n h
  | retire {s n h t pl} : RunH P C s n h → Chooses P s t (some pl) → RunH P C t n h
  | signed {s n h} : RunH P C s n h → RunH P C { s with failed := false } n h

theorem RunH.run {P : Params} {C : PSet N} {s n h} (r : RunH P C s n h) : Run P (anyLate C) s n := by
  induction r with
  | init => exact Run.init
  | finding fd _ a b _ c d ih => exact Run.finding fd ih a b c d
  | noFinding _ a b ih => exact Run.noFinding ih a b
  | retire _ a ih => exact Run.retire ih a
  | signed _ ih => exact Run.signed ih

theorem outage_bound {P : Params} {C : PSet N} (hT : 2 * P.f + 1 ≤ P.T) (hN : P.T ≤ N)
    (hf : card C ≤ P.f) (hC : card C ≤ P.e N) {s n h} (r : RunH P C s n h) :
    n ≤ card C * (P.f + 2) + P.j0 N + 1 + (2 * card C + 2) * h := by
  have key : s.Late.Nodup ∧ n + mu P C s ≤ card C * (P.f + 2) + P.j0 N + 1 + (2 * card C + 2) * h := by
    induction r with
    | init =>
      refine ⟨by simp [State.init], ?_⟩
      have a1 : phi1 P.f C (State.init : State N) = card C * (P.f + 1) := by
        simp only [phi1, wsum, State.init, emp, degree, List.any_nil, Bool.not_false, Bool.and_true]
        have : card (fun _ : Fin N => false) = 0 := card_emp
        simp only [this, Nat.sub_zero]; exact sum_map_ite _ _ _
      have a2 : phi2 P (State.init : State N) ≤ P.j0 N + 1 := by simp only [phi2]; split <;> omega
      have a3 : phi3 C ([] : List (Fin N)) ≤ card C := by
        simp only [phi3, List.dropWhile_nil, List.length_nil, Nat.zero_add]
        exact card_mono (fun x hx => by simp only [diff, Bool.and_eq_true] at hx; exact hx.1)
      have a4 : (State.init : State N).Late.reverse = [] := rfl
      simp only [mu, a1, a4, Nat.mul_add] at *; omega
    | @finding s0 _ _ _ _ _ fd hr hc hs hz hh hn ih =>
      obtain ⟨k, hp⟩ := hc.planOK
      have e := hc.eq_choose1
      subst e
      have a := mu_step (wd := anyLate C) hT hN hf hC (hr.run.inv0 hf).choose1 (choose1_susp _ _) hp
        (by rw [choose1_Late]; exact ih.1) hs hz hh hn
      have b := mu_choose1 P C s0
      refine ⟨a.1, ?_⟩
      have c := a.2; have d := ih.2
      simp only [anyLate] at c
      rw [Nat.mul_add (2 * card C + 2)]; omega
    | @noFinding s0 _ _ _ _ _ hr hc hn ih =>
      have e := hc.eq_choose1
      subst e
      rw [notes_none (hr.run.inv0 hf).choose1 hn]
      have b := mu_choose1 P C s0
      exact ⟨by show (choose1 P _).Late.Nodup; rw [choose1_Late]; exact ih.1,
        Nat.le_trans (Nat.add_le_add_left b _) ih.2⟩
    | retire _ hc ih =>
      rw [hc.eq_choose1]
      exact ⟨by rw [choose1_Late]; exact ih.1, Nat.le_trans (Nat.add_le_add_left (mu_choose1 P C _) _) ih.2⟩
    | signed _ ih => exact ih
  omega

#print axioms outage_bound

end Moulin.Ident
