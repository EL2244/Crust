import Twins.HistoryEventBound
import Twins.UnfoldingLastStep
import Twins.UnfoldingDefinitions
/-! History formats, anchored at the last step. -/
open Classical
namespace LazyTwins.Sys
variable {T : Ty} {U : HTy} (S : Sys T) (Hs : List (HSys T U))
def EvHLast (D : L T) (c : T.C) (v : T.V) : Prop := S.EvLast D c v ∨ ∃ H ∈ Hs, H.Ev S D c v
/-- At every moment each history proof below an accepted object has a valid table, fixed from then on, with true
logged pairs in a full twin; its calls are no younger than the parent's node z. -/
def HistsLast (acc : L T → Node T → Prop) (D0 E : L T) : Prop := ∀ D, D0 <:+ D → D <:+ E → ∀ u, acc D u →
  ∀ a, Relation.ReflTransGen (S.Child D) u a → ∀ W ∈ S.tab D a, ∀ z, S.At D a (S.len a.id) z → ∀ H ∈ Hs, ∀ c ∈ H.hist a.id W,
    (run (get (upto D z)) (H.ver S c)).isSome ∧ ∃ w, H.Got S D c w ∧ ∀ D', D <:+ D' → D' <:+ E → H.tab S D' c = some w
variable {S Hs} {b : Com T} {H : HSys T U} {D D' E D0 : L T}
theorem EvHLast.ev (h : Free (S.EvHLast Hs) D) : Free S.EvLast D := h.mono fun _ _ _ => .inl
theorem EvHLast.h (h : Free (S.EvHLast Hs) D) (m : H ∈ Hs) : Free (H.Ev S) D := h.mono fun _ _ _ e => .inr ⟨H, m, e⟩
theorem rec_tight (Z : S.SoundBoth b) (h : Free S.EvLast D) {z v i R} (m : (z, v) ∈ D) (p : S.parse z = some (.rcd i R)) :
    Tight S.EvLast D (each (fun q => .call q.1 fun w => test (S.ok q.2 w)) (S.pairs i R)) := by
  have r : ∀ q, ((S.pairs i R).find? fun q => get (older D z) q.1 = none) = some q →
      ∀ w, S.ok q.2 w → get D q.1 ≠ some w ∧ S.EvLast D q.1 w := fun q l w o => by
    refine ⟨fun g => ?_, .inl (.inr (.inr (.inl ⟨_, m, q.2, by simp only [late, p, l], o⟩)))⟩
    rcases h.tri (get_mem g) m with e | e | e
    · exact Z.norec i R q (List.mem_of_find?_eq_some l) ((cell_parse p).trans (by cases e; rfl))
    · exact get_none (by simpa using List.find?_some l) w e
    · refine h.at (get_mem g) (.inl (.inr (.inr (.inl ⟨_, e, q.2, ?_, o⟩))))
      simp only [late, p, ← h.older_eq (older_suffix D q.1) e, l]
  generalize S.pairs i R = l at r
  induction l with
  | nil => exact .ret
  | cons q l ih =>
    refine .call (fun g w o => (r q (List.find?_cons_of_pos ?_) w o).2) fun w g o => ih fun y e => r y ?_
    · cases n : get (LazyTwins.older D z) q.1 with
      | none => simp
      | some y => rw [h.get_mono (older_suffix D z) _ _ n] at g; cases g
    · have n : ¬ get (LazyTwins.older D z) q.1 = none := fun n =>
        (r q (List.find?_cons_of_pos (by simpa using n)) w o).1 g
      rw [List.find?_cons_of_neg (by simpa using n)]; exact e
theorem Tight.sizeH {α ev} {P : P T α} (o : Tight ev D P) {r} (x : Ends P D r E) (s : D' <:+ E) (f : Free ev D'.tail) :
    S.sizeH Hs D' ≤ S.sizeH Hs D + 1 := by
  have c1 : ∀ p, S.sizeH Hs (p :: D) ≤ S.sizeH Hs D + 1 := fun p => sizeH_add (List.suffix_cons _ _) le_rfl
  rcases o _ _ x with rfl | ⟨p, a, ⟨rfl, -⟩ | c⟩
  · exact (sizeH_suf s).trans (Nat.le_succ _)
  · exact (sizeH_suf s).trans (c1 p)
  · rcases List.suffix_or_suffix_of_suffix s a with d | d
    · exact (sizeH_suf d).trans (c1 p)
    · rcases suffix_tail d with rfl | d
      exacts [c1 p, absurd (f.suffix d) c]
section
variable [Nonempty T.V] (Z : S.SoundBoth b) (ZH : S.SoundH b Hs) (k : S.Keys D) (h : Free (S.EvHLast Hs) D)
include Z ZH k h
theorem GoodH.openLast {l x} (g : S.GoodH Hs D l) (f : run (get D) (S.fit b l x) = some ()) (t : S.Opened (get D) l.id (S.gw l.id x)) :
    (∀ j ∈ (S.plus Hs).links l.id (S.gw l.id x), S.GoodH Hs D j) ∧
      S.ExpH b Hs D (· ∈ (S.plus Hs).links l.id (S.gw l.id x)) (b.key l) := by
  have h2 := EvHLast.ev h
  refine ⟨fun j m => ?_, fun l' x' g' q f' => ?_⟩
  · rcases g with g | ⟨H, hH, c, o, -, a⟩
    · refine (List.mem_append.1 m).imp ((g.openE Z k (freeLast h2) f t).1 j) fun m => ?_
      obtain ⟨H, hH, m⟩ := List.mem_flatMap.1 m
      obtain ⟨c, o, a, rfl⟩ := g
      obtain ⟨W, -, ⟨_, -, va⟩, e⟩ := (fit_tied Z k (freeLast h2) a f).sat Z k (freeLast h2) a
      obtain ⟨out, a, i⟩ := hist_run (ZH H hH).1 (k.const h) (fun _ _ => id) va (e ▸ t :)
      obtain ⟨y, y1, y2⟩ := List.mem_filterMap.1 (i ▸ (e ▸ m :))
      exact ⟨H, hH, y, _, a y y1, y2⟩
    · rw [link_id a, ((ZH H hH).2 (link_ls a).1).2.2.1] at m; cases m
  have i : l'.id = l.id := congrArg Prod.fst q
  rcases g with g | ⟨H, hH, c, o, a, e⟩ <;> rcases g' with ⟨c', o', a', rfl⟩ | ⟨H', hH', c', o', a', e'⟩
  · obtain ⟨W, tb, -, w⟩ := (fit_tied Z k (freeLast h2) a' f').sat Z k (freeLast h2) a'
    obtain ⟨c, o, a, rfl⟩ := g
    obtain ⟨W', tb', -, w'⟩ := (fit_tied Z k (freeLast h2) a f).sat Z k (freeLast h2) a
    simp only [Com.key, link, a.tag Z k (freeLast h2), a'.tag Z k (freeLast h2), Prod.mk.injEq] at q
    simp only [tab, a.1, a'.1, Option.bind_some, q.1, q.2.1, q.2.2] at tb tb'
    cases tb.symm.trans tb'
    simp only [link, q.1] at w t ⊢
    rw [← w, w']; exact ⟨t, fun _ => id⟩
  · obtain ⟨c, o, a, rfl⟩ := g
    cases (((ZH H' hH').2 (link_ls e').1).2.2.2.1 c (i.symm.trans (link_id e')) _).symm.trans a.1
  · cases (((ZH H hH).2 (link_ls e).1).2.2.2.1 c' (i.trans (link_id e)) _).symm.trans a'.1
  · obtain ⟨z2, z3, -, -, z4⟩ := (ZH H hH).2 (link_ls e).1
    have z1 := (ZH H hH).1
    cases z2 H' hH' ((link_id e').symm.trans (i.trans (link_id e))) (link_ls e').1
    have bs := last_fix z1.toForm (EvHLast.h h hH) a a' fun x hx y hy => by
      rw [← z4 _ x hx, ← z4 _ y hy, ← (link_ls e).2, ← (link_ls e').2]
      exact (congrArg (·.2.2) q).symm
    have lm : l'.lam = l.lam := by
      obtain ⟨_, y, rfl⟩ := Option.map_eq_some_iff.1 e
      obtain ⟨_, y', rfl⟩ := Option.map_eq_some_iff.1 e'
      rw [bs, y'] at y; cases y; rfl
    rw [((fit_hashed (link_id e' ▸ z3) f').1.uniq k (freeClash (freeLast h2)) (lm ▸ (fit_hashed (link_id e ▸ z3) f).1)).2, i]
    exact ⟨t, fun _ => id⟩
theorem visitH_rawLast {Rs A A' ls} (g : ∀ l ∈ ls, S.GoodH Hs D l) (r : run (get D) ((S.plus Hs).visitBoth b Rs A ls) = some A') :
    A' ⊆ A ∧ ∃ Y : Link T → Prop, (∀ l ∈ ls, Y l) ∧
    (∀ l, Y l → b.key l ∉ A' ∧ ∃ x, Rs l = some x ∧ run (get D) (S.fit b l x) = some ()) ∧
    ∀ κ ∈ A, κ ∉ A' → S.ExpH b Hs D Y κ := by
  induction A, ls using (S.plus Hs).visitBoth_ind b with
  | nil A => rw [visitBoth] at r; cases r; exact ⟨subset_rfl, fun _ => False, by simp, by simp, fun _ a c => (c a).elim⟩
  | cons A l ls ih1 ih2 =>
    obtain ⟨x, e, a, c⟩ := visitBoth_cons.1 r
    rw [plus_fit] at a; rw [plus_gw] at c
    obtain ⟨g1, g2⟩ := List.forall_mem_cons.1 g
    split_ifs at c with m
    · obtain ⟨o1, o2⟩ := g1.openLast Z ZH k h a c.1
      obtain ⟨s, Y, y1, y2, y3⟩ := ih1 _ m (fun j q => (List.mem_append.1 q).elim (o1 j) (g2 j)) c.2
      refine ⟨s.trans (Finset.erase_subset _ _), fun j => j = l ∨ Y j, fun j n => (List.mem_cons.1 n).imp_right
        fun n => y1 j (List.mem_append_right _ n), ?_, fun κ i n => ?_⟩
      · rintro j (rfl | y)
        exacts [⟨fun q => Finset.notMem_erase _ _ (s q), x, e, a⟩, y2 j y]
      · by_cases q : κ = b.key l
        · exact q ▸ o2.mono fun j n => .inr (y1 j (List.mem_append_left _ n))
        · exact (y3 κ (Finset.mem_erase.2 ⟨q, i⟩) n).mono fun _ => .inr
    · obtain ⟨s, Y, y1, y2, y3⟩ := ih2 g2 c
      refine ⟨s, fun j => j = l ∨ Y j, fun j n => (List.mem_cons.1 n).imp_right (y1 j), ?_,
        fun κ i n => (y3 κ i n).mono fun _ => .inr⟩
      rintro j (rfl | y)
      exacts [⟨fun q => m (s q), x, e, a⟩, y2 j y]
theorem accH_seenLast {u} (x : (S.plus Hs).AccBoth b D u) : ∃ o, S.Semi D u o ∧ S.SeenH b Hs D (S.link u o.2) := by
  have one : ∀ {M u Rs M'}, (∀ κ ∈ M, S.ExpH b Hs D (S.SeenH b Hs D) κ) → run (get D) ((S.plus Hs).TVBoth b M u Rs) = some M' →
      (∃ o, S.Semi D u o ∧ S.SeenH b Hs D (S.link u o.2)) ∧ ∀ κ ∈ M', S.ExpH b Hs D (S.SeenH b Hs D) κ := by
    intro M u Rs M' d r
    simp only [TVBoth, run_bind_some, run_test, run_ret, Option.some.injEq, plus_ver] at r
    obtain ⟨o, a, _, a', A', c, rfl⟩ := r
    obtain ⟨-, Y, y1, y2, y3⟩ := visitH_rawLast Z ZH k h (fun l m => .inl ⟨u, o, ⟨a, a'⟩, List.mem_singleton.1 m⟩) c
    have s : ∀ l, Y l → S.SeenH b Hs D l := fun l y => ⟨fun j => Y j ∨ S.SeenH b Hs D j, by
      rintro j (y | y)
      · obtain ⟨n, x, e, f⟩ := y2 j y
        refine ⟨⟨x, f⟩, (Classical.em (b.key j ∈ M)).elim (fun q => (d _ q).mono fun _ => .inr) fun q => (y3 _ ?_ n).mono fun _ => .inl⟩
        exact Finset.mem_sdiff.2 ⟨List.mem_toFinset.2 (List.mem_map.2 ⟨_, get_mem e, rfl⟩), q⟩
      · exact ⟨y.out.1, y.out.2.mono fun _ => .inr⟩, .inl y⟩
    exact ⟨⟨o, ⟨a, a'⟩, s _ (y1 _ List.mem_cons_self)⟩, fun κ x =>
      (Finset.mem_union.1 x).elim (d κ) fun x => (y3 κ (Finset.mem_sdiff.1 x).1 (Finset.mem_sdiff.1 x).2).mono s⟩
  obtain ⟨M, Rs, M', m, r⟩ := x
  refine (one ?_ r).1
  clear r
  induction m with
  | nil => simp
  | run _ r ih => exact (one ih r).2
  | union _ _ a c => exact fun g x => (Finset.mem_union.1 x).elim (a g) (c g)
theorem seenH_stepLast {u o W} (a : S.Semi D u o) (s : S.SeenH b Hs D (S.link u o.2)) (w : S.tab D u = some W) :
    S.Tied b D u o (S.Lam u.id W) ∧ S.Opened (get D) u.id (S.Lam u.id W) ∧
    (∀ c ∈ (S.frame u.id W).kids, ∃ o, S.Semi D c o ∧ S.SeenH b Hs D (S.link c o.2)) ∧ ∃ z, S.At D u (S.len u.id) z ∧
    ∀ H ∈ Hs, ∀ c ∈ H.hist u.id W, (run (get (upto D z)) (H.ver S c)).isSome ∧ ∃ w, H.Got S D c w := by
  have h2 := EvHLast.ev h
  obtain ⟨⟨x, f⟩, s⟩ := s.out
  obtain ⟨s1, s2⟩ := s _ x (.inl ⟨u, o, a, rfl⟩) rfl f
  have t := fit_tied Z k (freeLast h2) a f
  obtain ⟨W', tb, e, out, n, j⟩ := stepE Z k (freeLast h2) a t s1
  cases tb.symm.trans w
  simp only [link, ← e] at t s1 s2 n
  obtain ⟨W', tb', sa, -⟩ := t.sat Z k (freeLast h2) a
  cases tb'.symm.trans w
  obtain ⟨z, F, -⟩ := children_step Z.toBase k h2 a w sa s1
  refine ⟨t, s1, fun c m => ⟨out c, (j c m).1, s2 _ (List.mem_append_left _ (n ▸ List.mem_map.2 ⟨c, m, rfl⟩))⟩,
    z, F.node, fun H m c hc => ?_⟩
  obtain ⟨x, -, va, -⟩ := F.valid
  have up := h.get_mono (upto_suffix D z)
  obtain ⟨out, a, i⟩ := hist_run (ZH H m).1 (k.const h) up va fun q m => let ⟨v, a, b, _⟩ := F.gates q m; ⟨v, a, b⟩
  have y : ∀ l ∈ H.link c (out c), ∃ R ∈ H.rcd S D l.lam, l.v0 = S.ev R l.xi ∧ S.Opened (get D) H.hid R := fun l e => by
    obtain ⟨⟨x, f⟩, s⟩ := (s2 l (List.mem_append_right _ (List.mem_flatMap.2 ⟨H, m, i ▸ List.mem_filterMap.2 ⟨c, hc, e⟩⟩))).out
    have r := fit_hashed (link_id e ▸ ((ZH H m).2 (link_ls e).1).2.1) f
    have r3 := (s l x (.inr ⟨H, m, c, _, run_mono up (a c hc), e⟩) rfl f).1
    rw [link_id e] at r r3
    exact ⟨_, rcd_of k (freeClash (freeLast h2)) r.1, r.2, r3⟩
  obtain ⟨w, w1, w2, w3⟩ := HSys.readout (ZH H m).1 (EvHLast.h h m) (run_mono up (a c hc)) fun l e => let ⟨R, a, b, _⟩ := y l e; ⟨R, a, b⟩
  refine ⟨by rw [a c hc]; rfl, w, w1, w2, fun n => ?_⟩
  obtain ⟨l, l1, l2⟩ := w3 n
  obtain ⟨R, r1, -, r2⟩ := y l l1
  cases l2.symm.trans r1
  exact r2
theorem accH_accCLast {u} (x : (S.plus Hs).AccBoth b D u) : S.AccC b D u := by
  obtain ⟨o, a, s⟩ := accH_seenLast Z ZH k h x
  refine ⟨⟨o, a⟩, fun u => ∃ o, S.Semi D u o ∧ S.SeenH b Hs D (S.link u o.2), ?_, o, a, s⟩
  rintro u ⟨o, a, s⟩ o' e W w
  cases a.1.symm.trans e
  obtain ⟨t, s1, s2, -⟩ := seenH_stepLast Z ZH k h a s w
  exact ⟨fun n => (t.resolve_right fun x => n x.1).2, s1, s2⟩
theorem accH_reachLast {u a} (x : (S.plus Hs).AccBoth b D u) (r : Relation.ReflTransGen (S.Child D) u a) :
    ∃ o, S.Semi D a o ∧ S.SeenH b Hs D (S.link a o.2) := by
  induction r with
  | refl => exact accH_seenLast Z ZH k h x
  | tail _ y ih => obtain ⟨W, t, m⟩ := y; obtain ⟨o, a, s⟩ := ih; exact (seenH_stepLast Z ZH k h a s t).2.2.1 _ m
theorem visitH_tightLast {Rs A ls} (g : ∀ l ∈ ls, S.GoodH Hs D l) : Tight (S.EvHLast Hs) D ((S.plus Hs).visitBoth b Rs A ls) := by
  have h2 := EvHLast.ev h
  have up : ∀ {P : P T Unit}, Tight (S.EvLast) D P → Tight (S.EvHLast Hs) D P := fun t r E x =>
    (t r E x).imp_right fun ⟨p, a, c⟩ => ⟨p, a, c.imp_right fun n f => n (EvHLast.ev f)⟩
  induction A, ls using (S.plus Hs).visitBoth_ind b with
  | nil A => rw [visitBoth]; exact .ret
  | cons A l ls ih1 ih2 =>
    obtain ⟨g1, g2⟩ := List.forall_mem_cons.1 g
    rw [visitBoth]
    split
    · exact .fail
    rename_i x _
    rw [plus_fit, plus_gw]
    refine Tight.bind ?_ fun _ f => ?_
    · rcases g1 with ⟨c, o, a, rfl⟩ | ⟨H, m, c, o, a, e⟩
      · exact up (fit_tightLast Z k (freeLast h2) a)
      cases x with
      | inr y => exact .test fun n => (((ZH H m).2 (link_ls e).1).2.1 (link_id e ▸ n.1)).elim
      | inl R =>
        simp only [fit, ask]
        split
        · rename_i z x
          exact .call (fun _ v q => .inr ⟨H, m, .inl (lam_barred (ZH H m).1.toForm a e
            (cls_parse (parse_cell k (e := .rcd l.id R) x)) q.1)⟩) fun _ _ _ => .ret
        · exact .fail
    split_ifs with m
    · refine Tight.bind (up ?_) fun _ t => ih1 _ m fun j q =>
        (List.mem_append.1 q).elim ((g1.openLast Z ZH k h f (each_pairs.1 t)).1 j) (g2 j)
      rcases g1 with ⟨c, o, a, rfl⟩ | ⟨H, m, c, o, a, e⟩
      · obtain ⟨W, tb, -, r⟩ := (fit_tied Z k (freeLast h2) a f).sat Z k (freeLast h2) a
        have := r ▸ pairs_tight k h2 a tb
        exact this
      · obtain ⟨v, y, -⟩ := (fit_hashed (link_id e ▸ ((ZH H m).2 (link_ls e).1).2.1) f).1
        obtain ⟨z, y1, y2⟩ := ask_has k (e := .rcd ..) y
        exact rec_tight Z h2 y1 y2
    · exact ih2 g2
end
variable [Nonempty T.V]
theorem alwaysLastH (Z : S.SoundBoth b) (ZH : S.SoundH b Hs) (K : S.Keys D0) (h : Free (S.EvHLast Hs) E) :
    S.AlwaysLast ((S.plus Hs).AccBoth b) D0 E ∧ S.HistsLast Hs ((S.plus Hs).AccBoth b) D0 E := by
  refine ⟨fun D s1 s2 => ⟨fun u x => (alwaysG Z.toBase K (EvHLast.ev h) D s1 s2).1 u
    ((accH_accCLast Z ZH (K.mono (h.suffix s2) s1) (h.suffix s2) x).accG Z (K.mono (h.suffix s2) s1) (freeLast (EvHLast.ev (h.suffix s2)))),
    (alwaysG Z.toBase K (EvHLast.ev h) D s1 s2).2⟩,
    fun D s1 s2 u x a r W t z y H m c hc => ?_⟩
  have k := K.mono (h.suffix s2) s1
  obtain ⟨o, p, s⟩ := accH_reachLast Z ZH k (h.suffix s2) x r
  obtain ⟨-, -, -, z', y', g⟩ := seenH_stepLast Z ZH k (h.suffix s2) p s t
  cases y.uniq y'
  obtain ⟨g, w, e⟩ := g H m c hc
  exact ⟨g, w, e, fun D' i j => HSys.tab_fixed (ZH H m).1.toForm (HSys.freeClash (EvHLast.h (h.suffix j) m)) i e.1⟩
theorem cell_count_hist_last (Z : S.SoundBoth b) (ZH : S.SoundH b Hs) (K : S.Keys D) {k M u Rs r} (a : Len (S.ver S.reg u) k)
    (x : Ends ((S.plus Hs).TVBoth b M u Rs) D r E) (s : D' <:+ E) (f : Free (S.EvHLast Hs) D'.tail) :
    S.sizeH Hs D' ≤ S.sizeH Hs D + k + 1 := by
  simp only [TVBoth, plus_ver] at x
  rcases x.of_bind with x | ⟨o, D1, x, y⟩
  · exact (sizeH_suf s).trans ((sizeH_add x.suf (a _ _ _ x)).trans (Nat.le_succ _))
  have e := sizeH_add (S := S) (Hs := Hs) x.suf (a _ _ _ x)
  rcases List.suffix_or_suffix_of_suffix s y.suf with c | c
  · exact (sizeH_suf c).trans (e.trans (Nat.le_succ _))
  rcases suffix_tail c with rfl | c
  · exact e.trans (Nat.le_succ _)
  refine le_trans ?_ (Nat.succ_le_succ e)
  have c1 : ∀ p, S.sizeH Hs (p :: D1) ≤ S.sizeH Hs D1 + 1 := fun p => sizeH_add (List.suffix_cons _ _) le_rfl
  rcases Tight.test (fun t => .bind (visitH_tightLast Z ZH (K.ends x) (f.suffix c) fun l m =>
    .inl ⟨u, o, ⟨x.ran, t⟩, List.mem_singleton.1 m⟩) fun _ _ => .ret) _ _ y with rfl | ⟨p, a, ⟨rfl, -⟩ | c⟩
  · exact (sizeH_suf s).trans (Nat.le_succ _)
  · exact (sizeH_suf s).trans (c1 p)
  · rcases List.suffix_or_suffix_of_suffix s a with d | d
    · exact (sizeH_suf d).trans (c1 p)
    · rcases suffix_tail d with rfl | d
      exacts [c1 p, absurd (f.suffix d) c]
theorem uptoHLast (Z : S.SoundBoth b) (ZH : S.SoundH b Hs) {k} (W : WorldMemo T) {M q n} (a : W.Cheap S k) (w : W.Bound q n)
    (K : S.Keys D) : UptoX (S.sizeH Hs) (S.EvHLast Hs) (W.prog (S.plus Hs) b M) D (S.sizeH Hs D + q + n * (k + 1)) := by
  intro r E x D' s f
  induction W generalizing q n D M with
  | stop => cases x; exact (sizeH_suf s).trans (by omega)
  | call c j ih =>
    obtain ⟨b1, w⟩ := w
    cases x with
    | old e x => exact (ih _ (a _) (w _) K x).trans (by omega)
    | @new _ _ v _ _ _ e x =>
      have := ih _ (a _) (w _) (K.ends (P := .call c .ret) (.new e .ret)) x
      have := sizeH_add (S := S) (Hs := Hs) (n := 1) (List.suffix_cons (c, v) D) le_rfl
      omega
  | check u Rs j ih =>
    obtain ⟨b1, w⟩ := w
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero b1.ne'
    rw [Nat.succ_mul]
    rcases x.of_bind with x | ⟨o, D1, x, y⟩
    · obtain ⟨_, e, -⟩ := x.of_try; cases e
    obtain ⟨_, -, x⟩ := x.of_try
    rcases List.suffix_or_suffix_of_suffix s y.suf with c | c
    · have := cell_count_hist_last Z ZH K a.1 x c f; omega
    · have := cell_count_hist_last Z ZH K a.1 x List.suffix_rfl
        ((suffix_tail c).elim (fun e => e ▸ f) fun e => (f.suffix e).suffix (List.tail_suffix _))
      have := ih _ (a.2 _) (w _) (K.ends x) y
      simp only [Nat.succ_sub_one] at this
      omega
theorem hrowsLast (Z : S.SoundBoth b) (ZH : S.SoundH b Hs) (k : S.Keys D) (h : Free (S.EvHLast Hs) D) {us : List (Node T)} {n}
    (a : ∀ u ∈ us, (S.plus Hs).AccBoth b D u) : S.HRows Hs (get D) (S.gr D n us) fun H => H.tab S D := fun r m H hH c hc => by
  obtain ⟨y, ⟨o, p, s⟩, e, t⟩ := gr_from (X := fun a => ∃ o, S.Semi D a o ∧ S.SeenH b Hs D (S.link a o.2))
    (fun u a ⟨o, p, s⟩ ⟨W, t, m⟩ => (seenH_stepLast Z ZH k h p s t).2.2.1 a m) n (fun u m => accH_seenLast Z ZH k h (a u m)) (by simp) r m
  obtain ⟨-, -, -, z, -, g⟩ := seenH_stepLast Z ZH k h p s t
  exact (g H hH c (e ▸ hc)).2
variable [Fintype T.V] {J : Type} [Fintype J] {fam : T.PD → J} {p εf εh : ℝ} {ε : J → ℝ} {t : J → ℕ} {a k q n Q : ℕ}
  {α : Type} {P : P T α} (R : S.RareRows fam p ε t εf a)
  (e0 : 0 ≤ εh) (RH : ∀ H ∈ Hs, ∀ t b x, dens (H.bad t b x) ≤ εh)
include R e0 RH
theorem eventHLast_le (FH : ∀ H ∈ Hs, H.Form S) (f : Free (S.EvHLast Hs) D0) (s : UptoX (S.sizeH Hs) (S.EvHLast Hs) P D0 Q) : pr P D0 (fun E => ¬ Free (S.EvHLast Hs) E) ≤
    kapRows p ε t εf a Q + Q * p + Hs.length * (Q * εh + Q ^ 2 * p / 2) := by
  have u : ∀ l : List (HSys T U), l ⊆ Hs → pr P D0 (fun E => ∃ H ∈ l, ∃ D, D <:+ E ∧ H.size S D ≤ Q ∧ ¬ Free (H.Ev S) D) ≤
      l.length * (Q * εh + Q ^ 2 * p / 2) := fun l m => by
    induction l with
    | nil => rw [pr_zero (by simp)]; simp
    | cons H l ih =>
      have h := m List.mem_cons_self
      simp only [List.exists_mem_cons_iff, List.length_cons]
      refine pr_or.trans ((add_le_add (HSys.budget (FH H h) R.dg e0 (RH H h) P (EvHLast.h f h) Q)
        (ih fun _ x => m (List.mem_cons_of_mem _ x))).trans_eq (by push_cast; ring))
  refine le_trans (pr_mono fun r E e n => ?_) (pr_or.trans (add_le_add (shows_or (fun _ _ _ => Iff.rfl) (EvHLast.ev f)
    (fun f => budget_bound R P f Q) (rowLast ((dens_nonneg _).trans (R.dg S.zero)) R.ok)) (u Hs fun _ => id)))
  obtain ⟨D, x, y, z⟩ := first_event n
  have q := s r E e D x y
  rcases D with _ | ⟨c, D⟩
  · exact (z trivial).elim
  by_cases i : Free (S.EvLast) (c :: D)
  · obtain ⟨H, h, w⟩ := (not_not.1 fun w => z ⟨i.1, w, y⟩ : S.EvHLast Hs D c.1 c.2).resolve_left i.2.1
    refine .inr ⟨H, h, _, x, le_trans (List.countP_mono_left fun p _ j => ?_) q, fun g => g.2.1 w⟩
    simp only [decide_eq_true_eq] at j ⊢
    exact j.symm.imp (fun j => by rw [j.2]; simp) fun j => ⟨H, h, j⟩
  · exact .inl ⟨_, x, le_trans (List.countP_mono_left fun p _ j => by simpa using .inl (by simpa using j)) q, i⟩
/-- **The unfolding theorem**: history proofs in formats -/
theorem twin_verifier_hist (Z : S.SoundBoth b) (ZH : S.SoundH b Hs) (K : S.Keys D0) (f : Free (S.EvHLast Hs) D0) (s : UptoX (S.sizeH Hs) (S.EvHLast Hs) P D0 Q) :
    pr P D0 (fun E => ¬ (S.AlwaysLast ((S.plus Hs).AccBoth b) D0 E ∧ S.HistsLast Hs ((S.plus Hs).AccBoth b) D0 E)) ≤
      kapRows p ε t εf a Q + Q * p + Hs.length * (Q * εh + Q ^ 2 * p / 2) :=
  (pr_mono fun _ _ _ n f => n (alwaysLastH Z ZH K f)).trans (eventHLast_le R e0 RH (fun H m => (ZH H m).1.toForm) f s)
/-- the twin with history formats -/
theorem twinHLast (Z : S.SoundBoth b) (ZH : S.SoundH b Hs) : S.TwinX ((S.plus Hs).AccBoth b) (S.EvHLast Hs) (S.sizeH Hs) (fun D H => H.tab S D)
    (S.HRows Hs) Q (kapRows p ε t εf a Q + Q * p + Hs.length * (Q * εh + Q ^ 2 * p / 2)) :=
  ⟨fun _ _ _ e => .inl (.inl (.inl e)), fun D us n k f x l =>
    have g := (descG Z.toBase k (EvHLast.ev f)).graph k (freeClash (freeLast (EvHLast.ev f)))
      (fun u m => (accH_accCLast Z ZH k f (x u m)).accG Z k (freeLast (EvHLast.ev f))) l
    ⟨g.1, g.2, hrowsLast Z ZH k f x⟩,
    fun _ _ _ i ⟨M, Rs, M', x, y⟩ => ⟨M, Rs, M', x.mono i, run_mono i y⟩, fun _ _ _ f s =>
    (pr_mono fun r E x n g => n ⟨g, le_trans (List.countP_mono_left fun p _ j => by simpa using .inl (by simpa using j))
      (s r E x E List.suffix_rfl (g.suffix (List.tail_suffix E)))⟩).trans (eventHLast_le R e0 RH (fun H m => (ZH H m).1.toForm) f s)⟩
end LazyTwins.Sys
