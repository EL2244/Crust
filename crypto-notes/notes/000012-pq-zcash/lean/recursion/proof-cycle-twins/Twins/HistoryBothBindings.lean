import Twins.HistoryChances
import Twins.FourTwinsUnfolding
import Twins.UnfoldingGraph
/-! History formats under TVBoth (either binding, marks kept across runs), light or full. -/
open Classical
namespace LazyTwins.Sys
variable {T : Ty} {U : HTy} (S : Sys T) (b : Com T) (Hs : List (HSys T U))
def EvHBoth (D : L T) (c : T.C) (v : T.V) : Prop := S.EvBoth b D c v ∨ ∃ H ∈ Hs, H.Ev S D c v
def SpentHBoth {α} (P : P T α) (D₀ : L T) (Q : ℕ) : Prop :=
  ∀ r E, Ends P D₀ r E → ∀ D, D <:+ E → Free (S.EvHBoth b Hs) D.tail → S.sizeH Hs D ≤ Q
/-- each format is sound; in a full twin its id is its own, hashed, without links, no node's; a link shows the last state -/
def SoundH : Prop := ∀ H ∈ Hs, H.Sound S ∧ (H.ls ≠ none → (∀ H' ∈ Hs, H'.hid = H.hid → H'.ls ≠ none → H' = H) ∧ ¬ b.com H.hid ∧
  (∀ R, (S.plus Hs).links H.hid R = []) ∧ (∀ u : Node T, u.id = H.hid → ∀ B, run B (S.ver S.reg u) = none) ∧
  ∀ t, ∀ x ∈ t.head?, (b.tag (H.xi t)).2 = S.dg x.2)
/-- the history clause of the unfolding theorem, at every moment; z is the parent's anchor -/
def HistsBoth (D0 E : L T) : Prop := ∀ D, D0 <:+ D → D <:+ E → ∀ u, (S.plus Hs).AccBoth b D u →
  ∀ a, Relation.ReflTransGen (S.Child D) u a → ∀ W ∈ S.tab D a, ∀ z, S.At D a (b.an a.id) z → ∀ H ∈ Hs, ∀ c ∈ H.hist a.id W,
    (run (get (older D z)) (H.ver S c)).isSome ∧ ∃ w, H.Got S D c w ∧ ∀ D', D <:+ D' → D' <:+ E → H.tab S D' c = some w
/-- each history proof in the rows has the valid table tb, with pairs true under B in a full twin -/
def HRows (B : T.C → Option T.V) (l : List (Row T)) (tb : HSys T U → HNode T U → Option U.W) : Prop :=
  ∀ n ∈ l, ∀ H ∈ Hs, ∀ c ∈ H.hist n.id n.W, ∃ w ∈ tb H c, H.valid c.x w ∧
    (H.ls ≠ none → ∀ q ∈ S.pairs H.hid (H.Lam w), ∃ v ∈ B q.1, S.ok q.2 v)
def _root_.LazyTwins.WorldMemo.Cheap (S : Sys T) (k : ℕ) : WorldMemo T → Prop
  | .stop => True
  | .call _ j => ∀ v, (j v).Cheap S k
  | .check u _ j => Len (S.ver S.reg u) k ∧ ∀ x, (j x).Cheap S k
def GoodH (D : L T) (l : Link T) : Prop :=
  S.Good D l ∨ ∃ H ∈ Hs, ∃ c t, run (get D) (H.ver S c) = some t ∧ l ∈ H.link c t
def ExpH (D : L T) (Y : Link T → Prop) (κ : Tag T) : Prop := ∀ l x, S.GoodH Hs D l → b.key l = κ →
  run (get D) (S.fit b l x) = some () → S.Opened (get D) l.id (S.gw l.id x) ∧ ∀ j ∈ (S.plus Hs).links l.id (S.gw l.id x), Y j
def SeenH (D : L T) (l : Link T) : Prop := ∃ Y : Link T → Prop,
  (∀ l, Y l → (∃ x, run (get D) (S.fit b l x) = some ()) ∧ S.ExpH b Hs D Y (b.key l)) ∧ Y l
variable {S b Hs} {H : HSys T U} {D D' E D0 : L T}
theorem EvHBoth.ev (h : Free (S.EvHBoth b Hs) D) : Free (S.EvBoth b) D := h.mono fun _ _ _ => .inl
theorem EvHBoth.h (h : Free (S.EvHBoth b Hs) D) (m : H ∈ Hs) : Free (H.Ev S) D := h.mono fun _ _ _ e => .inr ⟨H, m, e⟩
theorem plus_fit (l x) : (S.plus Hs).fit b l x = S.fit b l x := by
  have h : ∀ d c bs ss g, (S.plus Hs).down d c bs ss g = S.down d c bs ss g := fun d c bs => by
    induction bs with
    | nil => exact fun _ _ => rfl
    | cons b bs ih => rintro (_ | ⟨s, ss⟩) g; rfl; simp only [down, ih]; rfl
  have : ∀ d n m c, (S.plus Hs).col d n m c = S.col d n m c := fun d n m c => funext fun y => by simp only [col, h]; rfl
  cases x; rfl; simp only [fit, this]; rfl
theorem plus_gw (i x) : (S.plus Hs).gw i x = S.gw i x := by cases x <;> rfl
theorem ExpH.mono {Y Y' : Link T → Prop} (i : ∀ l, Y l → Y' l) {κ} (e : S.ExpH b Hs D Y κ) : S.ExpH b Hs D Y' κ :=
  fun l x g c f => ⟨(e l x g c f).1, fun j m => i j ((e l x g c f).2 j m)⟩
theorem SeenH.out {l} (s : S.SeenH b Hs D l) :
    (∃ x, run (get D) (S.fit b l x) = some ()) ∧ S.ExpH b Hs D (S.SeenH b Hs D) (b.key l) :=
  let ⟨Y, c, y⟩ := s; ⟨(c l y).1, (c l y).2.mono fun _ y => ⟨Y, c, y⟩⟩
theorem fit_hashed {B l x} (n : ¬ b.com l.id) (f : run B (S.fit b l x) = some ()) :
    S.Hashed B l.id (S.gw l.id x) l.lam ∧ l.v0 = S.ev (S.gw l.id x) l.xi := by
  cases x <;> simp only [fit, run_bind_some, run_test] at f
  · obtain ⟨v, a, _, c, -⟩ := f; exact ⟨⟨v, a, c.1⟩, c.2.1⟩
  · obtain ⟨_, c, -⟩ := f; exact (n c.1).elim
theorem link_ls {c t l} (h : l ∈ H.link c t) : H.ls ≠ none ∧ l.xi = H.xi t := by
  obtain ⟨x, e, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨fun n => by simp [n] at e, rfl⟩
theorem last_fix (F : H.Form S) (h : Free (H.Ev S) D) {c c' t t'} (a : run (get D) (H.ver S c) = some t)
    (a' : run (get D) (H.ver S c') = some t') (e : ∀ x ∈ t.head?, ∀ y ∈ t'.head?, S.dg x.2 = S.dg y.2) : c.bs = c'.bs := by
  simp only [HSys.ver, run_bind_some, run_test, run_ret, Option.some.injEq] at a a'
  obtain ⟨-, a1, t, a2, -, -, -, -, rfl⟩ := a
  obtain ⟨-, b1, t', b2, -, -, -, -, rfl⟩ := a'
  obtain ⟨e1, -, i⟩ := HSys.chain_rd F h a2
  obtain ⟨e2, -, j⟩ := HSys.chain_rd F h b2
  rw [← e1, List.length_map] at a1; rw [← e2, List.length_map] at b1
  rcases t with _ | ⟨x, t⟩; · cases a1
  rcases t' with _ | ⟨y, t'⟩; · cases b1
  obtain ⟨i1, i2⟩ := i x t rfl
  obtain ⟨j1, j2⟩ := j y t' rfl
  rw [Nat.succ.inj a1] at i1 i2; rw [Nat.succ.inj b1] at j1 j2
  obtain rfl : x = y := Option.some.inj (((HSys.ask_has F i1).find (HSys.freeClash h)).symm.trans
    (e x rfl y rfl ▸ (HSys.ask_has F j1).find (HSys.freeClash h)))
  rw [← e1, ← e2, ← HSys.deco_clear (H := H) (S := S) (D := D) t, Option.some.inj (i2.symm.trans j2), HSys.deco_clear]
variable [Nonempty T.V] (Z : S.SoundBoth b) (ZH : S.SoundH b Hs) (k : S.Keys D) (h : Free (S.EvHBoth b Hs) D)
include Z ZH k h
theorem GoodH.open {l x} (g : S.GoodH Hs D l) (f : run (get D) (S.fit b l x) = some ()) (t : S.Opened (get D) l.id (S.gw l.id x)) :
    (∀ j ∈ (S.plus Hs).links l.id (S.gw l.id x), S.GoodH Hs D j) ∧
      S.ExpH b Hs D (· ∈ (S.plus Hs).links l.id (S.gw l.id x)) (b.key l) := by
  have h2 := EvHBoth.ev h
  refine ⟨fun j m => ?_, fun l' x' g' q f' => ?_⟩
  · rcases g with g | ⟨H, hH, c, o, -, a⟩
    · refine (List.mem_append.1 m).imp ((g.open Z k h2 f t).1 j) fun m => ?_
      obtain ⟨H, hH, m⟩ := List.mem_flatMap.1 m
      obtain ⟨c, o, a, rfl⟩ := g
      obtain ⟨W, _, -, -, -, -, va, e, -⟩ := (fit_tied Z k (freeBoth h2) a f).read Z k h2 a
      obtain ⟨out, a, i⟩ := hist_run (ZH H hH).1 (k.const h) (fun _ _ => id) va (e ▸ t :)
      obtain ⟨y, y1, y2⟩ := List.mem_filterMap.1 (i ▸ (e ▸ m :))
      exact ⟨H, hH, y, _, a y y1, y2⟩
    · rw [link_id a, ((ZH H hH).2 (link_ls a).1).2.2.1] at m; cases m
  have i : l'.id = l.id := congrArg Prod.fst q
  rcases g with g | ⟨H, hH, c, o, a, e⟩ <;> rcases g' with ⟨c', o', a', rfl⟩ | ⟨H', hH', c', o', a', e'⟩
  · obtain ⟨W, _, -, -, tb, -, -, w, -⟩ := (fit_tied Z k (freeBoth h2) a' f').read Z k h2 a'
    obtain ⟨c, o, a, rfl⟩ := g
    obtain ⟨W', _, -, -, tb', -, -, w', -⟩ := (fit_tied Z k (freeBoth h2) a f).read Z k h2 a
    simp only [Com.key, link, a.tag Z k (freeBoth h2), a'.tag Z k (freeBoth h2), Prod.mk.injEq] at q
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
    have bs := last_fix z1.toForm (EvHBoth.h h hH) a a' fun x hx y hy => by
      rw [← z4 _ x hx, ← z4 _ y hy, ← (link_ls e).2, ← (link_ls e').2]
      exact (congrArg (·.2.2) q).symm
    have lm : l'.lam = l.lam := by
      obtain ⟨_, y, rfl⟩ := Option.map_eq_some_iff.1 e
      obtain ⟨_, y', rfl⟩ := Option.map_eq_some_iff.1 e'
      rw [bs, y'] at y; cases y; rfl
    rw [((fit_hashed (link_id e' ▸ z3) f').1.uniq k (freeClash (freeBoth h2)) (lm ▸ (fit_hashed (link_id e ▸ z3) f).1)).2, i]
    exact ⟨t, fun _ => id⟩
theorem visitH_raw {Rs A A' ls} (g : ∀ l ∈ ls, S.GoodH Hs D l) (r : run (get D) ((S.plus Hs).visitBoth b Rs A ls) = some A') :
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
    · obtain ⟨o1, o2⟩ := g1.open Z ZH k h a c.1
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
theorem accH_seen {u} (x : (S.plus Hs).AccBoth b D u) : ∃ o, S.Semi D u o ∧ S.SeenH b Hs D (S.link u o.2) := by
  have one : ∀ {M u Rs M'}, (∀ κ ∈ M, S.ExpH b Hs D (S.SeenH b Hs D) κ) → run (get D) ((S.plus Hs).TVBoth b M u Rs) = some M' →
      (∃ o, S.Semi D u o ∧ S.SeenH b Hs D (S.link u o.2)) ∧ ∀ κ ∈ M', S.ExpH b Hs D (S.SeenH b Hs D) κ := by
    intro M u Rs M' d r
    simp only [TVBoth, run_bind_some, run_test, run_ret, Option.some.injEq, plus_ver] at r
    obtain ⟨o, a, _, a', A', c, rfl⟩ := r
    obtain ⟨-, Y, y1, y2, y3⟩ := visitH_raw Z ZH k h (fun l m => .inl ⟨u, o, ⟨a, a'⟩, List.mem_singleton.1 m⟩) c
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
theorem seenH_step {u o W} (a : S.Semi D u o) (s : S.SeenH b Hs D (S.link u o.2)) (w : S.tab D u = some W) :
    S.Tied b D u o (S.Lam u.id W) ∧ S.Opened (get D) u.id (S.Lam u.id W) ∧
    (∀ c ∈ (S.frame u.id W).kids, ∃ o, S.Semi D c o ∧ S.SeenH b Hs D (S.link c o.2)) ∧ ∃ z, S.At D u (b.an u.id) z ∧
    ∀ H ∈ Hs, ∀ c ∈ H.hist u.id W, (run (get (older D z)) (H.ver S c)).isSome ∧ ∃ w, H.Got S D c w := by
  have h2 := EvHBoth.ev h
  obtain ⟨⟨x, f⟩, s⟩ := s.out
  obtain ⟨s1, s2⟩ := s _ x (.inl ⟨u, o, a, rfl⟩) rfl f
  have t := fit_tied Z k (freeBoth h2) a f
  obtain ⟨W', z, F, e, out, n, j⟩ := stepBoth Z k h2 a t s1
  cases F.tab.symm.trans w
  simp only [link, ← e] at t s1 s2 n
  refine ⟨t, s1, fun c m => ⟨out c, (j c m).1, s2 _ (List.mem_append_left _ (n ▸ List.mem_map.2 ⟨c, m, rfl⟩))⟩,
    z, F.anc, fun H m c hc => ?_⟩
  obtain ⟨x, -, va, -⟩ := F.valid
  have up := h.get_mono (older_suffix D z)
  obtain ⟨out, a, i⟩ := hist_run (ZH H m).1 (k.const h) up va fun q m => let ⟨v, a, b, _⟩ := F.gates q m; ⟨v, a, b⟩
  have y : ∀ l ∈ H.link c (out c), ∃ R ∈ H.rcd S D l.lam, l.v0 = S.ev R l.xi ∧ S.Opened (get D) H.hid R := fun l e => by
    obtain ⟨⟨x, f⟩, s⟩ := (s2 l (List.mem_append_right _ (List.mem_flatMap.2 ⟨H, m, i ▸ List.mem_filterMap.2 ⟨c, hc, e⟩⟩))).out
    have r := fit_hashed (link_id e ▸ ((ZH H m).2 (link_ls e).1).2.1) f
    have r3 := (s l x (.inr ⟨H, m, c, _, run_mono up (a c hc), e⟩) rfl f).1
    rw [link_id e] at r r3
    exact ⟨_, rcd_of k (freeClash (freeBoth h2)) r.1, r.2, r3⟩
  obtain ⟨w, w1, w2, w3⟩ := HSys.readout (ZH H m).1 (EvHBoth.h h m) (run_mono up (a c hc)) fun l e => let ⟨R, a, b, _⟩ := y l e; ⟨R, a, b⟩
  refine ⟨by rw [a c hc]; rfl, w, w1, w2, fun n => ?_⟩
  obtain ⟨l, l1, l2⟩ := w3 n
  obtain ⟨R, r1, -, r2⟩ := y l l1
  cases l2.symm.trans r1
  exact r2
theorem accH_accC {u} (x : (S.plus Hs).AccBoth b D u) : S.AccC b D u := by
  obtain ⟨o, a, s⟩ := accH_seen Z ZH k h x
  refine ⟨⟨o, a⟩, fun u => ∃ o, S.Semi D u o ∧ S.SeenH b Hs D (S.link u o.2), ?_, o, a, s⟩
  rintro u ⟨o, a, s⟩ o' e W w
  cases a.1.symm.trans e
  obtain ⟨t, s1, s2, -⟩ := seenH_step Z ZH k h a s w
  exact ⟨fun n => (t.resolve_right fun x => n x.1).2, s1, s2⟩
theorem accH_reach {u a} (x : (S.plus Hs).AccBoth b D u) (r : Relation.ReflTransGen (S.Child D) u a) :
    ∃ o, S.Semi D a o ∧ S.SeenH b Hs D (S.link a o.2) := by
  induction r with
  | refl => exact accH_seen Z ZH k h x
  | tail _ y ih => obtain ⟨W, t, m⟩ := y; obtain ⟨o, a, s⟩ := ih; exact (seenH_step Z ZH k h a s t).2.2.1 _ m
theorem visitH_tight {Rs A ls} (g : ∀ l ∈ ls, S.GoodH Hs D l) : Tight (S.EvHBoth b Hs) D ((S.plus Hs).visitBoth b Rs A ls) := by
  have h2 := EvHBoth.ev h
  have up : ∀ {P : P T Unit}, Tight (S.EvBoth b) D P → Tight (S.EvHBoth b Hs) D P := fun t r E x =>
    (t r E x).imp_right fun ⟨p, a, c⟩ => ⟨p, a, c.imp_right fun n f => n (EvHBoth.ev f)⟩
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
      · exact up (fit_tight Z k (freeBoth h2) a)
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
        (List.mem_append.1 q).elim ((g1.open Z ZH k h f (each_pairs.1 t)).1 j) (g2 j)
      rcases g1 with ⟨c, o, a, rfl⟩ | ⟨H, m, c, o, a, e⟩
      · obtain ⟨_, _, _, _, -, -, -, -, -, r, -⟩ := (fit_tied Z k (freeBoth h2) a f).read Z k h2 a
        exact r.tight h
      · obtain ⟨v, y, -⟩ := (fit_hashed (link_id e ▸ ((ZH H m).2 (link_ls e).1).2.1) f).1
        obtain ⟨z, y1, y2⟩ := ask_has k (e := .rcd ..) y
        exact (reg_rec Z h2 y1 y2).tight h
    · exact ih2 g2
end LazyTwins.Sys
