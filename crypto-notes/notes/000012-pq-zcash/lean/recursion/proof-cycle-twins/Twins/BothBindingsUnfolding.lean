import Twins.BothBindingsReadout
/-! The unfolding theorem off the events, for both bindings: from the log alone, and from TV. -/
open Classical
namespace LazyTwins.Sys
variable {T : Ty} {S : Sys T} {b : Com T} {D D' G E D0 : L T} {B B' : T.C → Option T.V}

theorem AccC.step (H : S.SoundBoth b) (k : S.Keys D) (h : Free (S.EvBoth b) D) {u} (x : S.AccC b D u) :
    ∃ W z, S.FineBoth b D u W z ∧ ∀ c ∈ (S.frame u.id W).kids, S.AccC b D c ∧
      ∀ j ≤ S.len c.id, ∀ y, S.At D c j y → (get (older D z) y).isSome := by
  obtain ⟨⟨o, a⟩, X, s, x⟩ := x
  obtain ⟨t, -, -, -, -, tb, -⟩ := read_tr k (freeBoth h) a
  obtain ⟨s1, s2, s3⟩ := s u x o a.1 _ tb
  obtain ⟨W, z, f, -, out, -, c⟩ := stepBoth H k h a
    ((Classical.em (b.com u.id)).elim (fun n => .inr ⟨n, _, tb, rfl⟩) fun n => .inl ⟨n, s1 n⟩) s2
  cases f.tab.symm.trans tb
  refine ⟨_, z, f, fun y m => ⟨⟨⟨_, (c y m).1⟩, X, s, s3 y m⟩, fun j le w e => ?_⟩⟩
  obtain ⟨w', e'⟩ := ver_at k h (older_suffix D z) (c y m).2 le
  cases e.uniq (e'.mono (h.get_mono (older_suffix D z)))
  obtain ⟨_, _, -, -, e', -⟩ := e'
  exact e'
/-- **Loops allowed in the premise, none in the end.** -/
theorem AccC.unf (H : S.SoundBoth b) (k : S.Keys D) (h : Free (S.EvBoth b) D) {u} (x : S.AccC b D u) : S.UnfBoth b D u := by
  suffices ∀ n u z, S.AccC b D u → S.At D u (b.an u.id) z → (older D z).length = n → S.UnfBoth b D u from
    let ⟨_, z, f, _⟩ := x.step H k h; this _ u z x f.anc rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rintro u z x a rfl
    obtain ⟨W, z', f, c⟩ := x.step H k h
    cases a.uniq f.anc
    refine .mk f fun y m => ?_
    obtain ⟨_, w, g, -⟩ := (c y m).1.step H k h
    obtain ⟨v, e⟩ := Option.isSome_iff_exists.1 ((c y m).2 _ (H.an _).1 w g.anc)
    exact ih _ (h.time_lt (get_mem e)) y w (c y m).1 g.anc rfl
theorem At.last (k : S.Keys D) {u o z} (a : run (get D) (S.ver S.reg u) = some o) (x : S.At D u (S.len u.id) z) :
    S.cls z = .step (.inl (S.dom u.id u.rk)) (S.len u.id) ∧ (get D z).map S.dg = some o.1 := by
  obtain ⟨m, ms, a1, a2, -, o', a4, a5⟩ := x
  obtain ⟨-, -, -, b2, -, -, b5, -⟩ := ver_parts k a
  rw [← a1.eq_of_length (by simp [a2, b2])] at b5
  simp only [chain, run_bind_some, run_ret, Option.some.injEq] at b5
  obtain ⟨_, c1, v, c2, rfl⟩ := b5
  cases c1.symm.trans a4
  obtain ⟨y, c3, c4⟩ := ask_iff.1 c2
  rw [a2] at c3
  cases c3.symm.trans a5
  exact ⟨cls_parse (parse_cell k a5), by rw [c4]; rfl⟩
theorem alwaysC (H : S.SoundBoth b) (K : S.Keys D0) (h : Free (S.EvBoth b) E) : S.AlwaysBoth b (S.AccC b) D0 E := by
  intro D s1 s2
  have f := h.suffix s2
  have k := K.mono f s1
  refine ⟨fun u x => ⟨x.unf H k f, fun a r => ?_⟩, fun Z hZ => ?_⟩
  · have y : S.AccC b D a := by
      induction r with
      | refl => exact x
      | tail _ c ih =>
        obtain ⟨W, z, e, j⟩ := ih.step H k f
        obtain ⟨W', i, m⟩ := c
        cases e.tab.symm.trans i; exact (j _ m).1
    obtain ⟨W, z, e, j⟩ := y.step H k f
    obtain ⟨o, ao, -⟩ := e.acc
    obtain ⟨w, aw⟩ := ver_at k f List.suffix_rfl ao le_rfl
    refine ⟨⟨w, aw, fun _ e => e.uniq aw⟩, fun c y z' ⟨W', i, m⟩ p q => ?_, fun a' o' z' r p q => ?_, fun D' i j => ?_⟩
    · cases e.tab.symm.trans i
      obtain ⟨v, g⟩ := Option.isSome_iff_exists.1 ((j c m).2 _ le_rfl y p)
      rw [(f.suffix (older_suffix D z')).get_mono (e.anc.le k (freeClash (freeBoth f)) q (H.an _).1) _ _ g]; rfl
    · obtain ⟨p1, p2⟩ := p.last k ao
      obtain ⟨q1, q2⟩ := q.last k r
      obtain ⟨e1, e2⟩ := Cls.step.inj (p1.symm.trans q1)
      have e3 : run (get D) (S.ver S.reg a) = some o := ao
      simp only [tab, r, e3, Option.bind_some, ← Sum.inl.inj e1, ← e2, Option.some.inj (q2.symm.trans p2)]
    · rw [e.tab, tab_fixed k (freeClash (freeBoth (h.suffix j))) i e.tab]
  · have : Z ⊆ ((D.filter fun p => decide (S.cls p.1 ≠ .free)).map (·.1)).toFinset := fun z m => by
      obtain ⟨a, x⟩ := hZ z m
      obtain ⟨_, _, _, v, -, -, -, y, p⟩ := x.ch k
      exact List.mem_toFinset.2 (List.mem_map.2 ⟨_, List.mem_filter.2 ⟨y, by simp [cls_parse p, Ent.cls]⟩, rfl⟩)
    have := (Finset.card_le_card this).trans (List.toFinset_card_le _)
    rwa [List.length_map, ← List.countP_eq_length_filter] at this

theorem visitBoth_ind (S : Sys T) (b : Com T) {mo : Finset (Tag T) → List (Link T) → Prop} (nil : ∀ A, mo A [])
    (cons : ∀ A l ls, (∀ R, b.key l ∈ A → mo (A.erase (b.key l)) (S.links l.id R ++ ls)) → mo A ls → mo A (l :: ls))
    (A ls) : mo A ls := by
  induction A using Finset.strongInductionOn generalizing ls with
  | _ A ih =>
    induction ls with
    | nil => exact nil A
    | cons l ls ih' => exact cons A l ls (fun R m => ih _ (Finset.erase_ssubset m) _) ih'
theorem visitBoth_cons {Rs A A' l ls} : run B (S.visitBoth b Rs A (l :: ls)) = some A' ↔
    ∃ x, Rs l = some x ∧ run B (S.fit b l x) = some () ∧ if b.key l ∈ A then S.Opened B l.id (S.gw l.id x) ∧
      run B (S.visitBoth b Rs (A.erase (b.key l)) (S.links l.id (S.gw l.id x) ++ ls)) = some A'
      else run B (S.visitBoth b Rs A ls) = some A' := by
  rw [visitBoth]
  split
  · simp_all
  · rename_i R e
    simp only [e, Option.some.injEq, exists_eq_left', run_bind_some, Opened]
    split_ifs with m
    · simp only [run_bind_some, each_pairs]
      exact ⟨fun ⟨_, a, _, c, d⟩ => ⟨a, c, d⟩, fun ⟨a, c, d⟩ => ⟨(), a, (), c, d⟩⟩
    · exact ⟨fun ⟨_, a, d⟩ => ⟨a, d⟩, fun ⟨a, d⟩ => ⟨(), a, d⟩⟩
/-- l is the link of a good object -/
def Good (S : Sys T) (D : L T) (l : Link T) : Prop := ∃ c o, S.Semi D c o ∧ l = S.link c o.2
/-- the node κ was expanded: every good object at it has true pairs and links in Y -/
def Exp (S : Sys T) (D : L T) (Y : Link T → Prop) (κ : Tag T) : Prop := ∀ u o, S.Semi D u o → κ = (u.id, u.rk, o.1) →
  ∀ W ∈ S.tab D u, S.Opened (get D) u.id (S.Lam u.id W) ∧ ∀ l ∈ S.links u.id (S.Lam u.id W), Y l
def SeenBoth (S : Sys T) (b : Com T) (D : L T) (l : Link T) : Prop := ∃ Y : Link T → Prop,
  (∀ l, Y l → (∃ x, run (get D) (S.fit b l x) = some ()) ∧ S.Exp D Y (b.key l)) ∧ Y l
theorem Exp.mono {Y Y' : Link T → Prop} (i : ∀ l, Y l → Y' l) {κ} (e : S.Exp D Y κ) : S.Exp D Y' κ :=
  fun u o a c W t => ⟨(e u o a c W t).1, fun l m => i l ((e u o a c W t).2 l m)⟩
theorem SeenBoth.out {l} (s : S.SeenBoth b D l) :
    (∃ x, run (get D) (S.fit b l x) = some ()) ∧ S.Exp D (S.SeenBoth b D) (b.key l) :=
  let ⟨Y, c, y⟩ := s; ⟨(c l y).1, (c l y).2.mono fun _ y => ⟨Y, c, y⟩⟩
theorem Good.open (H : S.SoundBoth b) (k : S.Keys D) (h : Free (S.EvBoth b) D) {l x} (g : S.Good D l)
    (f : run (get D) (S.fit b l x) = some ()) (t : S.Opened (get D) l.id (S.gw l.id x)) :
    (∀ j ∈ S.links l.id (S.gw l.id x), S.Good D j) ∧ S.Exp D (· ∈ S.links l.id (S.gw l.id x)) (b.key l) := by
  obtain ⟨c, o, a, rfl⟩ := g
  obtain ⟨W, z, F, e, out, n, j⟩ := stepBoth H k h a (fit_tied H k (freeBoth h) a f) t
  refine ⟨fun l m => ?_, fun u o' a' q W' w => ?_⟩
  · obtain ⟨y, y1, rfl⟩ := List.mem_map.1 (n ▸ m)
    exact ⟨y, _, (j y y1).1, rfl⟩
  · simp only [Com.key, link, a.tag H k (freeBoth h), Prod.mk.injEq] at q
    have tb := F.tab
    simp only [Option.mem_def, tab, a.1, a'.1, Option.bind_some, ← q.1, ← q.2.1, ← q.2.2] at tb w
    cases tb.symm.trans w
    rw [← q.1, e]; exact ⟨t, fun _ => id⟩
theorem visitBoth_raw (H : S.SoundBoth b) (k : S.Keys D) (h : Free (S.EvBoth b) D) {Rs A A' ls} (g : ∀ l ∈ ls, S.Good D l)
    (r : run (get D) (S.visitBoth b Rs A ls) = some A') : A' ⊆ A ∧ ∃ Y : Link T → Prop, (∀ l ∈ ls, Y l) ∧
    (∀ l, Y l → b.key l ∉ A' ∧ ∃ x, Rs l = some x ∧ run (get D) (S.fit b l x) = some ()) ∧
    ∀ κ ∈ A, κ ∉ A' → S.Exp D Y κ := by
  induction A, ls using S.visitBoth_ind b with
  | nil A => rw [visitBoth] at r; cases r; exact ⟨subset_rfl, fun _ => False, by simp, by simp, fun _ a c => (c a).elim⟩
  | cons A l ls ih1 ih2 =>
    obtain ⟨x, e, a, c⟩ := visitBoth_cons.1 r
    obtain ⟨g1, g2⟩ := List.forall_mem_cons.1 g
    split_ifs at c with m
    · obtain ⟨o1, o2⟩ := g1.open H k h a c.1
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
theorem shown_seen (H : S.SoundBoth b) (k : S.Keys D) (h : Free (S.EvBoth b) D) :
    S.Shown b D fun u => ∃ o, S.Semi D u o ∧ S.SeenBoth b D (S.link u o.2) := by
  rintro u ⟨o, a, s⟩ o' e W w
  cases a.1.symm.trans e
  obtain ⟨⟨x, f⟩, s⟩ := s.out
  obtain ⟨s1, s2⟩ := s u o a (by simp only [Com.key, link, a.tag H k (freeBoth h)]) W w
  have t := fit_tied H k (freeBoth h) a f
  obtain ⟨W', -, -, -, tb, -, -, e, -⟩ := t.read H k h a
  cases tb.symm.trans w
  rw [← e] at t
  obtain ⟨W', z, F, -, out, n, j⟩ := stepBoth H k h a t s1
  cases F.tab.symm.trans w
  exact ⟨fun n => (t.resolve_right fun x => n x.1).2, s1, fun c m =>
    ⟨out c, (j c m).1, s2 _ (n ▸ List.mem_map.2 ⟨c, m, rfl⟩)⟩⟩
theorem TVBoth_sound (H : S.SoundBoth b) (k : S.Keys D) (h : Free (S.EvBoth b) D) {M u Rs M'}
    (d : ∀ κ ∈ M, S.Exp D (S.SeenBoth b D) κ) (r : run (get D) (S.TVBoth b M u Rs) = some M') :
    S.AccC b D u ∧ ∀ κ ∈ M', S.Exp D (S.SeenBoth b D) κ := by
  simp only [TVBoth, run_bind_some, run_test, run_ret, Option.some.injEq] at r
  obtain ⟨o, a, _, a', A', c, rfl⟩ := r
  obtain ⟨-, Y, y1, y2, y3⟩ := visitBoth_raw H k h (fun l m => ⟨u, o, ⟨a, a'⟩, List.mem_singleton.1 m⟩) c
  have s : ∀ l, Y l → S.SeenBoth b D l := fun l y => ⟨fun j => Y j ∨ S.SeenBoth b D j, by
    rintro j (y | y)
    · obtain ⟨n, x, e, f⟩ := y2 j y
      refine ⟨⟨x, f⟩, (Classical.em (b.key j ∈ M)).elim (fun q => (d _ q).mono fun _ => .inr) fun q => (y3 _ ?_ n).mono fun _ => .inl⟩
      exact Finset.mem_sdiff.2 ⟨List.mem_toFinset.2 (List.mem_map.2 ⟨_, get_mem e, rfl⟩), q⟩
    · exact ⟨y.out.1, y.out.2.mono fun _ => .inr⟩, .inl y⟩
  exact ⟨⟨⟨o, a, a'⟩, _, shown_seen H k h, o, ⟨a, a'⟩, s _ (y1 _ List.mem_cons_self)⟩, fun κ x =>
    (Finset.mem_union.1 x).elim (d κ) fun x => (y3 κ (Finset.mem_sdiff.1 x).1 (Finset.mem_sdiff.1 x).2).mono s⟩
theorem AccBoth.accC (H : S.SoundBoth b) (k : S.Keys D) (h : Free (S.EvBoth b) D) {u} (x : S.AccBoth b D u) : S.AccC b D u := by
  obtain ⟨M, Rs, M', m, r⟩ := x
  refine (TVBoth_sound H k h ?_ r).1
  clear r
  induction m with
  | nil => simp
  | run _ r ih => exact (TVBoth_sound H k h ih r).2
  | union _ _ a c => exact fun g x => (Finset.mem_union.1 x).elim (a g) (c g)
/-- **The unfolding theorem off the events**, any of the twins. -/
theorem alwaysBoth (H : S.SoundBoth b) (K : S.Keys D0) (h : Free (S.EvBoth b) E) : S.AlwaysBoth b (S.AccBoth b) D0 E :=
  fun D s1 s2 => ⟨fun u x => (alwaysC H K h D s1 s2).1 u (x.accC H (K.mono (h.suffix s2) s1) (h.suffix s2)),
    (alwaysC H K h D s1 s2).2⟩
theorem MemoBoth.mono (h : ∀ c v, B c = some v → B' c = some v) {M} (m : S.MemoBoth b B M) : S.MemoBoth b B' M := by
  induction m with
  | nil => exact .nil
  | run _ r ih => exact .run ih (run_mono h r)
  | union _ _ a c => exact .union a c
/-- the validator's memo stays a memo, and a run that accepts is accepted on the log -/
theorem MemoBoth.ends {M u Rs r} (m : S.MemoBoth b (get D) M) (x : Ends (S.TVBoth b M u Rs) D r E) :
    S.MemoBoth b (get E) (r.getD M) ∧ (r.isSome → S.AccBoth b E u) := by
  cases r with
  | none => exact ⟨m.mono x.keep, by simp⟩
  | some M' => exact ⟨.run (m.mono x.keep) x.ran, fun _ => ⟨M, Rs, M', m.mono x.keep, x.ran⟩⟩
end LazyTwins.Sys
