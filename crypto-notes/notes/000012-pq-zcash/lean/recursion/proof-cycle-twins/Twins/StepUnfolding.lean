import Twins.LastStepDefs
/-! Table lemmas, the step lemma and unfolding off the events, with the last-step event. -/
open Classical
namespace LazyTwins.Sys
variable {T : Ty} {S : Sys T} {b : Com T} {D D' G E D0 : L T}
theorem upto_eq {z v} (h : get D z = some v) : upto D z = (z, v) :: older D z := by
  induction D with
  | nil => cases h
  | cons p D ih =>
    unfold get at h; unfold upto older; split_ifs at h ⊢ with e
    · cases h; cases e; rfl
    · exact ih h
theorem upto_suffix (D : L T) (z) : upto D z <:+ D := by
  induction D with
  | nil => exact List.suffix_rfl
  | cons p D ih => unfold upto; split_ifs; exacts [List.suffix_rfl, ih.trans (List.suffix_cons _ _)]
theorem anchor_older (k : S.Keys D) (h : Free S.EvLast D) {u o W z} (a : S.Semi D u o) (tb : S.tab D u = some W)
    (az : S.At D u (S.len u.id) z) (t : S.Opened (get D) u.id (S.Lam u.id W)) :
    S.Opened (get (upto D z)) u.id (S.Lam u.id W) :=
  let ⟨_, _, _, _, _, _, _, m, _⟩ := az.ch k; upto_eq (h.get m) ▸ gates_upto k h a tb az m t
theorem Tied.sat (H : S.SoundBoth b) (k : S.Keys D) (h : Free S.Ev D) {u o R} (a : S.Semi D u o) (r : S.Tied b D u o R) :
    ∃ W, S.tab D u = some W ∧ S.Sat D u W ∧ S.Lam u.id W = R := by
  rcases r with ⟨n, ⟨w, r, g⟩, v0⟩ | ⟨n, W, r, rfl⟩
  · obtain ⟨t, x, c, e1, -, tb, hx, P⟩ := read_tr k h a
    obtain ⟨ρ, r1, r2⟩ := Option.map_eq_some_iff.1 P.2.1
    have f := (ask_has k (e := .rcd ..) r).find (freeClash h)
    simp only [Ent.cls, g] at f
    obtain ⟨va, e⟩ := H.HHashed ⟨u.id, u.rk, x⟩ u.lam R t _ _ n P (by simp [r1, (c.last r1).1, sideP, r2, f]) (e1 ▸ v0)
    exact ⟨_, tb, ⟨x, hx, va⟩, e⟩
  · obtain ⟨W', t, s⟩ := finds H k h n a
    cases r.symm.trans t
    exact ⟨_, r, s, rfl⟩
/-- if b.com holds for the id, the table satisfies the circuit; any record that fits gives a satisfying table with that record's gate words -/
theorem readout_table (H : S.SoundBoth b) (k : S.Keys D) (h : Free S.Ev D) {u o} (a : S.Semi D u o) :
    (b.com u.id → ∃ W ∈ S.tab D u, S.Sat D u W) ∧ ∀ y, run (get D) (S.fit b (S.link u o.2) y) = some () →
      ∃ W ∈ S.tab D u, S.Sat D u W ∧ S.Lam u.id W = S.gw u.id y :=
  ⟨fun n => finds H k h n a, fun _ f => (fit_tied H k h a f).sat H k h a⟩
theorem readout_table_log (H : S.SoundL) (k : S.Keys D) (h : Free S.Ev D) {u o} (a : S.Semi D u o) :
    ∃ W ∈ S.tab D u, S.Sat D u W :=
  let ⟨_, x, _, _, _, tb, hx, P⟩ := read_tr k h a; ⟨_, tb, x, hx, H.HProof _ _ _ _ _ P⟩
/-- **Step lemma.** -/
theorem children_step (H : S.Base) (k : S.Keys D) (h : Free S.EvLast D) {u o W} (a : S.Semi D u o) (tb : S.tab D u = some W)
    (va : S.Sat D u W) (t : S.Opened (get D) u.id (S.Lam u.id W)) : ∃ z, S.FineLast D u W z ∧
    ∀ c ∈ (S.frame u.id W).kids, (∃ r, S.Semi D c r) ∧ ∀ y, S.At D c (S.len c.id) y →
      (get (older D z) y).isSome ∧ S.size (older D y) < S.size (older D z) := by
  obtain ⟨x, hx, va⟩ := va
  obtain ⟨z, az⟩ := ver_at k h List.suffix_rfl a.1 le_rfl
  obtain ⟨c1, c2, c3, out, c4, -⟩ := core H k (freeLast h) (upto_suffix D z) a hx va (anchor_older k h a tb az t)
  refine ⟨z, ⟨tb, az, ⟨o, a.1, a.2⟩, ⟨x, hx, va, out, c4⟩, c1, c2, c3⟩, fun c m => ?_⟩
  obtain ⟨s1, s2⟩ := (stepL H k h a tb hx va t).2 c m
  refine ⟨s1, fun y ay => ⟨?_, s2 y z ay az⟩⟩
  have lt := s2 y z ay az
  obtain ⟨_, _, _, v, -, -, -, mz, -⟩ := az.ch k
  obtain ⟨_, _, _, w, -, -, -, my, -⟩ := ay.ch k
  rcases h.tri my mz with e | e | e
  · cases e; exact lt.false.elim
  · rw [(h.suffix (older_suffix D z)).get e]; rfl
  · rw [h.older_eq (older_suffix D y) e] at lt
    exact absurd (size_suf (older_suffix _ _)) lt.not_ge
/-- u is good and lies in a set, loops allowed, whose good members have satisfying tables with true, logged
pairs and children in the set -/
def AccG (S : Sys T) (D : L T) (u : Node T) : Prop := (∃ o, S.Semi D u o) ∧ ∃ X : Node T → Prop, X u ∧ ∀ a o, X a →
  S.Semi D a o → ∃ W ∈ S.tab D a, S.Sat D a W ∧ S.Opened (get D) a.id (S.Lam a.id W) ∧ ∀ c ∈ (S.frame a.id W).kids, X c
theorem AccG.step (H : S.Base) (k : S.Keys D) (h : Free S.EvLast D) {u} (x : S.AccG D u) :
    ∃ W z, S.FineLast D u W z ∧ ∀ c ∈ (S.frame u.id W).kids, S.AccG D c ∧ ∀ y, S.At D c (S.len c.id) y →
      (get (older D z) y).isSome ∧ S.size (older D y) < S.size (older D z) := by
  obtain ⟨⟨o, a⟩, X, x, s⟩ := x
  obtain ⟨W, tb, va, t, j⟩ := s u o x a
  obtain ⟨z, f, c⟩ := children_step H k h a tb va t
  exact ⟨W, z, f, fun y m => ⟨⟨(c y m).1, X, j y m, s⟩, (c y m).2⟩⟩
theorem AccG.ind (H : S.Base) (k : S.Keys D) (h : Free S.EvLast D) {mo : ℕ → Node T → Prop}
    (st : ∀ n u W z, S.FineLast D u W z → (∀ c ∈ (S.frame u.id W).kids, mo n c) → mo (n + 1) u) {n u} (x : S.AccG D u)
    (l : S.size D ≤ n) : mo n u := by
  suffices ∀ n u z, S.AccG D u → S.At D u (S.len u.id) z → S.size (older D z) < n → mo n u by
    obtain ⟨_, z, f, -⟩ := x.step H k h
    obtain ⟨_, _, _, v, -, -, -, m, p⟩ := f.node.ch k
    exact this n u z x f.node ((size_lt (older_cons (h.get m)) p).trans_le l)
  intro n
  induction n with
  | zero => exact fun _ _ _ _ l => nomatch l
  | succ n ih =>
    intro u z a x l
    obtain ⟨W, z', f, c⟩ := a.step H k h
    cases x.uniq f.node
    refine st n u W z f fun y m => ?_
    obtain ⟨_, w, g, -⟩ := (c y m).1.step H k h
    exact ih y w (c y m).1 g.node (((c y m).2 w g.node).2.trans_le (Nat.le_of_lt_succ l))
theorem AccG.unf (H : S.Base) (k : S.Keys D) (h : Free S.EvLast D) {u} (x : S.AccG D u) : S.UnfLast D u :=
  x.ind H k h (mo := fun _ u => S.UnfLast D u) (fun _ _ _ _ => .mk) le_rfl
theorem FineLast.out {ev} (h : Free ev D') (s : D <:+ D') {u W z} (f : S.FineLast D u W z) :
    S.Sat D' u W ∧ S.Opened (get D') u.id (S.Lam u.id W) :=
  ⟨let ⟨x, a, c, _⟩ := f.valid; ⟨x, run_mono (h.get_mono s) a, c⟩, fun q m =>
    let ⟨v, a, c, _⟩ := f.gates q m; ⟨v, h.get_mono ((upto_suffix D z).trans s) _ _ a, c⟩⟩
theorem AccG.later (H : S.Base) (k : S.Keys D) (h : Free S.EvLast D') (s : D <:+ D') {u} (x : S.AccG D u) : S.AccG D' u := by
  refine ⟨x.1.imp fun _ a => ⟨run_mono (h.get_mono s) a.1, a.2⟩, S.AccG D, x, fun a _ y _ => ?_⟩
  obtain ⟨W, z, f, c⟩ := y.step H k (h.suffix s)
  exact ⟨W, tab_fixed k (freeClash (freeLast h)) s f.tab, (f.out h s).1, (f.out h s).2, fun y m => (c y m).1⟩
theorem AccL.accG (H : S.SoundL) (k : S.Keys D) (h : Free S.Ev D) {u} (x : S.AccL D u) : S.AccG D u :=
  let ⟨a, X, x, c⟩ := x
  ⟨a, X, x, fun y _ i j => let ⟨W, t, s⟩ := readout_table_log H k h j; ⟨W, t, s, c y i W t (s.imp fun _ => And.right)⟩⟩
theorem AccC.accG (H : S.SoundBoth b) (k : S.Keys D) (h : Free S.Ev D) {u} (x : S.AccC b D u) : S.AccG D u := by
  obtain ⟨a, X, s, x⟩ := x
  refine ⟨a, X, x, fun y o i j => ?_⟩
  obtain ⟨t, -, -, -, -, tb, -⟩ := read_tr k h j
  obtain ⟨s1, s2, s3⟩ := s y i o j.1 _ tb
  obtain ⟨W, w, va, -⟩ := Tied.sat H k h j
    ((Classical.em (b.com y.id)).elim (fun n => .inr ⟨n, _, tb, rfl⟩) fun n => .inl ⟨n, s1 n⟩)
  cases w.symm.trans tb
  exact ⟨_, tb, va, s2, s3⟩
theorem stepE (H : S.SoundBoth b) (k : S.Keys D) (h : Free S.Ev D) {u o R} (a : S.Semi D u o) (r : S.Tied b D u o R)
    (t : S.Opened (get D) u.id R) : ∃ W, S.tab D u = some W ∧ S.Lam u.id W = R ∧ ∃ out : Node T → T.G × Ct T,
      S.links u.id R = (S.frame u.id W).kids.map (fun c => S.link c (out c).2) ∧
      ∀ c ∈ (S.frame u.id W).kids, S.Semi D c (out c) ∧ run (get D) (S.ver S.reg c) = some (out c) := by
  obtain ⟨W, tb, ⟨x, hx, va⟩, rfl⟩ := r.sat H k h a
  obtain ⟨-, -, -, out, c4, c5⟩ := core H.toBase k h List.suffix_rfl a hx va t
  exact ⟨W, tb, rfl, out, c4.links, c5⟩
theorem alwaysG (H : S.Base) (K : S.Keys D0) (h : Free S.EvLast E) : S.AlwaysLast S.AccG D0 E := by
  intro D s1 s2
  have f := h.suffix s2
  have k := K.mono f s1
  refine ⟨fun u x => ⟨x.unf H k f, fun a r => ?_⟩, fun Z hZ => ?_⟩
  · have y : S.AccG D a := by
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
      exact e.node.uniq q ▸ ((j c m).2 y p).1
    · obtain ⟨p1, p2⟩ := p.last k ao
      obtain ⟨q1, q2⟩ := q.last k r
      obtain ⟨e1, e2⟩ := Cls.step.inj (p1.symm.trans q1)
      have e3 : run (get D) (S.ver S.reg a) = some o := ao
      simp only [tab, r, e3, Option.bind_some, ← Sum.inl.inj e1, ← e2, Option.some.inj (q2.symm.trans p2)]
    · rw [e.tab, tab_fixed k (freeClash (freeLast (h.suffix j))) i e.tab]
  · have : Z ⊆ ((D.filter fun p => decide (S.cls p.1 ≠ .free)).map (·.1)).toFinset := fun z m => by
      obtain ⟨a, x⟩ := hZ z m
      obtain ⟨_, _, _, v, -, -, -, y, p⟩ := x.ch k
      exact List.mem_toFinset.2 (List.mem_map.2 ⟨_, List.mem_filter.2 ⟨y, by simp [cls_parse p, Ent.cls]⟩, rfl⟩)
    have := (Finset.card_le_card this).trans (List.toFinset_card_le _)
    rwa [List.length_map, ← List.countP_eq_length_filter] at this

theorem Good.openE (H : S.SoundBoth b) (k : S.Keys D) (h : Free S.Ev D) {l x} (g : S.Good D l)
    (f : run (get D) (S.fit b l x) = some ()) (t : S.Opened (get D) l.id (S.gw l.id x)) :
    (∀ j ∈ S.links l.id (S.gw l.id x), S.Good D j) ∧ S.Exp D (· ∈ S.links l.id (S.gw l.id x)) (b.key l) := by
  obtain ⟨c, o, a, rfl⟩ := g
  obtain ⟨W, F, e, out, n, j⟩ := stepE H k h a (fit_tied H k h a f) t
  refine ⟨fun l m => ?_, fun u o' a' q W' w => ?_⟩
  · obtain ⟨y, y1, rfl⟩ := List.mem_map.1 (n ▸ m)
    exact ⟨y, _, (j y y1).1, rfl⟩
  · simp only [Com.key, link, a.tag H k h, Prod.mk.injEq] at q
    have tb := F
    simp only [Option.mem_def, tab, a.1, a'.1, Option.bind_some, ← q.1, ← q.2.1, ← q.2.2] at tb w
    cases tb.symm.trans w
    rw [← q.1, e]; exact ⟨t, fun _ => id⟩
theorem visitBoth_rawE (H : S.SoundBoth b) (k : S.Keys D) (h : Free S.Ev D) {Rs A A' ls} (g : ∀ l ∈ ls, S.Good D l)
    (r : run (get D) (S.visitBoth b Rs A ls) = some A') : A' ⊆ A ∧ ∃ Y : Link T → Prop, (∀ l ∈ ls, Y l) ∧
    (∀ l, Y l → b.key l ∉ A' ∧ ∃ x, Rs l = some x ∧ run (get D) (S.fit b l x) = some ()) ∧
    ∀ κ ∈ A, κ ∉ A' → S.Exp D Y κ := by
  induction A, ls using S.visitBoth_ind b with
  | nil A => rw [visitBoth] at r; cases r; exact ⟨subset_rfl, fun _ => False, by simp, by simp, fun _ a c => (c a).elim⟩
  | cons A l ls ih1 ih2 =>
    obtain ⟨x, e, a, c⟩ := visitBoth_cons.1 r
    obtain ⟨g1, g2⟩ := List.forall_mem_cons.1 g
    split_ifs at c with m
    · obtain ⟨o1, o2⟩ := g1.openE H k h a c.1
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
theorem shown_seenE (H : S.SoundBoth b) (k : S.Keys D) (h : Free S.Ev D) :
    S.Shown b D fun u => ∃ o, S.Semi D u o ∧ S.SeenBoth b D (S.link u o.2) := by
  rintro u ⟨o, a, s⟩ o' e W w
  cases a.1.symm.trans e
  obtain ⟨⟨x, f⟩, s⟩ := s.out
  obtain ⟨s1, s2⟩ := s u o a (by simp only [Com.key, link, a.tag H k h]) W w
  have t := fit_tied H k h a f
  obtain ⟨W', tb, -, e⟩ := t.sat H k h a
  cases tb.symm.trans w
  rw [← e] at t
  obtain ⟨W', F, -, out, n, j⟩ := stepE H k h a t s1
  cases F.symm.trans w
  exact ⟨fun n => (t.resolve_right fun x => n x.1).2, s1, fun c m =>
    ⟨out c, (j c m).1, s2 _ (n ▸ List.mem_map.2 ⟨c, m, rfl⟩)⟩⟩
theorem TVBoth_soundE (H : S.SoundBoth b) (k : S.Keys D) (h : Free S.Ev D) {M u Rs M'}
    (d : ∀ κ ∈ M, S.Exp D (S.SeenBoth b D) κ) (r : run (get D) (S.TVBoth b M u Rs) = some M') :
    S.AccC b D u ∧ ∀ κ ∈ M', S.Exp D (S.SeenBoth b D) κ := by
  simp only [TVBoth, run_bind_some, run_test, run_ret, Option.some.injEq] at r
  obtain ⟨o, a, _, a', A', c, rfl⟩ := r
  obtain ⟨-, Y, y1, y2, y3⟩ := visitBoth_rawE H k h (fun l m => ⟨u, o, ⟨a, a'⟩, List.mem_singleton.1 m⟩) c
  have s : ∀ l, Y l → S.SeenBoth b D l := fun l y => ⟨fun j => Y j ∨ S.SeenBoth b D j, by
    rintro j (y | y)
    · obtain ⟨n, x, e, f⟩ := y2 j y
      refine ⟨⟨x, f⟩, (Classical.em (b.key j ∈ M)).elim (fun q => (d _ q).mono fun _ => .inr) fun q => (y3 _ ?_ n).mono fun _ => .inl⟩
      exact Finset.mem_sdiff.2 ⟨List.mem_toFinset.2 (List.mem_map.2 ⟨_, get_mem e, rfl⟩), q⟩
    · exact ⟨y.out.1, y.out.2.mono fun _ => .inr⟩, .inl y⟩
  exact ⟨⟨⟨o, a, a'⟩, _, shown_seenE H k h, o, ⟨a, a'⟩, s _ (y1 _ List.mem_cons_self)⟩, fun κ x =>
    (Finset.mem_union.1 x).elim (d κ) fun x => (y3 κ (Finset.mem_sdiff.1 x).1 (Finset.mem_sdiff.1 x).2).mono s⟩
theorem AccBoth.accCE (H : S.SoundBoth b) (k : S.Keys D) (h : Free S.Ev D) {u} (x : S.AccBoth b D u) : S.AccC b D u := by
  obtain ⟨M, Rs, M', m, r⟩ := x
  refine (TVBoth_soundE H k h ?_ r).1
  clear r
  induction m with
  | nil => simp
  | run _ r ih => exact (TVBoth_soundE H k h ih r).2
  | union _ _ a c => exact fun g x => (Finset.mem_union.1 x).elim (a g) (c g)
theorem AlwaysLast.of {acc : L T → Node T → Prop} (H : S.Base) (K : S.Keys D0) (h : Free S.EvLast E)
    (i : ∀ D u, S.Keys D → Free S.EvLast D → D0 <:+ D → acc D u → S.AccG D u) : S.AlwaysLast acc D0 E := fun D s1 s2 =>
  ⟨fun u x => (alwaysG H K h D s1 s2).1 u (i D u (K.mono (h.suffix s2) s1) (h.suffix s2) s1 x), (alwaysG H K h D s1 s2).2⟩
theorem AccBoth.accG (H : S.SoundBoth b) (k : S.Keys D) (h : Free S.Ev D) {u} (x : S.AccBoth b D u) : S.AccG D u :=
  (x.accCE H k h).accG H k h
/-- **Unfolding for objects that the twin verifier accepts, off the events** -/
theorem alwaysLast (H : S.SoundBoth b) (K : S.Keys D0) (h : Free S.EvLast E) : S.AlwaysLast (S.AccBoth b) D0 E :=
  .of H.toBase K h fun _ _ k f _ x => x.accG H k (freeLast f)
end LazyTwins.Sys
