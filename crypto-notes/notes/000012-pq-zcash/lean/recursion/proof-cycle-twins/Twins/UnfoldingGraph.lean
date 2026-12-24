import Twins.ViewDerivations
import Twins.BothBindingsUnfolding
/-! The unfolding as a list of distinct nodes. -/
open Classical
namespace LazyTwins.Sys
variable {T : Ty} {S : Sys T} {D V : L T} {b : Com T}
theorem View.gr (w : S.View V D) (h : Free S.Clash D) (n) : S.gr V n = S.gr D n := by
  have : S.grow V n = S.grow D n := by
    induction n with
    | zero => rfl
    | succ n ih => funext l u; simp only [grow, tab, w.ver h, w.find h, ih]
  funext us; simp only [Sys.gr, this]
abbrev nm (S : Sys T) (u : Node T) (o : T.G × Ct T) : Name T := (.step (.inl (S.dom u.id u.rk)) (S.len u.id), o.1)
/-- the last step fixes id, rank and root -/
theorem same (k : S.Keys D) (h : Free S.Clash D) {u u' o o'} (a : run (get D) (S.ver S.reg u) = some o)
    (a' : run (get D) (S.ver S.reg u') = some o') (e : S.nm u o = S.nm u' o') :
    u.id = u'.id ∧ u.rk = u'.rk ∧ u.root = u'.root := by
  simp only [Prod.mk.injEq, Cls.step.injEq, Sum.inl.injEq] at e
  obtain ⟨t, c, -, m⟩ := ver_chn k h a fun _ _ _ => ()
  obtain ⟨t', c', -, m'⟩ := ver_chn k h a' fun _ _ _ => ()
  rw [e.1.1, e.1.2, e.2] at c
  cases c.symm.trans c'
  obtain ⟨x, y, x1, -, y1, y2, -⟩ := ver_parts k a
  obtain ⟨x', y', x1', -, y1', y2', -⟩ := ver_parts k a'
  rw [← m, m'] at y1
  cases y1.symm.trans y1'
  obtain ⟨i, r, rfl⟩ := Stm.mk.inj (Prod.mk.inj (y2.symm.trans y2')).1
  rw [i, r] at x1
  exact ⟨i, r, (stm_inj k h x1 x1').1⟩
/-- the entry with the name x has j older entries in classes -/
def Tm (S : Sys T) (D : L T) (x : Name T) (j : ℕ) : Prop :=
  ∃ p ∈ D, S.cls p.1 ≠ .free ∧ x = (S.cls p.1, S.dg p.2) ∧ S.size (older D p.1) = j
theorem Tm.uniq (h : Free S.Clash D) {x i j} (a : S.Tm D x i) (c : S.Tm D x j) : i = j := by
  obtain ⟨p, a1, a2, rfl, rfl⟩ := a
  obtain ⟨q, c1, -, e, rfl⟩ := c
  rw [Sys.uniq h a1 c1 a2 (Prod.mk.inj e).1 (Prod.mk.inj e).2]
theorem At.tm (k : S.Keys D) {u o z} (a : run (get D) (S.ver S.reg u) = some o) (x : S.At D u (S.len u.id) z) :
    S.Tm D (S.nm u o) (S.size (older D z)) := by
  obtain ⟨c, g⟩ := x.last k a
  obtain ⟨v, g, e⟩ := Option.map_eq_some_iff.1 g
  exact ⟨_, get_mem g, by simp [c], by simp [nm, c, e], rfl⟩
/-- what the walk needs of a family of good objects -/
def Desc (S : Sys T) (D : L T) (ok : Node T → Prop) : Prop := ∀ u, ok u → ∃ o W,
  run (get D) (S.ver S.reg u) = some o ∧ S.tab D u = some W ∧
  (∀ l, (∀ c ∈ (S.frame u.id W).kids, ∃ r ∈ l, r.Is c) → S.Lk (get D) l → S.Lk (get D) (⟨S.nm u o, u.id, u.rk, u.root, W⟩ :: l)) ∧
  ∀ c ∈ (S.frame u.id W).kids, ok c ∧
    ∀ y z, S.At D c (S.len c.id) y → S.At D u (S.len u.id) z → S.size (older D y) < S.size (older D z)
theorem size_older (h : Free S.Clash D) {y v e z} (m : (y, v) ∈ older D z) (p : S.parse y = some e) :
    S.size (older D y) < S.size (older D z) := by
  rw [h.older_eq (older_suffix D z) m]
  exact size_lt (older_cons ((h.suffix (older_suffix D z)).get m)) p
theorem At.falls (k : S.Keys D) (h : Free S.Clash D) {u c j x} (le : j ≤ S.len u.id) (ax : S.At D u j x)
    (r : (run (get (older D x)) (S.ver S.reg c)).isSome) (y z) (ay : S.At D c (S.len c.id) y) (az : S.At D u (S.len u.id) z) :
    S.size (older D y) < S.size (older D z) := by
  obtain ⟨o', v'⟩ := Option.isSome_iff_exists.1 r
  obtain ⟨w', aw'⟩ := ver_at k h (older_suffix D x) v' le_rfl
  cases ay.uniq (aw'.mono (h.get_mono (older_suffix D x)))
  obtain ⟨_, _, _, _, -, -, -, q1, q2⟩ := aw'.ch k
  exact (size_older h q1 q2).trans_le (size_suf (ax.le k h az le))
def GInv (S : Sys T) (D : L T) (l : List (Row T)) : Prop := S.Lk (get D) l ∧ (l.map (·.nm)).Nodup ∧
  ∀ r ∈ l, ∃ a o j, run (get D) (S.ver S.reg a) = some o ∧ r.nm = S.nm a o ∧ r.Is a ∧ S.Tm D r.nm j
/-- us: objects whose last steps have fewer than m older entries, m ≤ n -/
theorem grow_spec (k : S.Keys D) (h : Free S.Clash D) {ok} (d : S.Desc D ok) (n : ℕ) : ∀ (us : List (Node T)) l m, m ≤ n →
    (∀ u ∈ us, ok u ∧ ∀ z, S.At D u (S.len u.id) z → S.size (older D z) < m) → S.GInv D l →
    let l' := us.foldl (S.grow D n) l
    S.GInv D l' ∧ l ⊆ l' ∧ (∀ u ∈ us, ∃ r ∈ l', r.Is u) ∧ ∀ r ∈ l', r ∈ l ∨ ∃ j < m, S.Tm D r.nm j := by
  induction n with
  | zero =>
    rintro (_ | ⟨u, us⟩) l m le a i
    · exact ⟨i, List.Subset.refl _, by simp, fun _ => .inl⟩
    · obtain ⟨o, _, v, -⟩ := d u (a u List.mem_cons_self).1
      obtain ⟨z, x⟩ := ver_at k h List.suffix_rfl v le_rfl
      have := (a u List.mem_cons_self).2 z x; omega
  | succ n ih =>
    intro us
    induction us with
    | nil => exact fun l m _ _ i => ⟨i, List.Subset.refl _, by simp, fun _ => .inl⟩
    | cons u us jh =>
      intro l m le a i
      obtain ⟨⟨a1, a2⟩, a3⟩ := List.forall_mem_cons.1 a
      suffices s : S.GInv D (S.grow D (n + 1) l u) ∧ l ⊆ S.grow D (n + 1) l u ∧ (∃ r ∈ S.grow D (n + 1) l u, r.Is u) ∧
          ∀ r ∈ S.grow D (n + 1) l u, r ∈ l ∨ ∃ j < m, S.Tm D r.nm j by
        obtain ⟨s1, s2, ⟨r, s3, s4⟩, s5⟩ := s
        obtain ⟨t1, t2, t3, t4⟩ := jh _ m le a3 s1
        exact ⟨t1, fun _ x => t2 (s2 x), List.forall_mem_cons.2 ⟨⟨r, t2 s3, s4⟩, t3⟩, fun r x => (t4 r x).elim (s5 r) .inr⟩
      obtain ⟨o, W, v, tb, lk, ks⟩ := d u a1
      obtain ⟨z, az⟩ := ver_at k h List.suffix_rfl v le_rfl
      have tz := az.tm k v
      simp only [grow, v, tb]
      split_ifs with e
      · obtain ⟨r, m, e⟩ := List.mem_map.1 e
        obtain ⟨c, o', _, c1, c2, c3, -⟩ := i.2.2 r m
        obtain ⟨e1, e2, e3⟩ := same k h c1 v (c2 ▸ e)
        exact ⟨i, List.Subset.refl _, ⟨r, m, c3.1.trans e1, c3.2.1.trans e2, c3.2.2.trans e3⟩, fun _ => .inl⟩
      obtain ⟨t1, t2, t3, t4⟩ := ih (S.frame u.id W).kids l (S.size (older D z)) (by have := a2 z az; omega)
        (fun c m => ⟨(ks c m).1, fun w aw => (ks c m).2 w z aw az⟩) i
      refine ⟨⟨lk _ t3 t1.1, List.nodup_cons.2 ⟨fun x => ?_, t1.2.1⟩,
        List.forall_mem_cons.2 ⟨⟨u, o, _, v, rfl, ⟨rfl, rfl, rfl⟩, tz⟩, t1.2.2⟩⟩, fun _ x => List.mem_cons_of_mem _ (t2 x),
        ⟨_, List.mem_cons_self, rfl, rfl, rfl⟩, List.forall_mem_cons.2 ⟨.inr ⟨_, a2 z az, tz⟩, fun r x =>
          (t4 r x).imp_right fun ⟨j, p, q⟩ => ⟨j, p.trans (a2 z az), q⟩⟩⟩
      obtain ⟨r, x, p⟩ := List.mem_map.1 x
      rcases t4 r x with q | ⟨j, q, s⟩
      · exact e (List.mem_map.2 ⟨r, q, p⟩)
      · exact q.ne (Tm.uniq h s ((show r.nm = S.nm u o from p) ▸ tz))
theorem Desc.graph (k : S.Keys D) (h : Free S.Clash D) {ok} (d : S.Desc D ok) {us n} (a : ∀ u ∈ us, ok u) (le : S.size D ≤ n) :
    S.Graph (get D) us (S.gr D n us) ∧ (S.gr D n us).length ≤ S.size D := by
  obtain ⟨i, -, t, -⟩ := grow_spec k h d n us [] (S.size D) le (fun u m => ⟨a u m, fun z x => by
    obtain ⟨_, _, _, _, -, -, -, q1, q2⟩ := x.ch k
    exact size_lt (older_cons (h.get q1)) q2⟩) ⟨trivial, List.nodup_nil, by simp⟩
  refine ⟨⟨i.1, t⟩, ?_⟩
  have := (List.subperm_of_subset i.2.1 (l₂ := (D.filter fun p => S.cls p.1 ≠ .free).map fun p => (S.cls p.1, S.dg p.2))
    fun x m => ?_).length_le
  · rwa [List.length_map, List.length_map, ← List.countP_eq_length_filter] at this
  obtain ⟨r, m', rfl⟩ := List.mem_map.1 m
  obtain ⟨_, _, _, -, -, -, p, p1, p2, p3, -⟩ := i.2.2 r m'
  exact List.mem_map.2 ⟨p, List.mem_filter.2 ⟨p1, by simpa using p2⟩, p3.symm⟩
theorem kid_key {B s R w out c} (ho : S.Holds B s R w out) (m : c ∈ w.kids) (e : S.leaf s.id = false → w.key = S.reg) :
    (run B (S.ver S.reg c)).isSome := by
  cases l : S.leaf s.id with
  | true => rw [ho.leaf l] at m; cases m
  | false => rw [← e l, (ho.kid c m).2]; rfl
theorem descS (H : S.Sound) (k : S.Keys D) (h : Free S.Ev D) : S.Desc D (S.Settled D) := fun u a => by
  obtain ⟨W, z, f, c⟩ := a.step H k h
  obtain ⟨o, v, -⟩ := f.acc
  obtain ⟨x, -, va, out, ho⟩ := f.valid
  have up := h.get_mono (older_suffix D z)
  obtain ⟨m, m1, m2⟩ := Option.bind_eq_some_iff.1 f.one.1
  exact ⟨o, W, v, f.tab,
    fun l p q => ⟨⟨⟨x, va⟩, fun q m => let ⟨v, a, b, _⟩ := f.gates q m; ⟨v, up _ _ a, b⟩,
    ho.allow, fun c m => (ho.kid c m).1, run_mono up f.app⟩, p, q⟩,
    fun y n => ⟨(c y n).1, At.falls k (freeClash h) (Nat.zero_le _)
      ⟨m, [], List.singleton_suffix_iff_getLast?_eq_some.2 m1, rfl, f.one.2, _, rfl, m2⟩ (kid_key ho n fun l => (f.words.2 l).1)⟩⟩
end LazyTwins.Sys
