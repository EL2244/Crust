import Twins.FourTwins
/-! Order of steps, candidates, the readout of records and the step of the unfolding theorem for both bindings. -/
open Classical
namespace LazyTwins.Sys
variable {T : Ty} {S : Sys T} {b : Com T} {D D' G E : L T} {B : T.C → Option T.V}
theorem freeBoth (h : Free (S.EvBoth b) D) : Free S.Ev D := h.mono fun _ _ _ => .inl
theorem Has.ask {ev} (h : Free ev D) {e v} (a : S.Has D e v) : run (get D) (S.ask (e.dom.bind S.ks) e) = some v :=
  let ⟨c, a, p⟩ := a; ask_iff.2 ⟨c, cell_parse p, h.get a⟩
section
variable {A : Type} {d : T.PD ⊕ T.FD} {side : ℕ → T.G → T.M → A} {t : Tr T A} {g : T.G}
theorem Ch.run {ev} (h : Free ev D) (c : S.Ch D d side t g) :
    run (get D) (S.chain (S.ks d) d (t.map (·.1))) = some (g, clear t) := by
  induction c with
  | nil => rfl
  | cons _ a ih =>
    simp only [List.map_cons, chain, run_bind_some, List.length_map]
    exact ⟨_, ih, _, a.ask h, rfl⟩
theorem Ch.at (c : S.Ch D d side t g) {j} (lt : j < t.length) : ∃ t' p m v, S.Ch D d side t' p ∧ t'.length = j ∧
    (m, side j p m, v) :: t' <:+ t ∧ LazyTwins.nth t j = some (m, side j p m, v) ∧ S.Has D (.step d j p m) v := by
  induction c with
  | nil => cases lt
  | @cons t p m v c a ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 lt with l | rfl
    · obtain ⟨t', p, m, v, x1, x2, x3, x4, x5⟩ := ih l
      exact ⟨t', p, m, v, x1, x2, x3.trans (List.suffix_cons _ _), by simp [LazyTwins.nth, l.ne', x4], x5⟩
    · exact ⟨t, p, m, v, c, rfl, List.suffix_rfl, by simp [LazyTwins.nth], a⟩
theorem Ch.older (h : Free S.Clash D) (c : S.Ch D d side t g) {z v m} (a : (z, v) ∈ D)
    (p : S.parse z = some (.step d t.length g m)) : S.Ch (older D z) d side t g := by
  have mono : ∀ {G G' : L T} {t g}, G ⊆ G' → S.Ch G d side t g → S.Ch G' d side t g := fun s c => by
    induction c with
    | nil => exact .nil
    | cons _ a ih => obtain ⟨y, a, p⟩ := a; exact .cons ih ⟨y, s a, p⟩
  induction c generalizing z v m with
  | nil => exact .nil
  | cons _ x ih =>
    obtain ⟨y, x, q⟩ := x
    have o := named_older h a p x q (.inl ⟨_, rfl, rfl⟩)
    refine .cons (mono ?_ (ih x q)) ⟨y, o, q⟩
    rw [h.older_eq (older_suffix D z) o]; exact (older_suffix _ _).subset
end
theorem At.of {ev} (h : Free ev D) {u : Node T} {A} {side : ℕ → T.G → T.M → A} {t p m v z}
    (c : S.Ch D (.inl (S.dom u.id u.rk)) side t p) (s : m :: t.map (·.1) <:+ u.ms) (a : (z, v) ∈ D)
    (e : S.parse z = some (.step (.inl (S.dom u.id u.rk)) t.length p m)) : S.At D u t.length z :=
  ⟨m, _, s, by simp, by simp [h.get a], _, c.run h, cell_parse e⟩
theorem At.mono (le : ∀ c v, get G c = some v → get D c = some v) {u j z} (a : S.At G u j z) : S.At D u j z :=
  let ⟨m, ms, a1, a2, a3, o, a4, a5⟩ := a
  ⟨m, ms, a1, a2, let ⟨v, e⟩ := Option.isSome_iff_exists.1 a3; by simp [le _ _ e], o, run_mono le a4, a5⟩
theorem At.uniq {u j z z'} (a : S.At D u j z) (a' : S.At D u j z') : z = z' := by
  obtain ⟨m, ms, a1, a2, -, o, a4, a5⟩ := a
  obtain ⟨m', ms', b1, b2, -, o', b4, b5⟩ := a'
  cases (List.suffix_of_suffix_length_le a1 b1 (by simp [a2, b2])).eq_of_length (by simp [a2, b2])
  cases a4.symm.trans b4
  exact Option.some.inj (a5.symm.trans b5)
theorem At.ch (k : S.Keys D') {u j z} (a : S.At D u j z) : ∃ t p m v, S.Ch D (.inl (S.dom u.id u.rk)) (fun _ _ _ => ()) t p ∧
    m :: t.map (·.1) <:+ u.ms ∧ t.length = j ∧ (z, v) ∈ D ∧ S.parse z = some (.step (.inl (S.dom u.id u.rk)) j p m) := by
  obtain ⟨m, ms, a1, a2, a3, o, a4, a5⟩ := a
  obtain ⟨t, c, -, rfl⟩ := chain_ch k (fun _ _ _ => ()) a4
  obtain ⟨v, e⟩ := Option.isSome_iff_exists.1 a3
  exact ⟨t, _, m, v, c, a1, by simpa using a2, get_mem e, parse_cell k a5⟩
theorem Ch.At {ev} (h : Free ev D) {u : Node T} {A} {side : ℕ → T.G → T.M → A} {t g j}
    (c : S.Ch D (.inl (S.dom u.id u.rk)) side t g) (s : t.map (·.1) <:+ u.ms) (lt : j < t.length) : ∃ z, S.At D u j z := by
  obtain ⟨t', p, m, v, x1, rfl, x3, -, z, x5, x6⟩ := c.at lt
  exact ⟨z, At.of h x1 ((x3.map _).trans s) x5 x6⟩
/-- steps of one proof are logged in order -/
theorem At.le (k : S.Keys D') (h : Free S.Clash D) {u j j' z z'} (a : S.At D u j z) (a' : S.At D u j' z') (le : j ≤ j') :
    older D z <:+ older D z' := by
  rcases le.eq_or_lt with rfl | lt
  · rw [a.uniq a']
  obtain ⟨t, p, m, v, c, s, rfl, x, y⟩ := a'.ch k
  have so := older_suffix D z'
  obtain ⟨w, e⟩ := (c.older h x y).At (h.suffix so) ((List.suffix_cons _ _).trans s) lt
  cases a.uniq (e.mono (h.get_mono so))
  obtain ⟨-, -, -, w, -, -, -, e, -⟩ := e.ch k
  rw [h.older_eq so e]; exact older_suffix _ _
theorem ver_at {ev} (k : S.Keys D) (h : Free ev D) (s : G <:+ D) {u o j} (a : run (get G) (S.ver S.reg u) = some o)
    (le : j ≤ S.len u.id) : ∃ z, S.At G u j z := by
  simp only [ver, run_bind_some, run_test] at a
  obtain ⟨κ, a0, x, -, _, ⟨a2, -⟩, _, a5, -⟩ := a
  cases (run_mono (h.get_mono s) a0).symm.trans (k.key _)
  obtain ⟨t, c, -, e⟩ := chain_ch k (fun _ _ _ => ()) a5
  exact c.At (h.suffix s) (e ▸ List.suffix_rfl) (by rw [← e] at a2; simp at a2; omega)

theorem read_tr (k : S.Keys D) (h : Free S.Ev D) {u o} (a : S.Semi D u o) : ∃ t x,
    S.Ch D (.inl (S.dom u.id u.rk)) (S.sideP (S.find D) (S.dom u.id u.rk)) t o.1 ∧ clear t = o.2 ∧ t.map (·.1) = u.ms ∧
    S.tab D u = some (S.Ext t) ∧ run (get D) (S.stm S.reg u.id u.rk u.root u.acc) = some x ∧
    S.Pass ⟨u.id, u.rk, x⟩ u.lam t u.v0 u.h := by
  have h1 := freeClash h
  obtain ⟨x, m, a1, a2, a3, a4, a5, a6, a7⟩ := ver_parts k a.1
  obtain ⟨t, c, e1, e2⟩ := chain_ch k (S.sideP (S.find D) (S.dom u.id u.rk)) a5
  have l : t.length = S.len u.id + 1 := by rw [← a2, ← e2, List.length_map]
  refine ⟨t, x, c, e1, e2, by simp [tab, a.1, ← l, c.chn h1], a1, l, ?_, ?_, e1 ▸ a.2.1, c.noP h⟩
  · rw [← e2, List.getLast?_map, Option.map_eq_some_iff] at a3
    obtain ⟨ρ, r1, rfl⟩ := a3
    simp [r1, a4]
  · rw [e1]
    convert a7 using 1
    refine List.map_congr_left fun q hq => ?_
    have := a6 q hq
    simp only [opn, run_bind_some, run_test] at this
    obtain ⟨ρ, b1, w, b2, b3, b4, b5⟩ := this
    rw [← e2, nth_map] at b3
    cases n : nth t q.1 with
    | none => simp [n] at b3
    | some y =>
      obtain ⟨p, hp⟩ := c.nth n
      have f := (ask_has k (e := .root _ _) b1).find h1
      simp only [Ent.cls] at f
      simp only [n, Option.map_some, Option.bind_some] at b3
      simp [hp, sideP, b5, b3, cap, f, b4, path_tree k h1 b2]

/-- (i, R) is a candidate of the anchor z: its first late pair is false, or shows an event when called -/
def Reg (S : Sys T) (b : Com T) (D : L T) (z : T.C) (i : T.Id) (R : T.Rec) : Prop :=
  ∀ q, ((S.pairs i R).find? fun q => get (older D z) q.1 = none) = some q →
    ∀ w, S.ok q.2 w → get D q.1 ≠ some w ∧ S.EvBoth b D q.1 w
theorem reg_rec (H : S.SoundBoth b) (h : Free (S.EvBoth b) D) {z v i R} (m : (z, v) ∈ D) (p : S.parse z = some (.rcd i R)) :
    S.Reg b D z i R := fun q l w o => by
  refine ⟨fun g => ?_, .inl (.inr (.inr (.inl ⟨_, m, q.2, by simp only [late, p, l], o⟩)))⟩
  rcases h.tri (get_mem g) m with e | e | e
  · exact H.norec i R q (List.mem_of_find?_eq_some l) ((cell_parse p).trans (by cases e; rfl))
  · exact get_none (by simpa using List.find?_some l) w e
  · refine h.at (get_mem g) (.inl (.inr (.inr (.inl ⟨_, e, q.2, ?_, o⟩))))
    simp only [late, p]
    rw [← h.older_eq (older_suffix D q.1) e]; exact l
theorem mem_regd {p q} (s : p :: G <:+ D) (m : q ∈ S.fresh b G p.1) : q ∈ S.regd b D := by
  obtain ⟨F, rfl⟩ := s
  induction F with
  | nil => exact List.mem_append_left _ m
  | cons _ _ ih => exact List.mem_append_right _ ih
theorem reg_step (h : Free (S.EvBoth b) D) {z v d n g m i R} (a : (z, v) ∈ D) (p : S.parse z = some (.step (.inl d) n g m))
    (c : (i, R) ∈ S.cands b (S.find D) (.step (.inl d) n g m)) : S.Reg b D z i R := fun q l w o => by
  have A := agree_at (freeClash (freeBoth h)) a p
  have f : q ∈ S.fresh b (older D z) z := by
    simp only [cands] at c
    rw [A.sideP _ _ _ _ fun _ => .inr, A.chn (s := fun _ _ _ => ()) (fun _ _ _ _ => rfl)
      fun j e => .inr (.inl ⟨j, e, rfl⟩)] at c
    exact List.mem_filterMap.2 ⟨(i, R), by simpa only [p, Option.map_some, Option.getD_some, cands] using c, l⟩
  refine ⟨fun g => ?_, .inr ⟨q, List.mem_append_right _ (mem_regd (older_cons (h.get a)) f), rfl, o⟩⟩
  rcases h.tri (get_mem g) a with e | e | e
  · cases e; exact h.at a (.inr ⟨q, List.mem_append_left _ f, rfl, o⟩)
  · exact get_none (by simpa using List.find?_some l) w e
  · refine h.at (get_mem g) (.inr ⟨q, List.mem_append_right _ (mem_regd (p := (z, v)) ?_ f), rfl, o⟩)
    rw [h.older_eq (older_suffix D q.1) e]
    exact older_cons ((h.suffix (older_suffix D q.1)).get e)
theorem Reg.older {ev} (h : Free ev D) {z i R} (r : S.Reg b D z i R) (t : S.Opened (get D) i R) :
    S.Opened (get (older D z)) i R := fun q m => by
  cases l : (S.pairs i R).find? fun q => get (LazyTwins.older D z) q.1 = none with
  | some y => obtain ⟨w, a, o⟩ := t y (List.mem_of_find?_eq_some l); exact absurd a (r y l w o).1
  | none =>
    obtain ⟨w, a, o⟩ := t q m
    obtain ⟨w', e⟩ := Option.ne_none_iff_exists'.1 (by simpa using List.find?_eq_none.1 l q m)
    cases (h.get_mono (older_suffix D z) _ _ e).symm.trans a
    exact ⟨_, e, o⟩

theorem last_suffix {γ} {a : γ} {l t} (s : a :: l <:+ t) : t.getLast? = (a :: l).getLast? := by
  obtain ⟨F, rfl⟩ := s; simp [List.getLast?_append, List.getLast?_cons]
/-- the gate words R are bound to the proof of u -/
def Tied (S : Sys T) (b : Com T) (D : L T) (u : Node T) (o : T.G × Ct T) (R : T.Rec) : Prop :=
  (¬ b.com u.id ∧ S.Hashed (get D) u.id R u.lam ∧ u.v0 = S.ev R (S.xi u.id o.2)) ∨
    b.com u.id ∧ ∃ W ∈ S.tab D u, S.Lam u.id W = R
theorem Tied.read (H : S.SoundBoth b) (k : S.Keys D) (h : Free (S.EvBoth b) D) {u o R} (a : S.Semi D u o) (r : S.Tied b D u o R) :
    ∃ W x z y, S.tab D u = some W ∧ run (get D) (S.stm S.reg u.id u.rk u.root u.acc) = some x ∧
      S.valid ⟨u.id, u.rk, x⟩ W ∧ S.Lam u.id W = R ∧ S.At D u (b.an u.id) z ∧ S.Reg b D y u.id R ∧
      older D y <:+ older D z := by
  have h1 := freeClash (freeBoth h)
  obtain ⟨t, x, c, e1, e2, tb, hx, P⟩ := read_tr k (freeBoth h) a
  obtain ⟨t', p, m, v, x1, x2, x3, x4, z, x5, x6⟩ := c.at (j := b.an u.id) (by have := P.1; have := (H.an u.id).1; simp only at *; omega)
  have az : S.At D u (b.an u.id) z := x2 ▸ At.of h x1 (e2 ▸ x3.map _) x5 (x2 ▸ x6)
  obtain ⟨ρ, r1, r2⟩ := Option.map_eq_some_iff.1 P.2.1
  have r3 := r1
  rw [last_suffix x3] at r3
  rcases r with ⟨n, ⟨w, r, g⟩, v0⟩ | ⟨n, W, r, rfl⟩
  · have r := ask_has k (e := .rcd ..) r
    have f := r.find h1
    simp only [Ent.cls, g] at f
    obtain ⟨va, e⟩ := H.HHashed ⟨u.id, u.rk, x⟩ u.lam R t _ _ n P (by simp [r1, (c.last r1).1, sideP, r2, f]) (e1 ▸ v0)
    obtain ⟨y, y1, y2⟩ := r
    rw [(H.an _).2 n] at x2 x6
    cases List.length_eq_zero_iff.1 x2
    cases r3
    have := named_older h1 x5 x6 y1 y2 (.inr (.inl ⟨rfl, .inl (by rw [show S.st m = _ from r2, g]; rfl)⟩))
    exact ⟨_, x, z, y, tb, hx, va, e, az, reg_rec H h y1 y2, by
      rw [h.older_eq (older_suffix D z) this]; exact older_suffix _ _⟩
  · cases tb.symm.trans r
    obtain ⟨va, ⟨W, w1, w2⟩, -⟩ := H.HCommitted ⟨u.id, u.rk, x⟩ u.lam t _ _ n P _ x4
    refine ⟨_, x, z, z, tb, hx, va, rfl, az, reg_step h x5 x6 ?_, List.suffix_rfl⟩
    obtain ⟨t1, c1, -, e⟩ := chain_ch k (fun _ _ _ => ()) (x1.run h)
    have l : t1.length = b.an u.id := by simpa [x2] using congrArg List.length e
    have i : (t'.map (·.1)).getLastD m = ρ.1 := by
      have := congrArg (Option.map (·.1)) r3
      rw [← List.getLast?_map, List.map_cons, List.getLast?_cons] at this
      simpa [List.getLastD_eq_getLast?] using this
    simp only [cands, l ▸ c1.chn h1, e, i, r2, n, true_and, ite_true]
    exact List.mem_map.2 ⟨W, w1, by rw [w2]⟩

theorem down_tree (k : S.Keys D') (h : Free S.Clash D) {d c bs ss g} (a : run (get D) (S.down d c bs ss g) = some ()) :
    S.tree (S.find D) d bs g = c := by
  induction bs generalizing ss g with
  | nil =>
    simp only [down, run_bind_some, run_test] at a
    obtain ⟨v, a, _, rfl, -⟩ := a
    have := (ask_has k (e := .leaf d c) a).find h; simp only [Ent.cls] at this; simp [tree, this]
  | cons x bs ih =>
    cases ss with
    | nil => cases a
    | cons s ss =>
      simp only [down, run_bind_some, run_test] at a
      obtain ⟨v, a, _, rfl, y⟩ := a
      have := (ask_has k (e := .node d _ _ _) a).find h
      simp only [Ent.cls] at this
      simp only [tree, this]
      exact ih y
theorem Semi.tag (H : S.SoundBoth b) (k : S.Keys D) (h : Free S.Ev D) {u o} (a : S.Semi D u o) :
    b.tag (S.xi u.id o.2) = (u.rk, o.1) := by
  obtain ⟨t, x, c, e1, -, -, -, P⟩ := read_tr k h a
  obtain ⟨ρ, r1, r2⟩ := Option.map_eq_some_iff.1 P.2.1
  rw [← e1]
  generalize o.1 = g at c
  cases c with
  | nil => cases r1
  | cons => rw [H.tag _ _ _ rfl (ρ.1, ρ.2.2) (by rw [clear, List.getLast?_map, r1]; rfl), r2]
/-- **Readout**, with Tied.read: a record that fits holds the gate words of the extracted table -/
theorem fit_tied (H : S.SoundBoth b) (k : S.Keys D) (h : Free S.Ev D) {u o y} (a : S.Semi D u o)
    (f : run (get D) (S.fit b (S.link u o.2) y) = some ()) : S.Tied b D u o (S.gw u.id y) := by
  have h1 := freeClash h
  cases y with
  | inl R =>
    simp only [fit, run_bind_some, run_test] at f
    obtain ⟨v, f1, _, ⟨f2, f3, f4⟩, -⟩ := f
    exact .inl ⟨f4, ⟨v, f1, f2⟩, f3⟩
  | inr y =>
    simp only [fit, link, run_bind_some, run_test, run_each, a.tag H k h] at f
    obtain ⟨_, ⟨n, f1, f2⟩, f3⟩ := f
    obtain ⟨t, x, c, e1, e2, tb, hx, P⟩ := read_tr k h a
    obtain ⟨t', p, m, v, -, -, -, x4, -⟩ := c.at (j := b.an u.id) (by have := P.1; have := (H.an u.id).1; simp only at *; omega)
    rw [H.am u.id o.2 n (m, v) (by rw [← e1, clear, nth_map, x4]; rfl)] at f1 f3
    refine .inr ⟨n, _, tb, ((H.HCommitted ⟨u.id, u.rk, x⟩ u.lam t _ _ n P _ x4).2.2 y.W (H.code _ _ _ _ _ f1 ?_) (e1 ▸ f2)).symm⟩
    intro q' m'
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 m'
    have := f3 q hq
    simp only [col, run_bind_some, run_test] at this
    obtain ⟨w, b1, _, ⟨b3, b5⟩, b2⟩ := this
    have f := (ask_has k (e := .root _ _) b1).find h1
    simp only [Ent.cls] at f
    split at b2
    · rename_i b4; simp [sideP, b5, b3, cap, f, b4, down_tree k h1 b2]
    · cases b2

theorem stepBoth (H : S.SoundBoth b) (k : S.Keys D) (h : Free (S.EvBoth b) D) {u o R} (a : S.Semi D u o) (r : S.Tied b D u o R)
    (t : S.Opened (get D) u.id R) : ∃ W z, S.FineBoth b D u W z ∧ S.Lam u.id W = R ∧ ∃ out : Node T → T.G × Ct T,
      S.links u.id R = (S.frame u.id W).kids.map (fun c => S.link c (out c).2) ∧
      ∀ c ∈ (S.frame u.id W).kids, S.Semi D c (out c) ∧ run (get (older D z)) (S.ver S.reg c) = some (out c) := by
  obtain ⟨W, x, z, y, tb, hx, va, rfl, az, rg, le⟩ := r.read H k h a
  obtain ⟨c1, c2, c3, out, c4, c5⟩ := core H.toBase k (freeBoth h) (older_suffix D z) a hx va fun q m =>
    let ⟨w, e, o⟩ := rg.older h t q m; ⟨w, (h.suffix (older_suffix D z)).get_mono le _ _ e, o⟩
  exact ⟨W, z, ⟨tb, az, ⟨o, a.1, a.2⟩, ⟨x, hx, va, out, c4⟩, c1, c2, c3⟩, rfl, out, c4.links, c5⟩
end LazyTwins.Sys
