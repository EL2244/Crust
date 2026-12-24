import Twins.NameOrder
/-! Read-out of one proof and of one fold. -/
open Classical
namespace LazyTwins.Sys
variable {T : Ty} {S : Sys T} {D D' : L T}
/-- the entry e is logged with value v -/
def Has (S : Sys T) (D : L T) (e : Ent T) (v : T.V) : Prop := ∃ c, (c, v) ∈ D ∧ S.parse c = some e
theorem ask_has (k : S.Keys D') {e v} (h : run (get D) (S.ask (e.dom.bind S.ks) e) = some v) : S.Has D e v := by
  unfold ask at h; split at h
  · rename_i c x
    exact ⟨c, get_mem (by simpa using h), parse_cell k x⟩
  · cases h
theorem Has.find (h : Free S.Clash D) {e v} (a : S.Has D e v) : S.find D (e.cls, S.dg v) = some (e, v) :=
  let ⟨_, a, b⟩ := a; find_mem h a b
theorem Has.uniq (h : Free S.Clash D) {e v e' v'} (a : S.Has D e v) (b : S.Has D e' v') (c : e.cls = e'.cls)
    (g : S.dg v = S.dg v') : e = e' := by
  have := a.find h; rw [c, g, b.find h] at this; cases this; rfl

/-- a logged chain with its side readings -/
inductive Ch (S : Sys T) (D : L T) {A} (d) (side : ℕ → T.G → T.M → A) : Tr T A → T.G → Prop
  | nil : Ch S D d side [] S.zero
  | cons {t p m v} : Ch S D d side t p → S.Has D (.step d t.length p m) v →
      Ch S D d side ((m, side t.length p m, v) :: t) (S.dg v)
section
variable {A : Type} {d : T.PD ⊕ T.FD} {side : ℕ → T.G → T.M → A} {t : Tr T A} {g : T.G}
theorem chain_ch (k : S.Keys D') (side : ℕ → T.G → T.M → A) {ms o} (h : run (get D) (S.chain (S.ks d) d ms) = some o) :
    ∃ t, S.Ch D d side t o.1 ∧ clear t = o.2 ∧ t.map (·.1) = ms := by
  induction ms generalizing o with
  | nil => cases h; exact ⟨[], .nil, rfl, rfl⟩
  | cons m ms ih =>
    simp only [chain, run_bind_some, run_ret, Option.some.injEq] at h
    obtain ⟨o', a, v, b, rfl⟩ := h
    obtain ⟨t, c, e, rfl⟩ := ih a
    rw [List.length_map] at b
    exact ⟨_, .cons c (ask_has k b), by rw [← e]; rfl, rfl⟩
theorem Ch.chn (h : Free S.Clash D) (c : S.Ch D d side t g) : chn (S.find D) d side t.length g = some t := by
  induction c with
  | nil => rfl
  | cons _ a ih => have := a.find h; simp only [Ent.cls] at this; simp [Sys.chn, this, ih]
theorem Ch.last (c : S.Ch D d side t g) {r} (e : t.getLast? = some r) :
    r.2.1 = side 0 S.zero r.1 ∧ S.Has D (.step d 0 S.zero r.1) r.2.2 := by
  induction c with
  | nil => cases e
  | cons c a ih =>
    cases c with
    | nil => cases e; exact ⟨rfl, a⟩
    | cons => exact ih (by simpa using e)
theorem Ch.nth (c : S.Ch D d side t g) {n r} (e : nth t n = some r) : ∃ p, r.2.1 = side n p r.1 := by
  induction c with
  | nil => cases e
  | cons c a ih =>
    unfold LazyTwins.nth at e; split_ifs at e with i
    · cases e; exact ⟨_, by rw [← i]⟩
    · exact ih e
theorem Ch.pm (h : Free S.Clash D) (c : S.Ch D d side t g) : pm (S.find D) d t.length g = t.head?.map (·.1) := by
  cases c with
  | nil => rfl
  | cons _ a => have := a.find h; simp only [Ent.cls] at this; simp [Sys.pm, this]
end
theorem nth_map {α β} (f : α → β) (l : List α) (n) : nth (l.map f) n = (nth l n).map f := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, nth, List.length_map]; split_ifs <;> simp [ih]
theorem Ch.noP (h : Free S.Ev D) {d t g} (c : S.Ch D (.inl d) (S.sideP (S.find D) d) t g) : NoBad (S.bad d) t := by
  induction c with
  | nil => trivial
  | cons c a ih => obtain ⟨_, a, b⟩ := a; exact ⟨fun x => not_bad h a b ⟨_, c.chn (freeClash h), x⟩, ih⟩
theorem Ch.noF (h : Free S.Ev D) {d t g} (c : S.Ch D (.inr d) (S.sideF (S.find D) d) t g) : NoBad (S.fbad d) t := by
  induction c with
  | nil => trivial
  | cons c a ih => obtain ⟨_, a, b⟩ := a; exact ⟨fun x => not_bad h a b ⟨_, c.chn (freeClash h), x⟩, ih⟩
theorem path_tree (k : S.Keys D') (h : Free S.Clash D) {d c bs ss v}
    (a : run (get D) (S.path (S.ks (.inl d)) d c bs ss) = some v) : S.tree (S.find D) d bs (S.dg v) = c := by
  induction bs generalizing ss v with
  | nil => have := (ask_has k (e := .leaf d c) a).find h; simp only [Ent.cls] at this; simp [tree, this]
  | cons b bs ih =>
    cases ss with
    | nil => cases a
    | cons s ss =>
      simp only [path, run_bind_some] at a
      obtain ⟨w, a, x⟩ := a
      have := (ask_has k (e := .node d _ _ _) x).find h
      simp only [Ent.cls] at this
      simp only [tree, this]
      cases b <;> exact ih a

/-- the parts of an accepting run of the verifier -/
theorem ver_parts (k : S.Keys D) {u o} (a : run (get D) (S.ver S.reg u) = some o) :
    ∃ x m, run (get D) (S.stm S.reg u.id u.rk u.root u.acc) = some x ∧ u.ms.length = S.len u.id + 1 ∧
      u.ms.getLast? = some m ∧ S.st m = (⟨u.id, u.rk, x⟩, u.lam) ∧
      run (get D) (S.chain (S.ks (.inl (S.dom u.id u.rk))) (.inl (S.dom u.id u.rk)) u.ms) = some o ∧
      (∀ q ∈ S.qs u.id o.2, run (get D) (S.opn (S.ks (.inl (S.dom u.id u.rk))) (S.dom u.id u.rk) u q) = some ()) ∧
      S.dec u.id o.2 ((S.qs u.id o.2).map fun q => (u.ops q).1) u.v0 u.h := by
  simp only [ver, run_bind_some, run_test, run_each, run_ret, k.key, Option.some.injEq, Option.map_eq_some_iff] at a
  obtain ⟨_, rfl, x, a1, _, ⟨a2, m, a3, a4⟩, _, a5, _, a6, _, a7, rfl⟩ := a
  exact ⟨x, m, a1, a2, a3, a4, a5, a6, a7⟩
theorem ver_chn (k : S.Keys D) (h : Free S.Clash D) {u o} (a : run (get D) (S.ver S.reg u) = some o) {A}
    (side : ℕ → T.G → T.M → A) : ∃ t ∈ chn (S.find D) (.inl (S.dom u.id u.rk)) side (S.len u.id + 1) o.1,
      clear t = o.2 ∧ t.map (·.1) = u.ms := by
  obtain ⟨x, m, -, a2, -, -, a5, -⟩ := ver_parts k a
  obtain ⟨t, c, e1, e2⟩ := chain_ch k side a5
  exact ⟨t, by rw [← a2, ← e2, List.length_map]; exact c.chn h, e1, e2⟩
/-- the step-1 entry of an accepted proof -/
theorem ver_one (k : S.Keys D') {u : Node T} (hk : run (get D) (S.key S.reg (.inl (S.dom u.id u.rk))) = some (S.ks (.inl (S.dom u.id u.rk))))
    {o} (a : run (get D) (S.ver S.reg u) = some o) : ∃ z v m x, S.one u = some z ∧ (z, v) ∈ D ∧
      S.parse z = some (.step (.inl (S.dom u.id u.rk)) 0 S.zero m) ∧ S.st m = (⟨u.id, u.rk, x⟩, u.lam) := by
  simp only [ver, run_bind_some, run_test, hk, Option.some.injEq, Option.map_eq_some_iff] at a
  obtain ⟨_, rfl, x, -, _, ⟨-, m, a3, a4⟩, _, a5, -⟩ := a
  obtain ⟨t, c, -, e⟩ := chain_ch k (fun _ _ _ => ()) a5
  have a3' := a3
  rw [← e, List.getLast?_map, Option.map_eq_some_iff] at a3'
  obtain ⟨r, r1, rfl⟩ := a3'
  obtain ⟨z, z1, z2⟩ := (c.last r1).2
  exact ⟨z, _, _, x, by simp [one, a3, cell_parse z2], z1, z2, a4⟩

/-- **Read-out of one proof.** -/
theorem readout (H : S.Sound) (k : S.Keys D) (h : Free S.Ev D) {u o R v}
    (a : run (get D) (S.ver S.reg u) = some o) (cl : ∀ c ∈ S.claims u.id o.2 u.h, S.tru c)
    (r : S.Has D (.rcd u.id R) v) (g : S.dg v = u.lam) (v0 : u.v0 = S.ev R (S.xi u.id o.2)) :
    ∃ W ∈ S.tab D u, ∃ x ∈ run (get D) (S.stm S.reg u.id u.rk u.root u.acc),
      S.valid ⟨u.id, u.rk, x⟩ W ∧ S.Lam u.id W = R := by
  have h1 := freeClash h
  obtain ⟨x, m, a1, a2, a3, a4, a5, a6, a7⟩ := ver_parts k a
  obtain ⟨t, c, e1, e2⟩ := chain_ch k (S.sideP (S.find D) (S.dom u.id u.rk)) a5
  have l : t.length = S.len u.id + 1 := by rw [← a2, ← e2, List.length_map]
  refine ⟨S.Ext t, by simp [tab, a, ← l, c.chn h1], x, a1,
    H.HProof ⟨u.id, u.rk, x⟩ u.lam R t u.v0 u.h l ?_ ?_ (e1 ▸ v0) (e1 ▸ cl) (c.noP h)⟩
  · rw [← e2, List.getLast?_map, Option.map_eq_some_iff] at a3
    obtain ⟨ρ, r1, rfl⟩ := a3
    have f := r.find h1
    simp only [Ent.cls, g] at f
    simp [r1, (c.last r1).1, sideP, a4, f]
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

theorem kid_rd (k : S.Keys D) (h : Free S.Clash D) {u o} (a : run (get D) (S.ver S.reg u) = some o)
    (l : S.leaf u.id = false) : S.kidRd (S.find D) (u.id, u.rk, o.1) = some (u.id, u.acc, o.2) := by
  obtain ⟨x, m, a1, a2, a3, a4, a5, -⟩ := ver_parts k a
  obtain ⟨t, c, e1, e2⟩ := chain_ch k (S.sideH (S.find D)) a5
  have n : t.length = S.len u.id + 1 := by rw [← a2, ← e2, List.length_map]
  rw [← e2, List.getLast?_map, Option.map_eq_some_iff] at a3
  obtain ⟨ρ, r1, rfl⟩ := a3
  simp only [stm, l, Bool.false_eq_true, ite_false, run_bind_some, run_ret, Option.some.injEq] at a1
  obtain ⟨w, a1, rfl⟩ := a1
  have f := (ask_has k (e := .hdr ..) a1).find h
  simp only [Ent.cls] at f
  simp [kidRd, ← n, c.chn h, r1, (c.last r1).1, sideH, a4, f, e1]
theorem Ch.kids (h : Free S.Clash D) {d t g} (c : S.Ch D (.inr d) (S.sideF (S.find D) d) t g) :
    kidsOf t = (S.named d (t.map (·.1))).map (S.kidRd (S.find D)) ∧ S.Fits d t := by
  induction c with
  | nil => exact ⟨rfl, trivial⟩
  | cons c a ih =>
    refine ⟨by simp [kidsOf, named, ih.1, sideF, c.pm h], by simp [sideF, c.pm h], fun e => ?_, ih.2⟩
    simp only at e; simp [sideF, e]
theorem Ch.pads (k : S.Keys D') (h : Free S.Clash D) {d t g y π r} (c : S.Ch D (.inr d) (S.sideF (S.find D) d) t g)
    (a : run (get D) (S.pads d y π (t.map (·.1))) = some r) : t.findSome? (·.2.1.2) = r := by
  induction c with
  | nil => cases a; rfl
  | @cons t p m v c _ ih =>
    simp only [List.map_cons, Sys.pads, List.length_map] at a
    cases e : S.pd d t.length m with
    | none => simp only [e] at a; simp [List.findSome?_cons, sideF, e, ih a]
    | some g =>
      simp only [e, run_bind_some, run_test, run_ret, Option.some.injEq] at a
      obtain ⟨v, a1, w, a2, _, ⟨rfl, a4⟩, rfl⟩ := a
      have f1 := (ask_has k (e := .fc y) a1).find h
      have f2 := (ask_has k (e := .fp π) a2).find h
      simp only [Ent.cls, a4] at f1 f2
      simp [List.findSome?_cons, sideF, e, padName, f1, f2]
/-- **Read-out of one fold.** -/
theorem foldout (H : S.Base) (k : S.Keys D) (h : Free S.Ev D) {i rk w ks out} (kw : w.key = S.reg)
    (v : ∀ c ∈ ks, S.leaf c.id = false ∧ run (get D) (S.ver S.reg c) = some (out c))
    (a : run (get D) (S.fold i rk w ks out) = some ()) (ac : S.tru (S.accCl i w.acc)) :
    ∀ c ∈ ks, S.True' c (out c).2 := by
  have h1 := freeClash h
  simp only [fold, kw, run_bind_some, run_test, k.key, Option.some.injEq] at a
  obtain ⟨_, rfl, o, a1, π, a2, a3, a4, a5⟩ := a
  obtain ⟨t, c, e1, e2⟩ := chain_ch k (S.sideF (S.find D) (S.fdom i rk)) a1
  have := H.HFold i rk t (ks.map fun c => (c.id, c.acc, (out c).2)) w.acc (c.kids h1).2 (by
    rw [(c.kids h1).1, e2, a3, List.map_map, List.map_map]
    exact List.map_congr_left fun u hu => kid_rd k h1 (v u hu).2 (v u hu).1)
    (by rw [e2, a4, e1, c.pads k h1 (e2 ▸ a2)]; exact a5) ac (c.noF h)
  rw [e2, a4] at this
  simp only [fcl, List.zip_map', List.flatMap_map, List.mem_flatMap, List.mem_cons] at this
  exact fun u hu => ⟨fun x hx => this x ⟨u, hu, .inr hx⟩, fun _ => this _ ⟨u, hu, .inl rfl⟩⟩
end LazyTwins.Sys
