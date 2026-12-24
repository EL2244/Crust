import Twins.UnfoldingFromBudget
/-! Read-out and the step of extraction, with bad coins of proof steps as a separate premise. -/
open Classical
namespace LazyTwins.Sys
variable {T : Ty} {S : Sys T} {D D' : L T}
def IsFold (S : Sys T) (c : T.C) : Prop := ∃ d n, S.cls c = .step (.inr d) n
/-- all events but bad coins of proof steps -/
def EvApart (S : Sys T) (D : L T) (c : T.C) (v : T.V) : Prop :=
  S.Clash D c v ∨ (S.IsFold c ∧ S.BadCoin D c v) ∨ S.LatePair D c v ∨ S.trap c v
/-- no coin on the chain of u is bad for its reading -/
def Calm (S : Sys T) (D : L T) (u : Node T) (o : T.G × Ct T) : Prop :=
  ∀ t, S.Ch D (.inl (S.dom u.id u.rk)) (S.sideP (S.find D) (S.dom u.id u.rk)) t o.1 → t.map (·.1) = u.ms →
    NoBad (S.bad (S.dom u.id u.rk)) t
theorem apartClash (h : Free S.EvApart D) : Free S.Clash D := h.mono fun _ _ _ e => .inl e
theorem apartLate (h : Free S.EvApart D) : Free S.LatePair D := h.mono fun _ _ _ e => .inr (.inr (.inl e))
theorem Ch.noFApart (h : Free S.EvApart D) {d t g} (c : S.Ch D (.inr d) (S.sideF (S.find D) d) t g) : NoBad (S.fbad d) t := by
  induction c with
  | nil => trivial
  | cons c a ih =>
    obtain ⟨_, a, b⟩ := a
    refine ⟨fun x => h.at a (.inr (.inl ⟨⟨_, _, cls_parse b⟩, _, b, ?_⟩)), ih⟩
    rw [← (agree_at (apartClash h) a b).bad fun _ => .inr]
    exact ⟨_, c.chn (apartClash h), x⟩
theorem readoutApart (H : S.Sound) (k : S.Keys D) (h1 : Free S.Clash D) {u o R v}
    (a : run (get D) (S.ver S.reg u) = some o) (cl : ∀ c ∈ S.claims u.id o.2 u.h, S.tru c)
    (r : S.Has D (.rcd u.id R) v) (g : S.dg v = u.lam) (v0 : u.v0 = S.ev R (S.xi u.id o.2)) (nb : S.Calm D u o) :
    ∃ W ∈ S.tab D u, ∃ x ∈ run (get D) (S.stm S.reg u.id u.rk u.root u.acc),
      S.valid ⟨u.id, u.rk, x⟩ W ∧ S.Lam u.id W = R := by
  obtain ⟨x, m, a1, a2, a3, a4, a5, a6, a7⟩ := ver_parts k a
  obtain ⟨t, c, e1, e2⟩ := chain_ch k (S.sideP (S.find D) (S.dom u.id u.rk)) a5
  have l : t.length = S.len u.id + 1 := by rw [← a2, ← e2, List.length_map]
  refine ⟨S.Ext t, by simp [tab, a, ← l, c.chn h1], x, a1,
    H.HProof ⟨u.id, u.rk, x⟩ u.lam R t u.v0 u.h l ?_ ?_ (e1 ▸ v0) (e1 ▸ cl) (nb t c e2)⟩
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

theorem foldoutApart (H : S.Base) (k : S.Keys D) (h : Free S.EvApart D) {i rk w ks out} (kw : w.key = S.reg)
    (v : ∀ c ∈ ks, S.leaf c.id = false ∧ run (get D) (S.ver S.reg c) = some (out c))
    (a : run (get D) (S.fold i rk w ks out) = some ()) (ac : S.tru (S.accCl i w.acc)) :
    ∀ c ∈ ks, S.True' c (out c).2 := by
  have h1 := apartClash h
  simp only [fold, kw, run_bind_some, run_test, k.key, Option.some.injEq] at a
  obtain ⟨_, rfl, o, a1, π, a2, a3, a4, a5⟩ := a
  obtain ⟨t, c, e1, e2⟩ := chain_ch k (S.sideF (S.find D) (S.fdom i rk)) a1
  have := H.HFold i rk t (ks.map fun c => (c.id, c.acc, (out c).2)) w.acc (c.kids h1).2 (by
    rw [(c.kids h1).1, e2, a3, List.map_map, List.map_map]
    exact List.map_congr_left fun u hu => kid_rd k h1 (v u hu).2 (v u hu).1)
    (by rw [e2, a4, e1, c.pads k h1 (e2 ▸ a2)]; exact a5) ac (c.noFApart h)
  rw [e2, a4] at this
  simp only [fcl, List.zip_map', List.flatMap_map, List.mem_flatMap, List.mem_cons] at this
  exact fun u hu => ⟨fun x hx => this x ⟨u, hu, .inr hx⟩, fun _ => this _ ⟨u, hu, .inl rfl⟩⟩
theorem coreApart (H : S.Base) (k : S.Keys D) (h : Free S.EvApart D) (s : D' <:+ D) {u o x W} (a : S.Semi D u o)
    (hx : run (get D) (S.stm S.reg u.id u.rk u.root u.acc) = some x) (va : S.valid ⟨u.id, u.rk, x⟩ W)
    (t : ∀ q ∈ S.pairs u.id (S.Lam u.id W), ∃ w ∈ get D' q.1, S.ok q.2 w) :
    (∀ q ∈ S.pairs u.id (S.Lam u.id W), ∃ v ∈ get D' q.1, S.ok q.2 v ∧ ¬ S.trap q.1 v) ∧
    ((S.frame u.id W).root = u.root ∧
      (S.leaf u.id = false → (S.frame u.id W).key = S.reg ∧ (S.frame u.id W).acc = u.acc)) ∧
    run (get D') (S.app u.id W ((S.frame u.id W).kids.map (·.root))) = some u.root ∧
    ∃ out, S.Holds (get D') ⟨u.id, u.rk, x⟩ (S.Lam u.id W) (S.frame u.id W) out ∧
      ∀ c ∈ (S.frame u.id W).kids, S.Semi D c (out c) ∧ run (get D') (S.ver S.reg c) = some (out c) := by
  obtain ⟨_, v, -⟩ := ver_one k (k.key _) a.1
  let O : T.C → T.V := fun c => (get D c).getD v
  have up := h.get_mono s
  have tO : ∀ q ∈ S.pairs u.id (S.Lam u.id W), get D' q.1 = some (O q.1) ∧ S.ok q.2 (O q.1) ∧ ¬ S.trap q.1 (O q.1) := by
    intro q hq
    obtain ⟨w, a, b⟩ := t q hq
    have : O q.1 = w := by simp [O, up _ _ a]
    rw [this]
    exact ⟨a, b, fun x => h.at (get_mem (up _ _ a)) (.inr (.inr (.inr x)))⟩
  have le : ∀ c w, on O (S.pairs u.id (S.Lam u.id W)) c = some w → get D' c = some w := by
    intro c w e
    unfold on at e; split_ifs at e with i
    obtain ⟨q, hq, rfl⟩ := i
    exact (tO q hq).1.trans e
  obtain ⟨⟨out, ho⟩, e⟩ := H.HGates O ⟨u.id, u.rk, x⟩ W
    (fun p hp => by simp [O, h.get (c := p.1) (v := p.2) (k.cst hp)]) va fun q hq => (tO q hq).2.1
  have ho := ho.mono le
  have w := stm_inj k (apartClash h) (run_mono up ho.head) hx
  have e := e.resolve_right fun ⟨q, hq, x⟩ => (tO q hq).2.2 x
  refine ⟨fun q hq => ⟨_, tO q hq⟩, w, by rw [← w.1]; exact run_mono le e, out, ho, fun c hc => ?_⟩
  have nl : S.leaf u.id = false := by
    cases l : S.leaf u.id with
    | false => rfl
    | true => rw [ho.leaf l] at hc; cases hc
  have vr := fun c hc => (w.2 nl).1 ▸ (ho.kid c hc).2
  refine ⟨⟨run_mono up (vr c hc), ?_⟩, vr c hc⟩
  cases l : S.leaf c.id with
  | true => exact ⟨by simp [H.noclaim _ _ _ l], by simp [l]⟩
  | false =>
    have m : c ∈ (S.frame u.id W).kids.filter fun c => !S.leaf c.id := by simp [hc, l]
    exact foldoutApart H k h (w.2 nl).1 (fun c hc => ⟨by simpa using (List.mem_filter.1 hc).2,
      run_mono up (vr c (List.mem_filter.1 hc).1)⟩) (run_mono up (ho.fold (List.ne_nil_of_mem m)))
      ((w.2 nl).2 ▸ a.2.2 nl) c m
theorem stepApart (H : S.Sound) (k : S.Keys D) (h : Free S.EvApart D) {u o R v} (a : S.Semi D u o)
    (r : run (get D) (S.ask none (.rcd u.id R)) = some v) (g : S.dg v = u.lam) (v0 : u.v0 = S.ev R (S.xi u.id o.2))
    (t : ∀ q ∈ S.pairs u.id R, ∃ w ∈ get D q.1, S.ok q.2 w) (nb : S.Calm D u o) :
    ∃ W z, S.Fine D u W z ∧ S.Lam u.id W = R ∧ ∃ out : Node T → T.G × Ct T,
      S.links u.id R = (S.frame u.id W).kids.map (fun c => S.link c (out c).2) ∧
      ∀ c ∈ (S.frame u.id W).kids, S.Semi D c (out c) ∧ S.time D c < S.time D u := by
  have r := ask_has k (e := .rcd ..) r
  obtain ⟨W, tb, x, hx, va, rfl⟩ := readoutApart H k (apartClash h) a.1 a.2.1 r g v0 nb
  obtain ⟨y, r1, r2⟩ := r
  obtain ⟨z, w, m, x', on, z1, z2, z3⟩ := ver_one k (k.key _) a.1
  have ry := named_older (apartClash h) z1 z2 r1 r2 (.inr (.inl ⟨rfl, .inl (by rw [z3, g]; rfl)⟩))
  have sz := older_suffix D z
  obtain ⟨c1, c2, c3, out, c4, c5⟩ := coreApart H.toBase k h sz a hx va fun q hq => by
    obtain ⟨w, a, b⟩ := t q hq
    obtain ⟨w', e⟩ := Option.isSome_iff_exists.1 (rec_older H (apartLate h) r1 r2 t q hq)
    rw [h.older_eq sz ry] at e
    have e := (h.suffix sz).get_mono (older_suffix _ _) _ _ e
    cases (h.get_mono sz _ _ e).symm.trans a
    exact ⟨_, e, b⟩
  exact ⟨W, z, ⟨tb, ⟨on, by simp [h.get z1]⟩, ⟨o, a.1, a.2, v0⟩, ⟨x, hx, va, out, c4⟩, c1, c2, c3⟩, rfl, out, c4.links,
    fun c hc => ⟨(c5 c hc).1, by simpa [time, on] using time_lt k h (c5 c hc).2⟩⟩
end LazyTwins.Sys
