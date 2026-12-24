import Twins.ProofReadout
/-! One step of extraction. -/
open Classical
namespace LazyTwins.Sys
variable {T : Ty} {S : Sys T} {D D' : L T}
/-- the verifier accepted u on D with true claims and accumulator -/
def Semi (S : Sys T) (D : L T) (u : Node T) (o : T.G × Ct T) : Prop :=
  run (get D) (S.ver S.reg u) = some o ∧ S.True' u o.2
theorem Semi.armed (k : S.Keys D) {u o} (a : S.Semi D u o) : S.Armed D (.rcd, u.lam) := by
  obtain ⟨z, v, m, x, -, a, b, c⟩ := ver_one k (k.key _) a.1
  exact ⟨_, a, _, b, .inr (.inl ⟨rfl, .inl (by rw [c])⟩)⟩
theorem Holds.mono {B B' : T.C → Option T.V} (i : ∀ c v, B c = some v → B' c = some v) {s R w out}
    (h : S.Holds B s R w out) : S.Holds B' s R w out :=
  ⟨run_mono i h.head, h.leaf, h.allow, fun c hc => ⟨(h.kid c hc).1, run_mono i (h.kid c hc).2⟩, h.links,
    fun n => run_mono i (h.fold n)⟩
theorem stm_inj (k : S.Keys D') (h : Free S.Clash D) {κ κ' i rk r r' a a' x} (p : run (get D) (S.stm κ i rk r a) = some x)
    (q : run (get D) (S.stm κ' i rk r' a') = some x) : r = r' ∧ (S.leaf i = false → κ = κ' ∧ a = a') := by
  unfold stm at p q
  cases l : S.leaf i with
  | true => simp only [l, ite_true, run_ret] at p q; cases p.trans q.symm; simp
  | false =>
    simp only [l, Bool.false_eq_true, ite_false, run_bind_some, run_ret, Option.some.injEq] at p q
    obtain ⟨v, p, rfl⟩ := p
    obtain ⟨w, q, e⟩ := q
    cases (ask_has k (e := .hdr ..) p).uniq h (ask_has k (e := .hdr ..) q) rfl (Sum.inl.inj e).symm
    simp
/-- a proof accepted on calls older than the cell z has its step 1 before z -/
theorem time_lt {ev} (k : S.Keys D) (h : Free ev D) {z c o} (a : run (get (older D z)) (S.ver S.reg c) = some o) :
    S.time D c < (older D z).length := by
  have a' := a
  simp only [ver, run_bind_some] at a'
  obtain ⟨κ, a', -⟩ := a'
  have e := (run_mono (h.get_mono (older_suffix D z)) a').symm.trans (k.key _)
  obtain ⟨y, v, m, x, o, b, -⟩ := ver_one k (e ▸ a') a
  simpa [time, o] using h.time_lt b
/-- The central step, free of the way the list is bound: a valid table whose gates are true on an older log D'. -/
theorem core (H : S.Base) (k : S.Keys D) (h : Free S.Ev D) (s : D' <:+ D) {u o x W} (a : S.Semi D u o)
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
  have w := stm_inj k (freeClash h) (run_mono up ho.head) hx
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
    exact foldout H k h (w.2 nl).1 (fun c hc => ⟨by simpa using (List.mem_filter.1 hc).2,
      run_mono up (vr c (List.mem_filter.1 hc).1)⟩) (run_mono up (ho.fold (List.ne_nil_of_mem m)))
      ((w.2 nl).2 ▸ a.2.2 nl) c m
/-- one step of extraction -/
theorem step (H : S.Sound) (k : S.Keys D) (h : Free S.Ev D) {u o R v} (a : S.Semi D u o)
    (r : run (get D) (S.ask none (.rcd u.id R)) = some v) (g : S.dg v = u.lam) (v0 : u.v0 = S.ev R (S.xi u.id o.2))
    (t : ∀ q ∈ S.pairs u.id R, ∃ w ∈ get D q.1, S.ok q.2 w) :
    ∃ W z, S.Fine D u W z ∧ S.Lam u.id W = R ∧ ∃ out : Node T → T.G × Ct T,
      S.links u.id R = (S.frame u.id W).kids.map (fun c => S.link c (out c).2) ∧
      ∀ c ∈ (S.frame u.id W).kids, S.Semi D c (out c) ∧ S.time D c < S.time D u := by
  have r := ask_has k (e := .rcd ..) r
  obtain ⟨W, tb, x, hx, va, rfl⟩ := readout H k h a.1 a.2.1 r g v0
  obtain ⟨y, r1, r2⟩ := r
  obtain ⟨z, w, m, x', on, z1, z2, z3⟩ := ver_one k (k.key _) a.1
  have ry := named_older (freeClash h) z1 z2 r1 r2 (.inr (.inl ⟨rfl, .inl (by rw [z3, g]; rfl)⟩))
  have sz := older_suffix D z
  obtain ⟨c1, c2, c3, out, c4, c5⟩ := core H.toBase k h sz a hx va fun q hq => by
    obtain ⟨w, a, b⟩ := t q hq
    obtain ⟨w', e⟩ := Option.isSome_iff_exists.1 (rec_older H (freeLate h) r1 r2 t q hq)
    rw [h.older_eq sz ry] at e
    have e := (h.suffix sz).get_mono (older_suffix _ _) _ _ e
    cases (h.get_mono sz _ _ e).symm.trans a
    exact ⟨_, e, b⟩
  exact ⟨W, z, ⟨tb, ⟨on, by simp [h.get z1]⟩, ⟨o, a.1, a.2, v0⟩, ⟨x, hx, va, out, c4⟩, c1, c2, c3⟩, rfl, out, c4.links,
    fun c hc => ⟨(c5 c hc).1, by simpa [time, on] using time_lt k h (c5 c hc).2⟩⟩
/-- tables never change -/
theorem tab_fixed (k : S.Keys D) (h : Free S.Clash D') (s : D <:+ D') {u W} (a : S.tab D u = some W) :
    S.tab D' u = some W := by
  simp only [tab, Option.bind_eq_some_iff, Option.map_eq_some_iff] at a ⊢
  obtain ⟨o, a, t, b, rfl⟩ := a
  refine ⟨o, run_mono (h.get_mono s) a, t, ?_, rfl⟩
  have A := agree_ext h s
  unfold chn at b ⊢
  split at b
  · rename_i e
    obtain ⟨c, m, p, n⟩ := find_some e
    obtain ⟨c1, c2⟩ := closed e
    simp only [Ent.cls, Cls.step.injEq] at c1
    obtain ⟨rfl, rfl⟩ := c1
    rw [n, find_mem h (s.subset m) p]
    simp only
    rw [A.sideP _ _ _ _ c2, A.chn (A.sideP _) fun j e => c2 _ (.inl ⟨j, e, rfl⟩)]
    exact b
  · cases b
end LazyTwins.Sys
