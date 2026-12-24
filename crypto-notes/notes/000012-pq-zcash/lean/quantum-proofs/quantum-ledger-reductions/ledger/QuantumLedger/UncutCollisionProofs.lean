import FlatLedger.CallRanges
/-! The proofs on the ledger, read with UNCUT collisions and X2. -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace FlatLedger.Par.Key
variable {W : Type} {P : Par W}

/-- No two distinct calls of C have one output. -/
abbrev NC (P : Par W) (C : List P.Cl) : Prop := TapeTheorems.NoColl P.h C
theorem NC.full {C : List P.Cl} (h : NC P C) {a b} (ha : a ∈ C) (hb : b ∈ C) (e : P.h a = P.h b) : a = b := h a ha b hb e
/-- The makers' calls under cm, in the order of the chain. -/
def makers (V : View P) (ws : List P.Wit) : List P.Cl :=
  (V.ch.zip ws).flatMap fun z => (List.range z.1.f.sd.n).map fun j => .cm (z.2.ow j) z.1.f.sd.a j (z.2.v' j)
/-- A call of C under cm hits a leaf value and differs from the call of its first maker. -/
def X2 (V : View P) (ws : List P.Wit) (C : List P.Cl) : Prop := ∃ o a j v, Call.cm o a j v ∈ C ∧
  ∃ m, (makers V ws).find? (fun m => P.cut (P.h m) = P.com o a j v) = some m ∧ m ≠ .cm o a j v
/-- The leaves of a tree given by its notes, era by era. -/
def nl (nt : ℕ → List P.Cm) (p : ℕ) : W := ((nt (p / 2 ^ P.dN))[p % 2 ^ P.dN]?).elim P.zero (P.leaf · (p / 2 ^ P.dN))

theorem descend {C : List P.Cl} (hC : NC P C) (tr : Bool) (lf : ℕ → W) (zs : List (Bool × W)) : ∀ d x p,
    P.climb tr d x zs = P.tn tr lf (d + zs.length) p → P.pcalls tr d x zs ⊆ C → P.tcalls tr lf (d + zs.length) p ⊆ C →
    ∃ q, q < (p + 1) * 2 ^ zs.length ∧ x = P.tn tr lf d q ∧ P.tcalls tr lf d q ⊆ C := by
  induction zs with
  | nil => intro d x p h _ h2; exact ⟨p, by simp, h, h2⟩
  | cons z zs ih =>
    intro d x p h h1 h2
    have e1 : d + (z :: zs).length = d + 1 + zs.length := by simp; omega
    rw [e1] at h h2
    simp only [pcalls, List.cons_subset] at h1
    obtain ⟨q, hq, h3, h4⟩ := ih (d + 1) _ p h h1.2 h2
    simp only [tcalls, List.cons_subset, List.append_subset] at h4
    have h5 := hC.full h1.1 h4.1 h3
    have hb : (p + 1) * 2 ^ (z :: zs).length = 2 * ((p + 1) * 2 ^ zs.length) := by simp [pow_succ]; ring
    unfold up at h5
    split_ifs at h5 with hp
    · exact ⟨2 * q + 1, by omega, (Call.nd.inj h5).2.2.2, h4.2.2⟩
    · exact ⟨2 * q, by omega, (Call.nd.inj h5).2.2.1, h4.2.1⟩

theorem read_sound {C : List P.Cl} (hC : NC P C) (l : List ℕ) (r : Read W) (x : ℕ) (g : r.Gap x)
    (len : r.path.length = P.dF) (e : P.climb true 0 (P.h (P.rcall r)) r.path = P.fileRoot l)
    (h1 : P.rcall r :: P.pcalls true 0 (P.h (P.rcall r)) r.path ⊆ C) (h2 : P.fileCalls l ⊆ C) : x ∉ l := by
  simp only [fileCalls, List.cons_subset, List.append_subset] at h1 h2
  obtain ⟨q, hq, h3, -⟩ := descend hC true (fun j => P.h (P.fcall l j)) r.path 0 _ 0 (by rw [zero_add, len]; exact e) h1.2
    (by rw [zero_add, len]; exact h2.1)
  rw [len] at hq
  have := Call.fl.inj (hC.full h1.1 (h2.2 (List.mem_map_of_mem (List.mem_range.mpr (by omega)))) h3)
  obtain ⟨e0, e1, e2, e3⟩ := this
  unfold Read.Gap at g
  rw [e0, e1, e2, e3] at g
  rcases g with g | g | g
  exacts [no_gap l _ x g.1 g.2, no_gap l _ x g.1 g.2, no_gap l _ x g.1 g.2]
theorem leaf_sound {C : List P.Cl} (hC : NC P C) (nt : ℕ → List P.Cm) (c : P.Cm) (β : ℕ) (hβ : β < P.X)
    (zs : List (Bool × W)) (len : zs.length = P.dE + P.dN) (e : P.climb false 0 (P.leaf c β) zs = P.tn false (nl nt) (P.dE + P.dN) 0)
    (h1 : P.pcalls false 0 (P.leaf c β) zs ⊆ C) (h2 : P.tcalls false (nl nt) (P.dE + P.dN) 0 ⊆ C) :
    β < 2 ^ P.dE ∧ c ∈ nt β := by
  obtain ⟨q, hq, h3, -⟩ := descend hC false (nl nt) zs 0 _ 0 (by rw [zero_add, len]; exact e) h1
    (by rw [zero_add, len]; exact h2)
  rw [len, zero_add, one_mul, pow_add] at hq
  have lt : q / 2 ^ P.dN < P.X := lt_of_lt_of_le ((Nat.div_lt_iff_lt_mul (by positivity)).mpr hq) P.X_ge
  simp only [tn, nl] at h3
  cases hl : (nt (q / 2 ^ P.dN))[q % 2 ^ P.dN]? with
  | none => rw [hl] at h3; exact absurd h3 (P.leaf_ne _ _)
  | some y =>
    rw [hl] at h3
    obtain ⟨rfl, rfl⟩ := P.leaf_inj _ _ _ _ hβ lt h3
    exact ⟨(Nat.div_lt_iff_lt_mul (by positivity)).mpr hq, List.mem_of_getElem? hl⟩
theorem leaf_exists (nt : ℕ → List P.Cm) (c : P.Cm) (β : ℕ) (hβ : β < 2 ^ P.dE) (hc : c ∈ nt β)
    (fit : (nt β).length ≤ 2 ^ P.dN) :
    ∃ zs : List (Bool × W), zs.length = P.dE + P.dN ∧ P.climb false 0 (P.leaf c β) zs = P.tn false (nl nt) (P.dE + P.dN) 0 := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
  have p2 : 0 < 2 ^ P.dN := by positivity
  have d1 : (β * 2 ^ P.dN + i) / 2 ^ P.dN = β := by
    rw [add_comm, Nat.add_mul_div_right _ _ p2, Nat.div_eq_of_lt (by omega), zero_add]
  have d2 : (β * 2 ^ P.dN + i) % 2 ^ P.dN = i := by
    rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  refine ⟨path P false (nl nt) 0 (P.dE + P.dN) (β * 2 ^ P.dN + i), path_length _ _ _ _ _, ?_⟩
  have := climb_path (P := P) false (nl nt) (P.dE + P.dN) 0 (β * 2 ^ P.dN + i)
  rw [zero_add, Nat.div_eq_of_lt (by rw [pow_add]; nlinarith)] at this
  simp only [tn, nl, d1, d2, List.getElem?_eq_getElem hi, Option.elim] at this
  exact this

theorem opening_eq {C : List P.Cl} (hC : NC P C) {o o' : P.Opening} (h : o.calls ⊆ C) (h' : o'.calls ⊆ C)
    (e : (Call.cm o.ow o.a o.j o.v : P.Cl) = .cm o'.ow o'.a o'.j o'.v) : o = o' := by
  simp only [Opening.calls, List.cons_subset] at h h'
  have e1 := Call.cm.inj e
  have e2 := Call.ow.inj (hC.full h.2.2.2.1 h'.2.2.2.1 e1.1)
  have e3 := Call.pk.inj (hC.full h.2.2.1 h'.2.2.1 e2.2)
  have e4 := Call.ak.inj (hC.full h.1 h'.1 e3.1)
  have e5 := Call.nk.inj (hC.full h.2.1 h'.2.1 e3.2)
  cases o; cases o'; simp_all
theorem plan_same {C : List P.Cl} (hC : NC P C) {q q' : P.Plan} (h : q.calls ⊆ C) (h' : q'.calls ⊆ C)
    (e : q.B = q'.B) : q.Same q' := by
  simp only [Plan.calls, List.cons_subset, List.append_subset, List.cons_append, List.nil_append] at h h'
  have e1 := Call.B.inj (hC.full h.1 h'.1 e)
  have key : ∀ i ≤ q.n, q.D i = q'.D i → q.D 0 = q'.D 0 ∧ ∀ j < i, q.c j = q'.c j := by
    intro i
    induction i with
    | zero => intro _ e; exact ⟨e, by simp⟩
    | succ i ih =>
      intro hi e
      have := Call.D.inj (hC.full (h.2.2.2 (List.mem_map_of_mem (List.mem_range.mpr hi)))
        (h'.2.2.2 (List.mem_map_of_mem (List.mem_range.mpr (e1.2.2 ▸ hi)))) e)
      obtain ⟨a, b⟩ := ih (by omega) this.1
      refine ⟨a, fun j hj => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with c | rfl
      exacts [b j c, this.2.1]
  obtain ⟨a, b⟩ := key q.n le_rfl (by rw [e1.2.1, e1.2.2])
  have e2 := Call.fe1.inj (hC.full h.2.1 h'.2.1 a)
  have e3 := Call.fe0.inj (hC.full h.2.2.1 h'.2.2.1 e2.1)
  exact ⟨e1.2.2, b, e3.1, e3.2.1, e3.2.2.1, e3.2.2.2, e2.2⟩

/-- Valid, with any witnesses, no two distinct calls with one output, and calls under cm that hit one leaf value are equal. -/
structure Ctx (len : ℕ) (es : List (En P)) (C C1 : List P.Cl) : Prop where
  valid : Valid len (chain es)
  tr : Tr (chain es)
  rel : ∀ e ∈ es, Rel (stmt (chain es) e.x.f) e.q e.w
  tie : ∀ e ∈ es, Tie e.x.f e.q
  nc : NC P C
  x2 : ∀ y ∈ es, ∀ j < y.n, ∀ o a i v, Call.cm o a i v ∈ C → y.out j = P.com o a i v →
    (Call.cm (y.w.ow j) y.x.f.sd.a j (y.w.v' j) : P.Cl) = .cm o a i v
  s1 : TapeTheorems.NoColl (fun c => P.bits (P.h c)) C1
  wsub : ∀ e ∈ es, e.w.calls e.x.f ⊆ C
  vsub : ∀ e ∈ es, vcalls (chain es) e.x.f.l ⊆ C
  tsub : ∀ e ∈ es, tieCalls e.x.f e.q ⊆ C1

namespace Ctx
variable {len : ℕ} {es : List (En P)} {C C1 : List P.Cl} (X : Ctx len es C C1)
include X

theorem ok {e} (he : e ∈ es) : e.x.Ok := X.valid.each _ (List.mem_map_of_mem he)
theorem inSub {e} (he : e ∈ es) {i} (hi : i < e.n) : e.w.inCalls e.x.f i ⊆ C := fun _ hc =>
  X.wsub e he (List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, hc⟩))
theorem opSub {e} (he : e ∈ es) {i} (hi : i < e.n) : (e.w.op i).calls ⊆ C := fun _ hc =>
  X.inSub he hi (by simp only [Wit.inCalls, List.mem_append]; exact Or.inl (Or.inl (Or.inl hc)))
theorem planSub {e} (he : e ∈ es) : e.plan.calls ⊆ C := fun _ hc =>
  X.wsub e he (List.mem_append_left _ (List.mem_append_right _ hc))
theorem outMem {e} (he : e ∈ es) {j} (hj : j < e.n) : Call.cm (e.w.ow j) e.x.f.sd.a j (e.w.v' j) ∈ C :=
  X.inSub he hj (by simp [Wit.inCalls])
theorem mem_cms {e} (he : e ∈ es) {c} : c ∈ e.x.f.cms ↔ ∃ j < e.n, e.out j = c := by
  have := (X.rel e he).outs
  simp only [stmt] at this
  rw [this]; simp

/-- Leaves. -/
theorem leaf {e} (he : e ∈ es) {i} (hi : i < e.n) (hr : e.real i) :
    ∃ y ∈ es, y.x.t < e.x.f.l ∧ P.era y.x.t = e.β i ∧ ∃ j < y.n, y.out j = (e.w.op i).cm := by
  obtain ⟨a, b, c⟩ := (X.rel e he).path i hi hr
  have := leaf_sound X.nc (notes (pre (chain es) e.x.f.l)) _ _ a _ b c
    (fun _ hc => X.inSub he hi (by simp only [Wit.inCalls, List.mem_append]; exact Or.inl (Or.inr hc)))
    (fun _ hc => X.vsub e he (List.mem_append_left _ hc))
  obtain ⟨y, hy, e1, e2⟩ := mem_notes.mp this.2
  obtain ⟨hy1, lt⟩ := mem_pre.mp hy
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy1
  exact ⟨z, hz, lt, e1, (X.mem_cms hz).mp e2⟩
/-- Values. -/
theorem value {y} (hy : y ∈ es) {j} (hj : j < y.n) {o : P.Opening} (ho : o.calls ⊆ C) (e : y.out j = o.cm) :
    y.w.v' j = o.v :=
  (Call.cm.inj (X.x2 y hy j hj _ _ _ _ (ho (by simp [Opening.calls])) e)).2.2.2
theorem oeq {y} (hy : y ∈ es) {j} (hj : j < y.n) {o o' : P.Opening} (h : o.calls ⊆ C) (h' : o'.calls ⊆ C)
    (l : y.out j = o.cm) (e : o.cm = o'.cm) : o = o' :=
  opening_eq X.nc h h' ((X.x2 y hy j hj _ _ _ _ (h (by simp [Opening.calls])) l).symm.trans
    (X.x2 y hy j hj _ _ _ _ (h' (by simp [Opening.calls])) (l.trans e)))
theorem req {e} (he : e ∈ es) {i} (hi : i < e.n) (hr : e.real i) {o : P.Opening} (h : o.calls ⊆ C)
    (c : (e.w.op i).cm = o.cm) : e.w.op i = o :=
  let ⟨_, hy, _, _, _, hj, l⟩ := X.leaf he hi hr
  X.oeq hy hj (X.opSub he hi) h l c
/-- Gaps. -/
theorem gap {e} (he : e ∈ es) {i} (hi : i < e.n) (hr : e.real i) {f} (h0 : e.β i ≤ f) (h1 : f < P.ix e.x.f.l) :
    (e.w.op i).nf f ∉ F (chain es) f := by
  obtain ⟨a, b, c⟩ := (X.rel e he).read i hi hr f h0 h1
  simp only [stmt, List.getElem?_map, List.getElem?_range h1, Option.map_some, Option.some.injEq] at c
  have := read_sound X.nc (F (pre (chain es) e.x.f.l) f) _ _ a b c.symm
    (fun _ hc => X.inSub he hi (List.mem_append_right _ (List.mem_flatMap.mpr ⟨f, List.mem_range.mpr h1, hc⟩)))
    (fun _ hc => X.vsub e he (List.mem_append_right _ (List.mem_flatMap.mpr ⟨f, List.mem_range.mpr h1, hc⟩)))
  intro hm
  obtain ⟨y, hy, j, hj, e1, e2⟩ := mem_F.mp hm
  exact this (mem_F.mpr ⟨y, mem_pre.mpr ⟨hy, lt_of_era (P := P) (by omega)⟩, j, hj, e1, e2⟩)

theorem showsAll {e} (he : e ∈ es) {i} (hi : i < e.n) (hr : e.real i) : ShowsAll e.x.f i (e.w.op i) := by
  have r := X.rel e he
  have t := X.tie e he
  refine ⟨?_, fun hp => ?_⟩
  · rw [t.n0 i hi, r.y0 i hi]; simp [Wit.ycall, hr, stmt, Opening.nf, Opening.y]
  · rw [t.n1 hp i hi, r.y1 i hi]; simp [Wit.ycall, hr, stmt, hp, Opening.nf, Opening.y]
theorem files {e} (he : e ∈ es) {i} (hi : i < e.n) (hr : e.real i) :
    P.filed (e.x.slot i) = (e.w.op i).nf (P.era e.x.t) := by
  obtain ⟨a, b⟩ := X.showsAll he hi hr
  rcases era_window (P := P) (X.ok he).since (X.ok he).till with h | h
  · simp [filed, Mined.slot, h, a]
  · simp [filed, Mined.slot, h.2, b h.1]

/-- Ports. -/
theorem port_B {e} (he : e ∈ es) {B} (hB : Call.nm B ∈ C1) (ea : e.x.f.sd.a = P.name B) : e.plan.B = B := by
  have := Call.nm.inj (X.s1 (.nm e.q.B) (X.tsub e he (by simp [tieCalls])) _ hB ((X.tie e he).a.symm.trans ea))
  rw [← this]; exact (X.rel e he).B.symm
theorem same_a {e e'} (he : e ∈ es) (he' : e' ∈ es) (ea : e.x.f.sd.a = e'.x.f.sd.a) : e.plan.Same e'.plan :=
  plan_same X.nc (X.planSub he) (X.planSub he')
    ((X.port_B he (X.tsub e' he' (by simp [tieCalls])) (ea.trans (X.tie e' he').a)).trans (X.rel e' he').B)
theorem same_m {e} (he : e ∈ es) {s} (hs : Call.tx s ∈ C1) (em : P.tid e.x.f.sd = P.tid s) : e.x.f.sd = s :=
  Call.tx.inj (X.s1 (.tx e.x.f.sd) (X.tsub e he (by simp [tieCalls])) _ hs (congrArg P.fmt em))

/-- Names. -/
theorem names_name {e} (he : e ∈ es) {i} {o : P.Opening} (hw : o.wide ⊆ C) (hs : o.short ⊆ C1)
    (h : Shows e.x.f i o) : e.real i ∧ e.w.op i = o := by
  obtain ⟨hi, g, hg, h⟩ := h
  have r := X.rel e he
  have t := X.tie e he
  have m1 : Call.nm (o.y g) ∈ C1 := hs (List.mem_map_of_mem (f := fun f => Call.nm (o.y f)) (List.mem_range.mpr hg))
  have m2 : Call.nf o.kx o.cm g ∈ C :=
    hw (List.mem_append_right _ (List.mem_map_of_mem (f := fun f => Call.nf o.kx o.cm f) (List.mem_range.mpr hg)))
  have fin : ∀ f, e.w.ycall i f ∈ C → P.h (e.w.ycall i f) = o.y g → e.real i ∧ e.w.op i = o := by
    intro f hf ey
    have := X.nc.full hf m2 ey
    unfold Wit.ycall at this
    split_ifs at this with hr
    exact ⟨hr, X.req he hi hr (fun _ hc => hw (List.mem_append_left _ hc)) (Call.nf.inj this).2.1⟩
  have mem : ∀ c, c ∈ [Call.nm (e.q.y0 i), Call.nm (e.q.y1 i)] → c ∈ C1 := fun c hc =>
    X.tsub e he (List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, hc⟩))
  rcases h with h | h
  · have := Call.nm.inj (X.s1 (.nm (e.q.y0 i)) (mem _ (by simp)) _ m1 ((t.n0 i hi).symm.trans h))
    exact fin (P.ix e.x.f.l) (X.inSub he hi (by simp [Wit.inCalls])) ((r.y0 i hi).symm.trans this)
  · cases hp : P.pb e.x.f.l with
    | false => have := (X.ok he).one hp i hi; have := name_pos (P := P) (o.y g); unfold Opening.nf at h; omega
    | true =>
      have := Call.nm.inj (X.s1 (.nm (e.q.y1 i)) (mem _ (by simp)) _ m1 ((t.n1 hp i hi).symm.trans h))
      have y1 := r.y1 i hi
      simp only [stmt, hp, if_true] at y1
      exact fin _ (X.inSub he hi (by simp [Wit.inCalls])) (y1.symm.trans this)

/-- Dates: f = e + d. -/
theorem names_date {e} (he : e ∈ es) {i} (hi : i < e.n) {o : P.Opening} (hw : o.wide ⊆ C) (hs : o.short ⊆ C1) {g}
    (hg : g < 2 ^ P.dE) : (e.x.f.nf0 i = o.nf g → g = P.ix e.x.f.l) ∧ (e.x.f.nf1 i = o.nf g → g = P.ix e.x.f.l + 1) := by
  have er := (X.ok he).eras
  have il := ix_le (P := P) (X.ok he).since
  have inj : ∀ f < 2 ^ P.dE, o.nf g = o.nf f → g = f := fun f hf x => (Call.nf.inj (X.nc.full
    (hw (List.mem_append_right _ (List.mem_map_of_mem (f := fun f => Call.nf o.kx o.cm f) (List.mem_range.mpr hg))))
    (hw (List.mem_append_right _ (List.mem_map_of_mem (f := fun f => Call.nf o.kx o.cm f) (List.mem_range.mpr hf))))
    (Call.nm.inj (X.s1 _ (hs (List.mem_map_of_mem (f := fun f => Call.nm (o.y f)) (List.mem_range.mpr hg)))
      _ (hs (List.mem_map_of_mem (f := fun f => Call.nm (o.y f)) (List.mem_range.mpr hf))) x)))).2.2
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨hr, rfl⟩ := X.names_name he hw hs ⟨hi, g, hg, Or.inl h⟩
    exact inj _ (by omega) (h.symm.trans (X.showsAll he hi hr).1)
  · obtain ⟨hr, rfl⟩ := X.names_name he hw hs ⟨hi, g, hg, Or.inr h⟩
    cases hp : P.pb e.x.f.l with
    | false => have := (X.ok he).one hp i hi; have := name_pos (P := P) ((e.w.op i).y g); unfold Opening.nf at h; omega
    | true => exact inj _ (by omega) (h.symm.trans ((X.showsAll he hi hr).2 hp))

theorem order {k k' : Fin es.length} {i i'} (hi : i < es[k].n) (hi' : i' < es[k'].n)
    (lt : k < k' ∨ (k = k' ∧ i < i')) : es[k].x.t ≤ es[k'].x.t ∧ P.Passes (es[k].x.slot i) (es[k'].x.slot i') := by
  have nm := List.pairwise_flatMap.mp X.valid.names
  rcases lt with lt | ⟨rfl, lt⟩
  · have a := List.pairwise_iff_getElem.mp (List.pairwise_map.mp X.valid.sorted) k k' k.2 k'.2 lt
    have b := List.pairwise_iff_getElem.mp (List.pairwise_map.mp nm.2) k k' k.2 k'.2 lt
    exact ⟨a, b _ (List.mem_map_of_mem (List.mem_range.mpr hi)) _ (List.mem_map_of_mem (List.mem_range.mpr hi'))⟩
  · have b := List.pairwise_iff_getElem.mp (List.pairwise_map.mp
      (nm.1 es[k].x (List.mem_map_of_mem (List.getElem_mem k.2)))) i i' (by simpa using hi) (by simpa using hi') lt
    exact ⟨le_rfl, by simpa using b⟩

omit X in
theorem index {e} (he : e ∈ es) : ∃ k : Fin es.length, es[k] = e := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he
  exact ⟨⟨k, hk⟩, rfl⟩
omit X in
theorem mem (k : Fin es.length) : es[k] ∈ es := List.getElem_mem k.2

omit X in
def LeavesDiffer (es : List (En P)) (t : ℕ) : Prop := ∀ k k' : Fin es.length, ∀ j j', es[k].x.t < t → es[k'].x.t < t →
  j < es[k].n → j' < es[k'].n → es[k].out j = es[k'].out j' → k = k' ∧ j = j'
omit X in
def SpentOnce (es : List (En P)) (t : ℕ) : Prop := ∀ k k' : Fin es.length, ∀ i i', es[k].x.t ≤ t → es[k'].x.t ≤ t →
  i < es[k].n → i' < es[k'].n → es[k].real i → es[k'].real i' → (es[k].w.op i).cm = (es[k'].w.op i').cm → k = k' ∧ i = i'

theorem window {t} (U : LeavesDiffer es t) {k k' : Fin es.length} {i i'} (ht : es[k'].x.t ≤ t) (hi : i < es[k].n)
    (hi' : i' < es[k'].n) (hr : es[k].real i) (hr' : es[k'].real i') (e : (es[k].w.op i).cm = (es[k'].w.op i').cm) :
    ¬ (k < k' ∨ (k = k' ∧ i < i')) := by
  intro lt
  obtain ⟨le, ps⟩ := X.order hi hi' lt
  have eo := X.req (mem k) hi hr (X.opSub (mem k') hi') e
  obtain ⟨y, hy, a1, a2, j, hj, a3⟩ := X.leaf (mem k) hi hr
  obtain ⟨y', hy', b1, b2, j', hj', b3⟩ := X.leaf (mem k') hi' hr'
  obtain ⟨m, rfl⟩ := index hy
  obtain ⟨m', rfl⟩ := index hy'
  have s := (X.ok (mem k)).since
  have s' := (X.ok (mem k')).since
  obtain ⟨rfl, -⟩ := U m m' j j' (by omega) (by omega) hj hj' (a3.trans (e.trans b3.symm))
  have fl := X.files (mem k) hi hr
  have e1 : P.era es[m].x.t ≤ P.era es[k].x.t := era_mono (by omega)
  have e2 : P.era es[k].x.t ≤ P.era es[k'].x.t := era_mono le
  obtain ⟨sh0, sh1⟩ := X.showsAll (mem k') hi' hr'
  by_cases c : P.era es[k].x.t < P.ix es[k'].x.f.l
  · exact X.gap (mem k') hi' hr' (by omega) c
      (mem_F.mpr ⟨_, List.mem_map_of_mem (mem k), i, hi, rfl, by rw [fl, eo]⟩)
  · by_cases c' : P.era es[k].x.t = P.ix es[k'].x.f.l
    · exact ps.1 ⟨c', by rw [fl, eo, c']; exact sh0.symm⟩
    · rcases era_window (P := P) s' (X.ok (mem k')).till with h | h
      · omega
      · have c'' : P.era es[k].x.t = P.ix es[k'].x.f.l + 1 := by omega
        exact ps.2 ⟨h.1, c'', by rw [fl, eo, c'']; exact (sh1 h.1).symm⟩

theorem once_of {t} (U : LeavesDiffer es t) : SpentOnce es t := by
  intro k k' i i' ht ht' hi hi' hr hr' e
  have a := X.window U ht' hi hi' hr hr' e
  have b := X.window U ht hi' hi hr' hr e.symm
  simp only [not_or, not_and, not_lt] at a b
  have : k = k' := le_antisymm b.1 a.1
  exact ⟨this, le_antisymm (b.2 this.symm) (a.2 this)⟩

/-- Two forms with one a are one form. -/
theorem plan_once {t} (O : SpentOnce es t) {k k' : Fin es.length} (ht : es[k].x.t ≤ t) (ht' : es[k'].x.t ≤ t)
    (ea : es[k].x.f.sd.a = es[k'].x.f.sd.a) : k = k' := by
  have sm := X.same_a (mem k) (mem k') ea
  by_cases hr : ∃ i < es[k].n, es[k].real i
  · obtain ⟨i, hi, hr⟩ := hr
    have c := sm.c i hi
    simp only [Wit.plan, Wit.c, hr, if_true] at c
    split_ifs at c with hr'
    exact (O k k' i i ht ht' hi (lt_of_lt_of_eq hi sm.n) hr hr' (Option.some.inj c)).1
  · have r := X.rel _ (mem k)
    have z : ∑ i ∈ Finset.range es[k].n, (es[k].w.ins i).v = 0 := Finset.sum_eq_zero fun i hi =>
      r.dummy i (Finset.mem_range.mp hi) (by
        by_contra c; exact hr ⟨i, Finset.mem_range.mp hi, by simpa using c⟩)
    have b := r.bal
    have f0 := (X.ok (mem k)).fee0
    have f1 := r.fee
    have f2 := r.cap
    simp only [stmt] at b f1
    rw [z] at b
    have ne := X.tr.funded _ (List.mem_map_of_mem (mem k)) (by omega)
    obtain ⟨d, ds, hd⟩ := List.exists_cons_of_ne_nil ne
    have id := sm.id
    simp only [Wit.plan, idOf, hd, List.head?_cons] at id
    have m1 : d ∈ P.tins es[k].x.f.sd.rest := by rw [hd]; simp
    have m2 : d ∈ P.tins es[k'].x.f.sd.rest := List.mem_of_mem_head? (by rw [← id]; simp)
    have pw := List.pairwise_iff_getElem.mp (List.pairwise_map.mp (List.pairwise_flatMap.mp X.tr.once).2)
    rcases lt_trichotomy k k' with c | c | c
    · exact absurd rfl (pw k k' k.2 k'.2 c d m1 d m2)
    · exact c
    · exact absurd rfl (pw k' k k'.2 k.2 c d m2 d m1)

/-- Leaves differ. -/
theorem differ (t : ℕ) : LeavesDiffer es t := by
  induction t with
  | zero => intro k k' j j' h; omega
  | succ t ih =>
    intro k k' j j' ht ht' hj hj' e
    have := Call.cm.inj (X.x2 _ (mem k) j hj _ _ _ _ (X.outMem (mem k') hj') e)
    exact ⟨X.plan_once (X.once_of ih) (by omega) (by omega) this.2.1, this.2.2.1⟩
theorem leaves_differ {k k' : Fin es.length} {j j'} (hj : j < es[k].n) (hj' : j' < es[k'].n)
    (e : es[k].out j = es[k'].out j') : k = k' ∧ j = j' :=
  X.differ (es[k].x.t + es[k'].x.t + 1) k k' j j' (by omega) (by omega) hj hj' e
theorem spent_once {k k' : Fin es.length} {i i'} (hi : i < es[k].n) (hi' : i' < es[k'].n) (hr : es[k].real i)
    (hr' : es[k'].real i') (e : (es[k].w.op i).cm = (es[k'].w.op i').cm) : k = k' ∧ i = i' :=
  X.once_of (X.differ (es[k].x.t + es[k'].x.t)) k k' i i' (by omega) (by omega) hi hi' hr hr' e
theorem one_plan {k k' : Fin es.length} (ea : es[k].x.f.sd.a = es[k'].x.f.sd.a) : k = k' :=
  X.plan_once (X.once_of (X.differ (es[k].x.t + es[k'].x.t))) (by omega) (by omega) ea
end Ctx
namespace Ctx
variable {len : ℕ} {es : List (En P)} {C C1 : List P.Cl} (X : Ctx len es C C1)
include X

theorem note_of {c β} (h : c ∈ notes (chain es) β) : ∃ y ∈ es, P.era y.x.t = β ∧ ∃ j < y.n, y.out j = c := by
  obtain ⟨y, hy, e1, e2⟩ := mem_notes.mp h
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
  exact ⟨z, hz, e1, (X.mem_cms hz).mp e2⟩

/-- A real input is not live. -/
theorem not_live {e} (he : e ∈ es) {i} (hi : i < e.n) (hr : e.real i) : ¬ Live (chain es) (e.w.op i) := by
  rintro ⟨β, h1, h2⟩
  obtain ⟨y, hy, a2, j, hj, a3⟩ := X.note_of h1
  obtain ⟨y', hy', b1, b2, j', hj', b3⟩ := X.leaf he hi hr
  obtain ⟨m, rfl⟩ := index hy
  obtain ⟨m', rfl⟩ := index hy'
  obtain ⟨rfl, -⟩ := X.leaves_differ hj hj' (a3.trans b3.symm)
  have s := (X.ok he).since
  have s' := (X.ok he).eras
  exact h2 (P.era e.x.t) (a2 ▸ era_mono (by omega)) (by omega)
    (mem_F.mpr ⟨_, List.mem_map_of_mem he, i, hi, rfl, X.files he hi hr⟩)

theorem no_sup {cl : List P.Opening} (hc : ∀ o ∈ cl, o.calls ⊆ C) : ¬ Sup (chain es) cl := by
  rintro ⟨nd, lv, big⟩
  replace lv := fun o ho => (lv o ho).2
  have mo : ∀ {y j}, y ∈ es → j < y.n → ∀ o : P.Opening, o.calls ⊆ C → y.out j = o.cm → (o.cm, o.v) ∈ outsL es :=
    fun hy hj o ho e => List.mem_flatMap.mpr ⟨_, hy, List.mem_map.mpr ⟨_, List.mem_range.mpr hj, by
      rw [e, X.value hy hj ho e]⟩⟩
  have mi : ∀ z ∈ insL es, ∃ e ∈ es, ∃ i < e.n, e.real i ∧ z = ((e.w.op i).cm, (e.w.op i).v) := by
    intro z hz
    obtain ⟨e, he, hz⟩ := List.mem_flatMap.mp hz
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hz
    obtain ⟨h1, h2⟩ := List.mem_filter.mp hi
    exact ⟨e, he, i, List.mem_range.mp h1, h2, rfl⟩
  have le := sum_le_of_sub (l := insL es ++ cl.map fun o => (o.cm, o.v)) (l' := outsL es) (·.2)
    (List.nodup_append.mpr ⟨nodup_pos _ _ _ (fun _ => List.nodup_range.filter _) fun k k' i hi i' hi' e =>
        X.spent_once (List.mem_range.mp (List.mem_filter.mp hi).1) (List.mem_range.mp (List.mem_filter.mp hi').1)
          (List.mem_filter.mp hi).2 (List.mem_filter.mp hi').2 (Prod.mk.inj e).1,
      nd.map_on fun o ho o' ho' e => by
        obtain ⟨_, hy, -, _, hj, l⟩ := X.note_of (lv o ho).choose_spec.1
        exact X.oeq hy hj (hc o ho) (hc o' ho') l (Prod.mk.inj e).1,
      fun a ha b hb e => by
        obtain ⟨x, hx, i, hi, hr, rfl⟩ := mi a ha
        obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hb
        exact X.not_live hx hi hr (X.req hx hi hr (hc o ho) (Prod.mk.inj e).1 ▸ lv o ho)⟩)
    (List.append_subset.mpr ⟨fun z hz => by
        obtain ⟨x, hx, i, hi, hr, rfl⟩ := mi z hz
        obtain ⟨y, hy, -, -, j, hj, e⟩ := X.leaf hx hi hr
        exact mo hy hj _ (X.opSub hx hi) e,
      fun z hz => by
        obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hz
        obtain ⟨β, h1, -⟩ := lv o ho
        obtain ⟨y, hy, -, j, hj, e⟩ := X.note_of h1
        exact mo hy hj o (hc o ho) e⟩)
  rw [pool_eq _ es fun e he => ⟨X.rel e he, by have := (X.ok he).shape; unfold En.n; omega⟩] at big
  simp only [List.map_append, List.sum_append, List.map_map, Function.comp_def] at le
  omega

theorem no_dbl {named : List P.Opening} (hw : ∀ o ∈ named, o.wide ⊆ C) (hs : ∀ o ∈ named, o.short ⊆ C1) :
    ¬ Dbl (chain es) named := by
  have cast : ∀ k : Fin (chain es).length, ∃ m : Fin es.length, (m : ℕ) = k ∧ (chain es)[k] = es[m].x :=
    fun k => ⟨⟨k, by simpa using k.2⟩, rfl, by simp⟩
  rintro (⟨o, ho, k, k', i, i', ne, s, s'⟩ | ⟨k, k', ne, e⟩ | nd)
  · obtain ⟨m, e1, e2⟩ := cast k
    obtain ⟨m', e1', e2'⟩ := cast k'
    rw [e2] at s; rw [e2'] at s'
    obtain ⟨r, a⟩ := X.names_name (mem m) (hw o ho) (hs o ho) s
    obtain ⟨r', a'⟩ := X.names_name (mem m') (hw o ho) (hs o ho) s'
    obtain ⟨rfl, rfl⟩ := X.spent_once s.1 s'.1 r r' (by rw [a, a'])
    exact ne (by rw [Fin.ext (e1.symm.trans e1')])
  · obtain ⟨m, e1, e2⟩ := cast k
    obtain ⟨m', e1', e2'⟩ := cast k'
    rw [e2, e2'] at e
    have := X.same_m (mem m) (X.tsub _ (mem m') (by simp [tieCalls])) e
    obtain rfl := X.one_plan (congrArg (·.a) this)
    exact ne (Fin.ext (e1.symm.trans e1'))
  · refine nd ?_
    have : (chain es).flatMap (·.f.cms) = es.flatMap fun e => (List.range e.n).map e.out := by
      rw [List.flatMap_map]
      exact List.flatMap_congr fun e he => (X.rel e he).outs
    rw [this]
    exact nodup_pos _ _ _ (fun _ => List.nodup_range) fun k k' j hj j' hj' e =>
      X.leaves_differ (List.mem_range.mp hj) (List.mem_range.mp hj') e

/-- The step against a log entry. -/
theorem logged {e} (he : e ∈ es) {A : P.Acct} {r : P.Req} (h1 : (r.plan A).calls ⊆ C)
    (h2 : [Call.tx (r.sd A), .nm (r.plan A).B] ⊆ C1) (em : P.tid e.x.f.sd = P.tid (r.sd A)) :
    e.x.f.sd = r.sd A ∧ e.plan.Same (r.plan A) ∧ e.x.f.fee ≤ r.cap ∧ e.x.f.l ≤ r.lmax ∧
      e.x.f.cm0 = (A.op (r.change A e.x.f.fee)).cm := by
  have sd := X.same_m he (h2 (by simp)) em
  have ea : e.x.f.sd.a = r.a A := by rw [sd]; rfl
  have sm := plan_same X.nc (X.planSub he) h1 (X.port_B he (h2 (by simp)) ea)
  have rl := X.rel e he
  refine ⟨sd, sm, rl.fee.trans_eq sm.cap, rl.last.trans_eq sm.lmax, ?_⟩
  have o := rl.outs
  have c := rl.chg
  have w : e.w.w = r.w := sm.w
  have ow : e.w.ow 0 = r.ow0 A := sm.ow0
  simp only [stmt, Form.cms] at o c
  rw [← (X.ok he).shape, List.range_succ_eq_map, List.map_cons] at o
  rw [(List.cons.inj o).1, ow, ea, show e.w.v' 0 = r.w - e.x.f.fee by omega]
  rfl

variable {A : ℕ → P.Acct} {lg : Log P} (l1 : ∀ z ∈ lg, (z.2.plan (A z.1)).calls ⊆ C)
  (l2 : ∀ z ∈ lg, [Call.tx (z.2.sd (A z.1)), .nm (z.2.plan (A z.1)).B] ⊆ C1)
include l1 l2

theorem no_dev {named : List P.Opening} (hw : ∀ o ∈ named, o.wide ⊆ C) (hs : ∀ o ∈ named, o.short ⊆ C1) :
    ¬ Dev A lg (chain es) named := by
  rintro ⟨x, hx, z, hz, em, h⟩
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
  obtain ⟨a, sm, b, c, d⟩ := X.logged he (l1 z hz) (l2 z hz) em
  rcases h with h | h | h | h | ⟨o, ho, i, hi, h | h⟩
  · exact h a
  · omega
  · omega
  · exact h d
  · have ci := (sm.c i hi).trans h.1
    simp only [Wit.plan, Wit.c] at ci
    split_ifs at ci with hr
    obtain rfl := X.req he hi hr (fun _ hc => hw o ho (List.mem_append_left _ hc)) (Option.some.inj ci)
    exact h.2.elim (fun c => c (X.showsAll he hi hr)) (X.not_live he hi hr)
  · obtain ⟨hr, eo⟩ := X.names_name he (hw o ho) (hs o ho) h.1
    exact h.2 (by rw [← sm.c i hi, ← eo]; simp [Wit.plan, Wit.c, hr])

theorem no_lost (ap : ∀ z ∈ lg, z.2.Ok) (nm : ¬ Miss A lg) : ¬ Lost A lg (chain es) := by
  rintro ⟨x, hx, z, hz, em, h⟩
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
  obtain ⟨a, sm, b, c, d⟩ := X.logged he (l1 z hz) (l2 z hz) em
  have ok := ap z hz
  have two := ok.two
  rcases h with h | ⟨j, b, u, v, rcm, text, coin, py, h⟩
  · refine h (List.mem_flatMap.mpr ⟨_, hx, List.mem_filter.mpr ⟨List.mem_append_right _ ?_, ?_⟩⟩)
    · obtain ⟨m, hm⟩ : ∃ m, z.2.n - 1 = m + 1 := ⟨z.2.n - 2, by omega⟩
      simp [a, Req.sd, hm, List.range'_succ, Req.change]
    · have := ok.wlt
      simp only [Req.change, Form.cms, List.getElem?_cons_zero, d, decide_eq_true_eq, and_true]; omega
  · obtain ⟨j1, jn, uj, eo⟩ := id py
    have dec : P.Dec ((A b).dk u) (P.Enc ((A b).ek u) (v, rcm, text) coin) = some (v, rcm, text) := by
      by_contra c; exact nm ⟨z, hz, j, b, u, v, rcm, text, coin, py, c⟩
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    have jl : j < z.2.n - 1 := by omega
    refine h (List.mem_flatMap.mpr ⟨_, hx, List.mem_filter.mpr ⟨List.mem_append_left _ ?_, ?_⟩⟩)
    · refine List.mem_flatMap.mpr ⟨((z.2.outs (j + 1)).ent, j + 1), ?_, List.mem_filterMap.mpr ⟨u, List.mem_range.mpr uj, ?_⟩⟩
      · rw [List.mem_zipIdx_iff_le_and_getElem?_sub]
        simp [a, Req.sd, jl, add_comm]
      · simp [eo, Out.ent, dec, a, Req.sd]
    · have := ok.vout _ jn
      rw [eo] at this
      simp only [Form.cms, List.getElem?_cons_succ, a, Req.sd, decide_eq_true_eq]
      refine ⟨this, ?_⟩
      simp [jl, add_comm 1 j, eo, Out.ow, Out.v, Acct.op, Opening.cm, Opening.ow, Acct.pk]

theorem thf_forge {e} (he : e ∈ es) {b i} {o : P.Opening} (hw : o.wide ⊆ C) (hs : o.short ⊆ C1)
    (hk : P.kcalls (A b).vk (A b).uw ⊆ C) (h : ThfAt A lg b o e.x.f i) : ForgeAt A lg b o e.x.f e.q i := by
  obtain ⟨kd, sh, no⟩ := h
  obtain ⟨hr, eo⟩ := X.names_name he hw hs sh
  have rl := X.rel e he
  have ks : P.kcalls e.w.vk e.w.uw ⊆ C := fun _ hc => X.wsub e he (List.mem_append_left _ (List.mem_append_left _ hc))
  simp only [kcalls, List.cons_subset] at hk ks
  have e1 := Call.kd.inj (X.nc.full ks.2.1 hk.2.1 ((congrArg (·.kd) eo).trans kd))
  have e2 := Call.vk.inj (X.nc.full ks.1 hk.1 e1.1)
  refine ⟨?_, fun ⟨r, hr', em⟩ => no ⟨r, hr', em, ?_⟩⟩
  · rw [readSig, rl.wr i sh.1 hr, rl.ct, eo, P.xor_cancel, P.sxor_cancel, ← e2]; exact rl.ver
  · obtain ⟨-, sm, -⟩ := X.logged he (l1 _ hr') (l2 _ hr') em.symm
    refine ⟨lt_of_lt_of_eq sh.1 sm.n, ?_⟩
    rw [← sm.c i sh.1, ← eo]; simp [Wit.plan, Wit.c, hr]
end Ctx
theorem nf_inj {C C1 : List P.Cl} (nc : NC P C) (s1 : TapeTheorems.NoColl (fun c => P.bits (P.h c)) C1) {o o' : P.Opening}
    (hw : o.wide ⊆ C) (hs : o.short ⊆ C1) (hw' : o'.wide ⊆ C) (hs' : o'.short ⊆ C1) {f f'} (hf : f < 2 ^ P.dE)
    (hf' : f' < 2 ^ P.dE) (e : o.nf f = o'.nf f') : o.cm = o'.cm ∧ f = f' :=
  (Call.nf.inj (nc.full
    (hw (List.mem_append_right _ (List.mem_map_of_mem (f := fun f => Call.nf o.kx o.cm f) (List.mem_range.mpr hf))))
    (hw' (List.mem_append_right _ (List.mem_map_of_mem (f := fun f => Call.nf o'.kx o'.cm f) (List.mem_range.mpr hf'))))
    (Call.nm.inj (s1 _ (hs (List.mem_map_of_mem (f := fun f => Call.nm (o.y f)) (List.mem_range.mpr hf)))
      _ (hs' (List.mem_map_of_mem (f := fun f => Call.nm (o'.y f)) (List.mem_range.mpr hf'))) e)))).2

/-- The next block passes the native rules. -/
theorem block_passes {len : ℕ} {ch B1 B2 : List P.Mined} {C C1 : List P.Cl} (nc : NC P C)
    (s1 : TapeTheorems.NoColl (fun c => P.bits (P.h c)) C1) (V : Valid len ch) {A r l fee s}
    (R : Ready len ch A r l fee) (Fr : Fresh ch A r l s) (Bs : Beside len ch B1 B2 (r.form A s l fee))
    (nm : ∀ i < r.n, ∀ z, r.ins i = some z → (A.op z).wide ⊆ C ∧ (A.op z).short ⊆ C1)
    (un : ∀ i < r.n, ∀ z, r.ins i = some z → ∀ x ∈ ch, ∀ j, ¬ Shows x.f j (A.op z)) :
    Valid (len + 1) (ch ++ (B1 ++ ⟨len, r.form A s l fee⟩ :: B2)) := by
  set x : P.Mined := ⟨len, r.form A s l fee⟩ with hx
  have f1 := R.fee1
  have f2 := R.ok.cap
  have f3 := R.ok.wlt
  have two := R.ok.two
  have il := ix_le (P := P) R.since
  have er := Bs.eras
  have xo : x.Ok := ⟨R.since, R.till, R.fee0, by show fee < _; omega, R.ok.vbal, by simp [x, Req.form, Req.sd]; omega,
    fun hp i _ => by simp only [x, Req.form] at hp ⊢; simp [hp], Bs.eras, R.ty, Bs.ok⟩
  have mem : ∀ y ∈ ch ++ (B1 ++ x :: B2), y = x ∨ y ∈ ch ++ (B1 ++ B2) := fun y hy => by
    simp only [List.mem_append, List.mem_cons] at hy ⊢; tauto
  have new : ∀ i < r.n, ∀ d, d = 0 ∨ (P.pb l = true ∧ d = 1) → P.name (r.y A s i (P.ix l + d)) ∉ F ch (P.ix l + d) := by
    intro i hi d hd
    cases hz : r.ins i with
    | none => exact Fr.new i hi hz d hd
    | some z =>
      intro hm
      obtain ⟨y, hy, j, hj, -, e⟩ := mem_F.mp hm
      refine un i hi z hz y hy j ⟨hj, P.ix l + d, by omega, ?_⟩
      simp only [Req.y, hz, Option.elim] at e
      unfold filed at e; split_ifs at e
      exacts [Or.inl e, Or.inr e]
  have apart : ∀ i < r.n, ∀ i' < r.n, i ≠ i' → ∀ d, d = 0 ∨ (P.pb l = true ∧ d = 1) →
      P.name (r.y A s i (P.ix l + d)) ≠ P.name (r.y A s i' (P.ix l + d)) := by
    intro i hi i' hi' ne d hd
    cases hz : r.ins i with
    | none => exact Fr.apart i hi i' hi' ne hz d hd
    | some z =>
      cases hz' : r.ins i' with
      | none => exact (Fr.apart i' hi' i hi ne.symm hz' d hd).symm
      | some z' =>
        intro e
        simp only [Req.y, hz, hz', Option.elim] at e
        exact ne (R.distinct i hi i' hi' z z' hz hz' (nf_inj nc s1 (nm i hi z hz).1 (nm i hi z hz).2 (nm i' hi' z' hz').1
          (nm i' hi' z' hz').2 (by omega) (by omega) e).1)
  refine ⟨?_, fun y hy => ?_, fun y hy => ?_, ?_, fun t => ?_⟩
  · have ht : ∀ y ∈ B1 ++ x :: B2, y.t = len := fun y hy => by
      simp only [List.mem_append, List.mem_cons] at hy
      rcases hy with h | rfl | h
      exacts [Bs.height y (by simp [h]), rfl, Bs.height y (by simp [h])]
    refine List.pairwise_append.mpr ⟨V.sorted, List.pairwise_of_forall_mem_list fun a ha b hb => ?_, fun a ha b hb => ?_⟩
    · rw [ht a ha, ht b hb]
    · have := V.below a ha; rw [ht b hb]; omega
  · rcases mem y hy with rfl | h
    exacts [Nat.lt_succ_self _, Bs.valid.below y h]
  · rcases mem y hy with rfl | h
    exacts [xo, Bs.valid.each y h]
  · have old := Bs.valid.names
    have ap := Bs.apart
    simp only [slots, List.flatMap_append, List.flatMap_cons, List.pairwise_append, List.mem_append] at old ap ⊢
    refine ⟨old.1, ⟨old.2.1.1, ⟨?_, old.2.1.2.1, fun a ha b hb => ?_⟩, fun a ha b hb => ?_⟩, fun a ha b hb => ?_⟩
    · refine List.pairwise_map.mpr (List.nodup_range.imp_of_mem fun {i i'} hi hi' ne => ?_)
      have hi : i < r.n := List.mem_range.mp hi
      have hi' : i' < r.n := List.mem_range.mp hi'
      refine ⟨fun c => apart i hi i' hi' ne 0 (Or.inl rfl) ?_, fun c => apart i hi i' hi' ne 1 (Or.inr ⟨c.1, rfl⟩) ?_⟩
      · have c1 : P.era len = P.ix l := c.1
        simpa [filed, Mined.slot, x, Req.form, c1] using c.2
      · have c0 : P.pb l = true := c.1
        have c1 : P.era len = P.ix l + 1 := c.2.1
        simpa [filed, Mined.slot, x, Req.form, c1, c0] using c.2.2
    · obtain ⟨i, -, rfl⟩ := List.mem_map.mp ha
      exact passes_of fun c => ap b (Or.inr hb) _ ha _ c (filed_names xo i)
    · rcases hb with hb | hb
      · obtain ⟨y, hy, j, -, rfl⟩ := mem_slots.mp ha
        exact passes_of (ap _ (Or.inl ha) b hb _ (filed_names (Bs.valid.each y (by simp [hy])) j))
      · exact old.2.1.2.2 a ha b hb
    · rcases hb with hb | hb | hb
      · exact old.2.2 a ha b (Or.inl hb)
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
        have hi : i < r.n := List.mem_range.mp hi
        obtain ⟨y, hy, j, hj, rfl⟩ := mem_slots.mp ha
        refine ⟨fun c => new i hi 0 (Or.inl rfl) (mem_F.mpr ⟨y, hy, j, hj, c.1, c.2⟩),
          fun c => new i hi 1 (Or.inr ⟨c.1, rfl⟩) (mem_F.mpr ⟨y, hy, j, hj, c.2.1, c.2.2.trans ?_⟩)⟩
        have c0 : P.pb l = true := c.1
        simp [Mined.slot, x, Req.form, c0]
      · exact old.2.2 a ha b (Or.inr hb)
  · by_cases c : t = len
    · exact c ▸ Bs.room
    · have := Bs.valid.room t
      have c' : ¬ x.t = t := fun e => c e.symm
      simpa [load, c'] using this
theorem pick_spec {C C1 : List P.Cl} (nc : NC P C) (s1 : TapeTheorems.NoColl (fun c => P.bits (P.h c)) C1) (seq : ℕ → ℕ → P.K)
    (n N e : ℕ) (p : Bool) (A0 A1 : List ℕ) (hN : A0.length + A1.length + 2 * n ≤ N)
    (inj : ∀ i < n, ∀ t ≤ N, ∀ t' ≤ N, seq i t = seq i t' → t = t')
    (hw : P.dwide seq n N e ⊆ C) (hs : P.dshort seq n N e ⊆ C1) : ∀ m ≤ n, ∃ s, P.pick seq N e p A0 A1 m = some s ∧
      ∀ i < m, (P.dname (s i) e ∉ A0 ∧ ∀ j < i, P.dname (s j) e ≠ P.dname (s i) e) ∧
        (p = true → P.dname (s i) (e + 1) ∉ A1 ∧ ∀ j < i, P.dname (s j) (e + 1) ≠ P.dname (s i) (e + 1)) := by
  intro m
  induction m with
  | zero => intro _; exact ⟨_, rfl, by simp⟩
  | succ m ih =>
    intro hm
    obtain ⟨s, hs', sp⟩ := ih (by omega)
    have ij : ∀ f, f = e ∨ f = e + 1 → ∀ t ≤ N, ∀ t' ≤ N, P.dname (seq m t) f = P.dname (seq m t') f → t = t' := by
      intro f hf t ht t' ht' x
      have mm : ∀ t ≤ N, Call.dm (seq m t) f ∈ P.dwide seq n N e := fun t ht =>
        List.mem_flatMap.mpr ⟨m, List.mem_range.mpr hm, List.mem_flatMap.mpr ⟨t, List.mem_range.mpr (by omega), by
          rcases hf with rfl | rfl <;> simp⟩⟩
      exact inj m hm t ht t' ht' (Call.dm.inj (nc.full (hw (mm t ht)) (hw (mm t' ht')) (Call.nm.inj
        (s1 _ (hs (List.mem_map_of_mem (mm t ht))) _ (hs (List.mem_map_of_mem (mm t' ht'))) x)))).1
    obtain ⟨t, ht, g0, g1⟩ := counting (P.dname · e) (P.dname · (e + 1)) (seq m) N
      (A0 ++ (List.range m).map fun i => P.dname (s i) e) (A1 ++ (List.range m).map fun i => P.dname (s i) (e + 1))
      (by simp; omega) (ij e (Or.inl rfl)) (ij _ (Or.inr rfl))
    cases hf : (List.range (N + 1)).find? fun t => P.serves e p (A0 ++ (List.range m).map fun i => P.dname (s i) e)
        (A1 ++ (List.range m).map fun i => P.dname (s i) (e + 1)) (seq m t) with
    | none =>
      exact absurd (List.find?_eq_none.mp hf t (List.mem_range.mpr (by omega)))
        (by simp only [serves, decide_eq_true_eq, not_not]; exact ⟨g0, fun _ => g1⟩)
    | some u =>
      have gu := List.find?_some hf
      simp only [serves, decide_eq_true_eq, List.mem_append, List.mem_map, List.mem_range, not_or, not_exists, not_and] at gu
      refine ⟨Function.update s m (seq m u), by simp only [pick, hs', Option.bind_some, hf, Option.map_some], fun i hi => ?_⟩
      have lo : ∀ j < m, Function.update s m (seq m u) j = s j := fun j hj => Function.update_of_ne (by omega) _ _
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with c | rfl
      · rw [lo i c]
        exact ⟨⟨(sp i c).1.1, fun j hj => lo j (by omega) ▸ (sp i c).1.2 j hj⟩,
          fun hp => ⟨((sp i c).2 hp).1, fun j hj => lo j (by omega) ▸ ((sp i c).2 hp).2 j hj⟩⟩
      · rw [Function.update_self]
        exact ⟨⟨gu.1.1, fun j hj => lo j hj ▸ gu.1.2 j hj⟩, fun hp => ⟨(gu.2 hp).1, fun j hj => lo j hj ▸ (gu.2 hp).2 j hj⟩⟩

variable {V : View P} {ws : List P.Wit}
theorem ctx (cl : V.Clean) (hw : V.Wits ws) {C C1 : List P.Cl} (nc : NC P C) (x2 : ¬ X2 V ws C) (s1 : TapeTheorems.NoColl (fun c => P.bits (P.h c)) C1)
    (hC : V.all ws ⊆ C) (hC1 : V.short ⊆ C1) : ∃ es, Ctx V.len es C C1 ∧ chain es = V.ch ∧ (∀ e ∈ es, (e.x, e.q) ∈ V.items) ∧
      (∀ z ∈ V.lg, (z.2.plan (V.A z.1)).calls ⊆ C) ∧
      (∀ z ∈ V.lg, [Call.tx (z.2.sd (V.A z.1)), .nm (z.2.plan (V.A z.1)).B] ⊆ C1) ∧
      (∀ o ∈ V.named, o.wide ⊆ C) ∧ (∀ o ∈ V.named, o.short ⊆ C1) ∧ ∀ b < V.U, P.kcalls (V.A b).vk (V.A b).uw ⊆ C := by
  obtain ⟨es, a, b, c⟩ := View.entries _ hw
  have e : chain es = V.ch := by rw [View.ch, ← a, List.map_map]; rfl
  have it : ∀ e ∈ es, (e.x, e.q) ∈ V.items := fun e he => a ▸ List.mem_map_of_mem (f := fun e : En P => (e.x, e.q)) he
  simp only [View.all, View.wide, View.short, List.append_subset] at hC hC1
  have fm : ∀ {α : Type} {l : List α} {f : α → List P.Cl} {D : List P.Cl}, l.flatMap f ⊆ D → ∀ x ∈ l, f x ⊆ D :=
    fun h x hx _ hc => h (List.mem_flatMap.mpr ⟨x, hx, hc⟩)
  refine ⟨es, ⟨e ▸ cl.valid, e ▸ cl.tr, e ▸ c, fun x hx => cl.tie _ (it x hx), nc, fun y hy j hj o a i v hc l => ?_, s1, fun x hx => ?_, fun x hx => ?_,
    fun x hx => fm hC1.1.1 _ (it x hx)⟩, e, it, fm hC.1.1.1.2, fm hC1.1.2, fm hC.1.2, fm hC1.2,
    fun b hb => fm hC.1.1.2 b (List.mem_range.mpr hb)⟩
  · have yz : (y.x, y.w) ∈ V.ch.zip ws := by
      rw [View.ch, ← b]; exact List.mem_map_of_mem (f := fun e : En P => (e.x, e.w)) hy
    obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp ((List.find?_isSome (xs := makers V ws)
      (p := fun m => decide (P.cut (P.h m) = y.out j))).mpr ⟨_, List.mem_flatMap.mpr ⟨_, yz,
        List.mem_map_of_mem (List.mem_range.mpr hj)⟩, decide_eq_true rfl⟩)
    exact (by_contra fun ne => x2 ⟨_, _, _, _, fm hC.2 _ yz (List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨j, List.mem_range.mpr hj, by simp [Wit.inCalls]⟩)), m, hm, ne⟩ : m = _).symm.trans
      (by_contra fun ne => x2 ⟨o, a, i, v, hc, m, l ▸ hm, ne⟩)
  · exact fm hC.2 (x.x, x.w) (by rw [View.ch, ← b]; exact List.mem_map_of_mem (f := fun e : En P => (e.x, e.w)) hx)
  · rw [e]; exact fm hC.1.1.1.1 x.x (e ▸ List.mem_map_of_mem hx)

/-- The main theorem on witnesses, first three events: Sup for any claims among the named openings. -/
theorem three (cl : V.Clean) (hw : V.Wits ws) {C C1 : List P.Cl} (nc : NC P C) (x2 : ¬ X2 V ws C) (s1 : TapeTheorems.NoColl (fun c => P.bits (P.h c)) C1)
    (hC : V.all ws ⊆ C) (hC1 : V.short ⊆ C1) :
    (∀ c ⊆ V.named, ¬ Sup V.ch c) ∧ ¬ Dbl V.ch V.named ∧ ¬ Dev V.A V.lg V.ch V.named := by
  obtain ⟨es, X, e, -, l1, l2, n1, n2, -⟩ := ctx cl hw nc x2 s1 hC hC1
  rw [← e]
  exact ⟨fun c hc => X.no_sup fun o ho _ h => n1 o (hc ho) (List.mem_append_left _ h), X.no_dbl n1 n2, X.no_dev l1 l2 n1 n2⟩

theorem thf (cl : V.Clean) (hw : V.Wits ws) {C C1 : List P.Cl} (nc : NC P C) (x2 : ¬ X2 V ws C) (s1 : TapeTheorems.NoColl (fun c => P.bits (P.h c)) C1)
    (hC : V.all ws ⊆ C) (hC1 : V.short ⊆ C1) (Rev : ℕ → Prop) :
    (Lost V.A V.lg V.ch → Miss V.A V.lg) ∧ (V.Thf Rev → V.Forge Rev) := by
  obtain ⟨es, X, e, it, l1, l2, n1, n2, kc⟩ := ctx cl hw nc x2 s1 hC hC1
  refine ⟨fun h => by_contra fun c => X.no_lost l1 l2 cl.approved c (e ▸ h), ?_⟩
  rintro ⟨b, hb, nr, o, ho, x, hx, i, h⟩
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (e ▸ hx : x ∈ chain es)
  exact ⟨b, hb, nr, o, ho, _, it y hy, i, h.2.1.1, X.thf_forge l1 l2 hy (n1 o ho) (n2 o ho) (kc b hb) h⟩

theorem frz (top : P.top < 2 ^ 256) (rg : ∀ o ∈ V.named, o.Rng) (cl : V.Clean) (hw : V.Wits ws) (J : Job P) {C C1 : List P.Cl} (nc : NC P C) (x2 : ¬ X2 V ws C)
    (s1 : TapeTheorems.NoColl (fun c => P.bits (P.h c)) C1) (hC : V.all ws ++ J.wide V ⊆ C) (hC1 : V.short ++ J.short V ⊆ C1)
    (Rev : ℕ → Prop) (h : J.Frz V Rev) : V.Forge Rev ∨ J.Repeat V := by
  by_contra c
  rw [not_or] at c
  rw [List.append_subset] at hC hC1
  obtain ⟨pm, no⟩ := h
  obtain ⟨-, -, -, -, -, -, n1, n2, -⟩ := ctx cl hw nc x2 s1 hC.1 hC1.1
  have un : ∀ i < J.r.n, ∀ z, J.r.ins i = some z → ∀ x ∈ V.ch, ∀ j, ¬ Shows x.f j ((V.A J.b).op z) :=
    fun i hi z hz x hx j sh => c.1 ((thf cl hw nc x2 s1 hC.1 hC1.1 Rev).2 ⟨J.b, pm.acct.1, pm.acct.2, _, pm.named i hi z hz,
      x, hx, j, rfl, sh, fun ⟨r', a, b, d, d'⟩ => pm.unlisted i hi z hz r' a x hx b j d d'⟩)
  obtain ⟨s, hs, sp⟩ := pick_spec nc s1 J.seq J.r.n (J.N V) (P.ix J.l) (P.pb J.l) _ _ le_rfl
    (fun i hi t ht t' ht' e => by_contra fun ne => c.2 ⟨i, hi, t, ht, t', ht', ne, e⟩) hC.2 hC1.2 J.r.n le_rfl
  have sp' : ∀ i < J.r.n, ∀ d, d = 0 ∨ (P.pb J.l = true ∧ d = 1) → P.dname (s i) (P.ix J.l + d) ∉ J.avoid V (P.ix J.l + d) ∧
      ∀ j < i, P.dname (s j) (P.ix J.l + d) ≠ P.dname (s i) (P.ix J.l + d) := by
    rintro i hi d (rfl | ⟨hp, rfl⟩)
    exacts [(sp i hi).1, (sp i hi).2 hp]
  have fr : Fresh V.ch (V.A J.b) J.r J.l s := by
    refine ⟨fun i hi hz d hd hm => (sp' i hi d hd).1 (List.mem_append_left _ (by simpa [Req.y, hz, dname] using hm)),
      fun i hi i' hi' ne hz d hd e => ?_⟩
    cases hz' : J.r.ins i' with
    | none =>
      simp only [Req.y, hz, hz', Option.elim] at e
      rcases lt_or_gt_of_ne ne with lt | lt
      exacts [(sp' i' hi' d hd).2 i lt e, (sp' i hi d hd).2 i' lt e.symm]
    | some z =>
      simp only [Req.y, hz, hz', Option.elim] at e
      exact (sp' i hi d hd).1 (List.mem_append_right _ (List.mem_filterMap.mpr ⟨i', List.mem_range.mpr hi', by
        rw [hz']; exact congrArg some e.symm⟩))
  obtain ⟨⟨w, w1, w2, w3⟩, t⟩ := witness_exists cl.valid pm.ready pm.eras un J.vk J.uw J.σ pm.key pm.signed s J.k J.ν J.wd
  refine no ⟨s, hs, ⟨w, w1, w2 top (View.filed_le cl) fun i hi z hz => rg _ (pm.named i hi z hz), w3⟩, t, fun bs => ⟨block_passes nc s1 cl.valid pm.ready fr bs
    (fun i hi z hz => ⟨n1 _ (pm.named i hi z hz), n2 _ (pm.named i hi z hz)⟩) un, ?_⟩⟩
  have := pre_append V.ch (J.B1 ++ ⟨V.len, J.form V s⟩ :: J.B2) pm.ready.since fun y hy => by
    simp only [List.mem_append, List.mem_cons] at hy
    rcases hy with h | rfl | h
    exacts [bs.height y (by simp [h]), rfl, bs.height y (by simp [h])]
  simp only [stmt, Job.next]
  rw [show (J.form V s).l = J.l from rfl, this]
theorem six {G : Fm P} (cl : V.Clean) (rg : V.Rng G) (hw : V.WitsR ws) (J : Job P) (Rev : ℕ → Prop)
    (nc : NC P (G.only (V.all ws ++ J.wide V))) (x2 : ¬ X2 V ws (G.only (V.all ws ++ J.wide V)))
    (s1 : TapeTheorems.NoColl (fun c => P.bits (P.h c)) (G.only (V.short ++ J.short V))) :
    (∀ c ⊆ V.named, ¬ Sup V.ch c) ∧ ¬ Dbl V.ch V.named ∧ ¬ Dev V.A V.lg V.ch V.named ∧
      (Lost V.A V.lg V.ch → Miss V.A V.lg) ∧ (V.Thf Rev → V.Forge Rev) ∧ (J.Frz V Rev → V.Forge Rev ∨ J.Repeat V) := by
  obtain ⟨i1, i2⟩ := Fm.all_in cl rg hw
  have u1 := G.sub_only i1 (List.subset_append_left _ (J.wide V))
  have u2 := G.sub_only i2 (List.subset_append_left _ (J.short V))
  obtain ⟨a, b, c⟩ := three cl hw.wits nc x2 s1 u1 u2
  obtain ⟨d, e⟩ := thf cl hw.wits nc x2 s1 u1 u2 Rev
  exact ⟨a, b, c, d, e, fun h => frz G.top rg.named cl hw.wits J nc x2 s1
    (G.sub_only (G.app i1 (Fm.job_in h.1).1) (List.Subset.refl _)) (G.sub_only (G.app i2 (Fm.job_in h.1).2) (List.Subset.refl _)) Rev h⟩
end FlatLedger.Par.Key
