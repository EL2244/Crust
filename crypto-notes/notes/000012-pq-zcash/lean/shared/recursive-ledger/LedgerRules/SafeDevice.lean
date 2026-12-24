import LedgerRules.SafeAuth
/-! The device against V: display = effects, ranges tile, one range lets value leave. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Safe
open LedgerRules.ChainCircuits List
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) {Hs : Hist}

def hOf (au : W) (x : Cell W) (i : Nat) : W := owOf (val o) au (x.blinds.getD i au)
def actKey (h : W) (a : Act W) : Key W := match a.vr with
  | some r => .virt (P.vt.a (val o) h r) | none => if a.sp then .spend a.nt else .out (a.nt.cm o) a.nt.v
def cellKs (au : W) (x : Cell W) : List (Key W) :=
  x.acts.zipIdx.map (fun y => actKey o P (hOf o au x y.2) y.1) ++ replicate (P.C - x.acts.length) .off
def cellFo (x : Cell W) : Option (W × U × U) := x.fee.map fun f => (kOf (val o) f.2.1 f.1, f.2.2.1, f.2.2.2)
def condC (x : Cond W) : List (Call W) := (DomainTagNumber.B, x.as) :: (DomainTagNumber.ao, [x.th, x.nt.cm o]) :: (linkC o P x.lk ++ noteC o x.nt)
variable {o P}
def actC (N : SC o P Hs) (h : W) (a : Act W) : List (Call W) := match a.vr with
  | some r => N.aC h r | none => (if a.sp then DomainTagNumber.as else DomainTagNumber.ao, [a.th, a.nt.cm o]) :: noteC o a.nt
def cellC (N : SC o P Hs) (au : W) (lo hi : U) (x : Cell W) : List (Call W) :=
  [(DomainTagNumber.al, [x.z, (val o).n2 lo hi]), (DomainTagNumber.B, x.as o P au)] ++ rkC o (alOf o P x.z lo hi) au x.blinds ++ linkC o P (x.link o P au lo hi) ++
  x.acts.zipIdx.flatMap (fun y => actC N (hOf o au x y.2) y.1) ++
  x.fee.toList.flatMap fun f => [feeC o (kOf (val o) f.2.1 f.1) f.2.2.1 f.2.2.2, (DomainTagNumber.k, [f.2.1, f.1])]
/-- the calls of one device run; au = the account's authority word -/
def devC (N : SC o P Hs) (au : W) (q : SReq W) : List (Call W) :=
  (if q.tau.isNone then [(DomainTagNumber.msg, [q.hd.m o P, (val o).n2 (.ofNat q.lo) (.ofNat q.hi)])] else []) ++ mC o q.hd ++
  q.cells.flatMap (cellC N (q.tau.getD au) (.ofNat q.lo) (.ofNat q.hi)) ++ q.conds.flatMap (condC o P)
def rng (q : SReq W) : List Nat := range' q.lo q.cells.length
variable (o P) in
/-- what the device checked: cells under handles of au, with slots ks -/
structure Dev (D : List (Call W)) (au : W) (q : SReq W) (ks : Cell W → List (Key W)) : Prop where
  msg : q.tau = none → (DomainTagNumber.msg, [q.hd.m o P, (val o).n2 (.ofNat q.lo) (.ofNat q.hi)]) ∈ D
  hd : mC o q.hd ⊆ D ∧ q.hd.short = true
  cell : ∀ i x, q.cells[i]? = some x → (∃ l : Lk W, q.hd.As[q.lo + i]? = some (l.cell (val o) P) ∧ COpn o P D l (ks x) (cellFo o x) ∧
      l.rk = rkOf (val o) P (alOf o P x.z (.ofNat q.lo) (.ofNat q.hi)) (x.blinds.map (owOf (val o) au)) ∧ l.x1 = x.x1) ∧
    rkC o (alOf o P x.z (.ofNat q.lo) (.ofNat q.hi)) au x.blinds ⊆ D ∧ (DomainTagNumber.al, [x.z, (val o).n2 (.ofNat q.lo) (.ofNat q.hi)]) ∈ D
  ins : q.acts true = insOf (q.cells.flatMap ks)
  outs : (q.acts false).map (svn o) = outsOf (q.cells.flatMap ks)
  len : (q.cells.flatMap (·.acts)).length = (q.acts true).length + (q.acts false).length + (virtOf (q.cells.flatMap ks)).length
  cond : ∀ x ∈ q.conds, q.hd.As[x.j]? = some (x.lk.cell (val o) P) ∧ x.lk.b = o.H DomainTagNumber.B x.as ∧ condC o P x ⊆ D ∧
    x.as[x.i]? = some (o.H DomainTagNumber.ao [x.th, x.nt.cm o]) ∧ (x.j < q.lo ∨ q.hi ≤ x.j)
  nd : (q.conds.map fun x => (x.j, x.i)).Nodup
  net : (0 < q.net o P → q.fee.isSome = true) ∧ (q.hd.coin ≠ 0 → q.net o P ≤ toInt q.hd.vbal)
  tmp : q.acts true ≠ [] → q.tau = none
theorem fm_cells {β} (f : Key W → Option β) (g : Act W → Option β) (h : f .off = none) (e : ∀ x a, f (actKey o P x a) = g a)
    (au) (l : List (Cell W)) : (l.flatMap (cellKs o P au)).filterMap f = (l.flatMap (·.acts)).filterMap g := by
  simp only [filterMap_flatMap, cellKs, filterMap_append, filterMap_map, Function.comp_def, e, filterMap_replicate_of_none h, append_nil]
  congr 1; funext x; conv => rhs; rw [← zipIdx_map_fst 0 x.acts, filterMap_map]
  rfl

variable {P' : Par} {D : List (Call W)} (c : Cx o P D) {Au : Auth} {N : Slot o P Hs} {Sg : W × W → Prop} {z : WB W}
  {au au' : W} {q q' : SReq W} {ks ks' : Cell W → List (Key W)}
include c
theorem Cx.dev (c' : Cx o P' D) (d : Dev o P' D au q ks) : Dev o P D au q ks := by
  obtain ⟨v, rfl⟩ := c.par c'; exact ⟨d.1, d.2, d.3, d.4, d.5, d.6, d.7, d.8, d.9, d.10⟩
theorem Cx.cellO {lo hi} {x : Cell W} (h : cellC N.sc au lo hi x ⊆ D) (v : ∀ a ∈ x.acts, a.vr.isNone = true ∨ P.vt.on = true) :
    COpn o P D (x.link o P au lo hi) (cellKs o P au x) (cellFo o x) := by
  simp only [cellC, append_subset, cons_subset] at h
  obtain ⟨⟨⟨⟨⟨_, hB, _⟩, _⟩, hl⟩, ha⟩, hf⟩ := h
  let L : List (W × Key W) := x.acts.zipIdx.map (fun y => (y.1.a o P (hOf o au x y.2), actKey o P (hOf o au x y.2) y.1)) ++
    replicate (P.C - x.acts.length) (zero o, .off)
  have e : L.map (·.1) = x.acts.zipIdx.map (fun y => y.1.a o P (hOf o au x y.2)) ++ replicate (P.C - x.acts.length) (zero o) := by simp [L]
  refine ⟨hl, L, _, by rw [e]; exact hB, by rw [e]; rfl, by simp [cellKs, L], fun y m => ?_, ?_⟩
  · rcases mem_append.1 m with m | m
    · obtain ⟨⟨a, i⟩, ma, rfl⟩ := mem_map.1 m
      have s : actC N.sc (hOf o au x i) a ⊆ D := fun _ y => ha (mem_flatMap.2 ⟨_, ma, y⟩)
      have v := v a (mem_of_getElem? (mem_zipIdx_iff_getElem?.1 ma))
      simp only [actC, actKey, Act.a, ChainCircuits.desc, u_on c.ok.on, c.ok.on] at s v ⊢
      cases r : a.vr <;> simp only [r] at s v ⊢
      · cases t : a.sp <;> simp only [t, cons_subset] at s
        · exact ⟨⟨_, s.1, rfl⟩, _, _, s.2 (.head _), rfl⟩
        · exact ⟨⟨_, s.1, rfl⟩, s.2⟩
      · exact ⟨(N.va (v.resolve_left nofun) _ _).mono s, rfl⟩
    · cases eq_of_mem_replicate m; rfl
  · unfold cellFo; cases q : x.fee with
    | none => rfl
    | some f => exact ⟨hf (by simp [q]), rfl⟩
theorem Cx.sign {chk sd Dp ss} (h : sign o P Au chk sd q = some (Dp, ss)) (k : devC N.sc (Au.au o sd) q ⊆ D) :
    Dp = q.display o P ∧ (∀ y ∈ ss, q.tau = none ∧ y = (Au.au o sd, q.msg o P)) ∧
    Dev o P D (q.tau.getD (Au.au o sd)) q (cellKs o P (q.tau.getD (Au.au o sd))) := by
  unfold ChainCircuits.sign at h; split at h
  case isFalse => cases h
  rename_i t
  cases h
  simp only [SReq.cks, c.ok.on, all_cons, all_nil, Bool.false_or, Bool.and_eq_true, all_eq_true, beq_iff_eq,
    Bool.not_eq_true', Bool.or_eq_true, decide_eq_true_eq, ChainCircuits.desc, u_on c.ok.on] at t
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, _⟩ := t
  simp only [devC, append_subset] at k
  have i1 := (fm_cells (o := o) (P := P) (fun | .spend n => some n | _ => none) (fun a => if a.vr.isNone && a.sp == true then some a.nt else none) rfl
    (fun x a => by unfold actKey; cases a.vr <;> cases a.sp <;> rfl) (q.tau.getD (Au.au o sd)) q.cells).symm
  have i2 := (fm_cells (o := o) (P := P) (fun | .out c v => some (c, v.toNat) | _ => none)
    (fun a => if a.vr.isNone && a.sp == false then some (svn o a.nt) else none) rfl
    (fun x a => by unfold actKey; cases a.vr <;> cases a.sp <;> rfl) (q.tau.getD (Au.au o sd)) q.cells).symm
  have fm : ∀ {β} (p : Act W → Bool) (f : Act W → β) (l : List (Act W)), (l.filter p).map f = l.filterMap fun a => if p a then some (f a) else none :=
    fun p f l => by rw [← filterMap_eq_filter, map_filterMap]; congr 1; funext a; cases e : p a <;> simp [Option.guard, e]
  have j1 : q.acts true = insOf _ := (fm ..).trans i1
  have j2 : (q.acts false).map (svn o) = outsOf _ := (map_map.trans (fm ..)).trans i2
  refine ⟨rfl, fun y m => by cases e : q.tau <;> simp_all, fun e => k.1.1.1 (by simp [e]), ⟨k.1.1.2, t2⟩, fun i x e => ?_, j1, j2, ?_,
    fun x m => ⟨(t6 x m).1.1, (t6 x m).1.2, fun _ y => k.2 (mem_flatMap.2 ⟨x, m, y⟩), (t6 x m).2, t7.1 x m⟩, t7.2,
    ⟨fun p => t4.1.resolve_right (by omega), t4.2.resolve_left⟩, fun n => ?_⟩
  · have m := mem_of_getElem? e
    have s : cellC N.sc _ _ _ x ⊆ D := fun _ y => k.1.2 (mem_flatMap.2 ⟨x, m, y⟩)
    exact ⟨⟨_, t1 (x, i) (mem_zipIdx_iff_getElem?.2 e), c.cellO s fun a ma => t5.1.imp_left fun p => all_eq_true.1 (all_eq_true.1 p x m) a ma, rfl, rfl⟩,
      fun _ y => s (by simp only [cellC, mem_append]; exact .inl (.inl (.inl (.inr y)))), s (.head _)⟩
  · rw [← length_map (as := q.acts false) (svn o), j1, j2]
    generalize q.cells = l
    induction l with
    | nil => rfl
    | cons x l ih =>
      have := cnt (fun y : Act W × Nat => actKey o P (hOf o (q.tau.getD (Au.au o sd)) x y.2) y.1)
        (fun a => by unfold actKey; split; nofun; split <;> nofun) x.acts.zipIdx
      simp only [insOf, outsOf, virtOf, flatMap_cons, filterMap_append, length_append, cellKs, length_zipIdx,
        filterMap_replicate, length_nil] at this ih ⊢
      omega
  · refine Option.isNone_iff_eq_none.1 (t3.resolve_right fun g => n (map_eq_nil_iff.2 (filter_eq_nil_iff.2 fun a m => ?_)))
    obtain ⟨x, mx, ma⟩ := mem_flatMap.1 m
    simp [(g x mx a ma).2]
omit c in
theorem mem_rng {k} : k ∈ rng q ↔ ∃ i x, q.cells[i]? = some x ∧ k = q.lo + i := by
  simp only [rng, mem_range'_1]
  exact ⟨fun h => ⟨k - q.lo, _, getElem?_eq_getElem (by omega), by omega⟩,
    fun ⟨i, x, a, b⟩ => by have := (List.getElem?_eq_some_iff.1 a).1; omega⟩
omit c in
theorem Dev.hi (d : Dev o P D au q ks) (n : q.cells ≠ []) : q.hi ≤ q.hd.As.length := by
  have := length_pos_iff.2 n
  obtain ⟨⟨_, a, _⟩, _⟩ := d.cell (q.cells.length - 1) _ (getElem?_eq_getElem (by omega))
  have := (List.getElem?_eq_some_iff.1 a).1
  unfold SReq.hi; omega
theorem Cx.dev_hd (h : BOk Au N Sg D z) (d : Dev o P D au q ks) (e : q.hd.m o P = z.b.m o P) : q.hd = z.b.toHd :=
  c.hd d.hd.1 (mC_sub h.hd) d.hd.2 h.short e
/-- the message that S names is a press on this body whose range holds the cell -/
theorem Cx.press_range (h : BOk Au N Sg D z) (d : Dev o P D au q ks) {k} (hk : k < z.c) (t : q.tau = none)
    (e : q.msg o P = (z.sw k).msg (val o) P (z.b.spub o P k)) : q.hd = z.b.toHd ∧ k ∈ rng q := by
  obtain ⟨v, cs, _⟩ := h.s k hk
  simp only [SReq.msg, SWit.msg, msgOf, u_on c.ok.on] at e
  obtain ⟨m, r⟩ := c.two (d.msg t) (cs (by simp [callsS])) e
  have hd := c.dev_hd h d m
  obtain ⟨a, b⟩ := c.num.n2 r
  have r := v.rng
  have s := (c.cells h).2
  rw [← a, ← b, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt] at r
  simp only [Hd.spub, UInt64.toNat_ofNat'] at r
  have n : q.cells ≠ [] := fun n => by simp only [SReq.hi, n, length_nil, Nat.add_zero] at r; omega
  have := d.hi n
  simp only [hd, SReq.hi, WB.c] at this r s hk
  exact ⟨hd, mem_range'_1.2 (by omega)⟩
theorem Cx.press_cell (h : BOk Au N Sg D z) (d : Dev o P D au q ks) (hd : q.hd = z.b.toHd) {i x} (e : q.cells[i]? = some x) :
    q.lo + i < z.c ∧ ks x = z.ks o P (q.lo + i) ∧ cellFo o x = z.fo (q.lo + i) ∧ (z.vw (q.lo + i)).x1 = x.x1 ∧
    rkOf (val o) P (alOf o P x.z (.ofNat q.lo) (.ofNat q.hi)) (x.blinds.map (owOf (val o) au)) = (z.lk o P (q.lo + i)).rk := by
  obtain ⟨⟨l, a, p, r, w⟩, _⟩ := d.cell i x e
  rw [hd] at a
  have lt : q.lo + i < z.c := (List.getElem?_eq_some_iff.1 a).1
  obtain ⟨b, f⟩ := c.bodyO h lt
  obtain ⟨rfl, u, v⟩ := c.copn p b (by rw [← f, WB.A, getD_eq_getElem?_getD, a]; rfl)
  exact ⟨lt, u, v, w, r.symm⟩
/-- a press whose range holds a spend of key K was made under K's authority word -/
theorem Cx.press_owner (h : BOk Au N Sg D z) (d : Dev o P D au q ks) (hd : q.hd = z.b.toHd) {k a} {K : PK W} (r : k ∈ rng q)
    (m : a ∈ z.cell o P k) (s : a.p.sp = true) (kc : keyC o K ⊆ D) (pk : (a.note o P).pk = K.pk o P) : au = K.au := by
  obtain ⟨i, x, e, rfl⟩ := mem_rng.1 r
  obtain ⟨lt, _, _, _, l⟩ := c.press_cell h d hd e
  exact c.handle h lt m s kc pk (d.cell i x e).2.1 l
/-- a virtual slot that the device opened is in use and virtual, with that descriptor, on the handle H_ow(au, bl) -/
theorem Cx.press_virt (h : BOk Au N Sg D z) (d : Dev o P D au q ks) (hd : q.hd = z.b.toHd) {i x y} {j : Nat} (e : q.cells[i]? = some x)
    (t : (ks x)[j]? = some (.virt y)) : ∃ a ∈ z.cell o P (q.lo + i), a.isV o P = true ∧ P.vt.a (val o) a.p.o a.p.row = y ∧
      a.p.o = hOf o au x j := by
  obtain ⟨lt, u, _, _, l⟩ := c.press_cell h d hd e
  have os := (c.rk ((d.cell i x e).2.1 (.head _)) ((h.v _ lt).2.2.1 (by simp [callsV])) l).2
  rw [u, WB.ks, getElem?_map] at t
  obtain ⟨p, ep, t⟩ := Option.map_eq_some_iff.1 t
  have := congrArg (·[j]?) os
  simp only [getElem?_map, (getElem?_zip_eq_some.1 ep).2, Option.map_some] at this
  obtain ⟨b, eb, hb⟩ := Option.map_eq_some_iff.1 this
  unfold AP.key at t
  split at t; split at t; cases t; split at t
  · next on _ v => exact ⟨_, mem_filterMap.2 ⟨p, mem_of_getElem? ep, by simp only [on, ite_true]⟩, v, Key.virt.inj t,
      by simp [hOf, getD_eq_getElem?_getD, eb, hb]⟩
  all_goals cases t
/-- two presses on one body have equal or disjoint ranges -/
theorem Cx.ranges (h : BOk Au N Sg D z) (d : Dev o P D au q ks) (d' : Dev o P D au' q' ks') (hd : q.hd = z.b.toHd)
    (hd' : q'.hd = z.b.toHd) {k} (r : k ∈ rng q) (r' : k ∈ rng q') : rng q = rng q' := by
  obtain ⟨i, x, e, a⟩ := mem_rng.1 r
  obtain ⟨i', x', e', a'⟩ := mem_rng.1 r'
  have l := (c.press_cell h d hd e).2.2.2.2.trans (by rw [← a, a', ← (c.press_cell h d' hd' e').2.2.2.2])
  have al := (c.rk ((d.cell _ _ e).2.1 (.head _)) ((d'.cell _ _ e').2.1 (.head _)) l).1
  simp only [alOf, u_on c.ok.on] at al
  obtain ⟨lo, hi⟩ := c.num.n2 (c.two (d.cell _ _ e).2.2 (d'.cell _ _ e').2.2 al).2
  have b := d.hi (ne_nil_of_mem (mem_of_getElem? e)); have b' := d'.hi (ne_nil_of_mem (mem_of_getElem? e'))
  have s := (c.cells h).2
  have lo := congrArg UInt64.toNat lo; have hi := congrArg UInt64.toNat hi
  simp only [hd, hd', SReq.hi, WB.c, UInt64.toNat_ofNat'] at b b' s lo hi
  rw [rng, rng, show q.lo = q'.lo by omega, show q.cells.length = q'.cells.length by omega]

omit c in
variable (o P) in
/-- display = effects, on the cells of the range -/
structure Shown (z : WB W) (q : SReq W) : Prop where
  sub : ∀ k ∈ rng q, k < z.c
  ins : q.acts true = insOf ((rng q).flatMap (z.ks o P))
  outs : (q.acts false).map (svn o) = outsOf ((rng q).flatMap (z.ks o P))
  inz : q.acts true <+~ (z.mv o P).ins
  conds : (q.acts false ++ q.conds.map (·.nt)).map (svn o) <+~ (z.mv o P).outs
  rest : (z.mv o P).ins.length + (z.mv o P).outs.length + (q.cells.flatMap (·.acts)).length ≤
    z.b.n.toNat + (q.acts true).length + (q.acts false).length
  chg : ∀ n, q.chg o P = some n → z.b.fee.toNat ≤ (q.display o P).cap ∧ z.b.fee ≤ n.v ∧
    (z.mv o P).chg = [svn o (atFee n z.b.fee.toNat)] ∧
    cmC o (kOf (val o) n.rcm n.pk) n.psi (atFee n z.b.fee.toNat).v = cmC o (z.chg o P).k (z.chg o P).psi (z.chg o P).v
  last : (q.chg o P).isSome = true ↔ z.c - 1 ∈ rng q
  pay : 0 < q.net o P → z.c - 1 ∈ rng q      -- ranges tile: value leaves through one range only
  win : ∀ x ∈ q.cells, z.b.x ≤ x.x1
theorem Cx.shown (h : BOk Au N Sg D z) (d : Dev o P D au q ks) (hd : q.hd = z.b.toHd) : Shown o P z q := by
  have sub : ∀ k ∈ rng q, k < z.c := fun k r => by
    obtain ⟨i, x, e, rfl⟩ := mem_rng.1 r; exact (c.press_cell h d hd e).1
  have all : q.cells.flatMap ks = (rng q).flatMap (z.ks o P) := flat_idx fun i x e => (c.press_cell h d hd e).2.1
  have sp : (rng q).flatMap (z.ks o P) <+~ (range z.c).flatMap (z.ks o P) :=
    subperm_flatMap _ (subperm_of_subset nodup_range' fun j m => mem_range.2 (sub j m))
  have fee : ∀ f, q.fee = some f → q.hi - 1 = z.c - 1 ∧ z.c - 1 ∈ rng q ∧ kOf (val o) f.2.1 f.1 = (z.vw (z.c - 1)).kF ∧
      f.2.2.1 = (z.vw (z.c - 1)).w ∧ f.2.2.2 = (z.vw (z.c - 1)).cap := fun f ef => by
    obtain ⟨x, ex, fx⟩ := Option.bind_eq_some_iff.1 ef
    rw [getLast?_eq_getElem?] at ex
    have ln := (List.getElem?_eq_some_iff.1 ex).1
    have fo := (c.press_cell h d hd ex).2.2.1
    simp only [cellFo, fx, Option.map_some, WB.fo] at fo
    split at fo
    · have l1 : q.lo + (q.cells.length - 1) = z.c - 1 := by omega
      rw [l1] at fo
      exact ⟨by unfold SReq.hi; omega, mem_rng.2 ⟨_, x, ex, l1.symm⟩, by simpa using fo⟩
    · cases fo
  have lst : q.fee.isSome = true → z.c - 1 ∈ rng q := fun g => let ⟨f, e⟩ := Option.isSome_iff_exists.1 g; (fee f e).2.1
  refine ⟨sub, all ▸ d.ins, all ▸ d.outs, by rw [d.ins, all, mv_ins]; exact subperm_fm _ sp, ?_, ?_, fun n e => ?_,
    ⟨fun g => lst (by simpa [SReq.chg] using g), fun r => ?_⟩, fun p => lst (d.net.1 p), fun x m => ?_⟩
  · have p : range z.c ~ rng q ++ (range z.c).filter (· ∉ rng q) :=
      (perm_ext_iff_of_nodup (l₂ := rng q ++ _) nodup_range (nodup_append.2 ⟨(nodup_range' : (rng q).Nodup), nodup_range.filter _,
        fun a (x : a ∈ rng q) b y e => by subst e; simp [x] at y⟩)).2 fun k => by
          by_cases r : k ∈ rng q <;> simp [r, sub k]
    rw [c.mv_outs h, outsOf, ((p.flatMap_right _).filterMap _).subperm_left, flatMap_append, filterMap_append, map_append, d.outs, all,
      outsOf, subperm_append_left, map_map]
    have := subperm_fm (fun | .out c v => some (c, v.toNat) | _ => none) (pick (z.ks o P) ((range z.c).filter (· ∉ rng q)) q.conds
      (·.j) (·.i) (fun x => .out (x.nt.cm o) x.nt.v) d.nd fun x m => by
        obtain ⟨a, b, s, e, r⟩ := d.cond x m
        rw [hd] at a
        have lt : x.j < z.c := (List.getElem?_eq_some_iff.1 a).1
        simp only [condC, cons_subset, append_subset] at s
        obtain ⟨u, f⟩ := c.bodyO h lt
        exact ⟨by simp only [rng, SReq.hi, mem_filter, mem_range, mem_range'_1, decide_eq_true_eq] at *; omega,
          c.cond u s.2.2.1 s.1 b (by rw [← f, WB.A, getD_eq_getElem?_getD, a]; rfl) e ⟨⟨_, s.2.1, rfl⟩, _, _, s.2.2.2 (.head _), rfl⟩⟩)
    rw [filterMap_map] at this; rw [← filterMap_eq_map']; exact this
  · have : (virtOf _).length ≤ (virtOf _).length := (subperm_fm _ sp).length_le
    have := c.count h
    rw [d.len, all]; omega
  · obtain ⟨f, ef, rfl⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨l2, _, f1, f2, f3⟩ := fee f ef
    obtain ⟨a, _, b1, b2, _⟩ := h.chg c
    have sb := (UInt64.toNat_sub_of_le _ _ (UInt64.le_trans b1 b2)).symm
    refine ⟨?_, f2 ▸ UInt64.le_trans b1 b2, ?_, ?_⟩
    · simp only [SReq.display, ef, Option.map_some, Option.getD_some, f3]; exact UInt64.le_iff_toNat_le.1 b1
    · simp only [WB.mv, a, svn, atFee, Note.cm, f1, f2, u_on c.ok.on, l2, hd, sb, UInt64.ofNat_toNat]; rfl
    · simp only [atFee, f1, f2, u_on c.ok.on, l2, hd, sb, UInt64.ofNat_toNat]; rfl
  · obtain ⟨i, x, e, a⟩ := mem_rng.1 r
    have fo := (c.press_cell h d hd e).2.2.1
    have p := (c.cells h).1
    have ln := (List.getElem?_eq_some_iff.1 e).1
    have hi := d.hi (ne_nil_of_mem (mem_of_getElem? e))
    simp only [hd, SReq.hi] at hi
    simp only [WB.fo, show q.lo + i + 1 = z.c by omega, ite_true] at fo
    obtain ⟨f, ef, _⟩ := Option.map_eq_some_iff.1 fo
    rw [show i = q.cells.length - 1 by unfold WB.c at a p; omega, ← getLast?_eq_getElem?] at e
    simp [SReq.chg, SReq.fee, e, ef]
  · obtain ⟨i, e⟩ := getElem?_of_mem m
    obtain ⟨lt, _, _, l, _⟩ := c.press_cell h d hd e
    obtain ⟨v, _, _, ex⟩ := h.v _ lt
    rw [← l, ← ex]; exact v.win
omit c in
/-- a display with nothing unopened is the whole transaction -/
theorem Shown.complete (s : Shown o P z q) (hd : q.hd = z.b.toHd) (r : (q.display o P).rest = 0) :
    q.acts true ~ (z.mv o P).ins ∧ (q.acts false ++ q.conds.map (·.nt)).map (svn o) ~ (z.mv o P).outs ∧
    (q.chg o P).isSome = true := by
  have n := s.rest; have a := s.inz.length_le; have b := s.conds.length_le
  simp only [SReq.display, hd] at r
  have e : ((q.acts false ++ q.conds.map (·.nt)).map (svn o)).length = (q.acts false).length + q.conds.length := by simp
  exact ⟨s.inz.perm_of_length_le (by omega), s.conds.perm_of_length_le (by omega), by split at r; assumption; omega⟩
omit c in
theorem Shown.spend (s : Shown o P z q) {k a} (r : k ∈ rng q) (m : a ∈ z.cell o P k) (t : a.p.sp = true) : a.note o P ∈ q.acts true := by
  rw [s.ins, ins_cells]; exact mem_map_of_mem (mem_filter.2 ⟨mem_flatMap.2 ⟨k, r, m⟩, t⟩)
/-- AUTHORITY, for any slots. A spend of a note of key K needs a signature of K.au on a message; every device run (under
    any parameters: Cx.dev) that signs it ran under K.au on this body, showed the note, and showed what its cells do. -/
theorem Cx.authority (h : BOk Au N Sg D z) {a} {K : PK W} (m : a ∈ z.sps o P) (kc : keyC o K ⊆ D)
    (pk : (a.note o P).pk = K.pk o P) : ∃ msg, Sg (K.au, msg) ∧ ∀ au q ks, Dev o P D au q ks → q.tau = none → q.msg o P = msg →
      au = K.au ∧ q.hd = z.b.toHd ∧ a.note o P ∈ q.acts true ∧ Shown o P z q := by
  obtain ⟨m, s⟩ := mem_filter.1 m
  obtain ⟨k, m, y⟩ := h.ap m
  refine ⟨_, c.owner h y.lt m s kc pk ▸ (h.s k y.lt).2.2, fun au q ks d t e => ?_⟩
  obtain ⟨hd, r⟩ := c.press_range h d y.lt t e
  exact ⟨c.press_owner h d hd r m s kc pk, hd, (c.shown h d hd).spend r m s, c.shown h d hd⟩
end LedgerRules.Safe
