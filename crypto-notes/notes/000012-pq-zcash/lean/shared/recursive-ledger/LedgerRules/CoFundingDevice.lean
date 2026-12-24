import LedgerRules.SafeDevice
import LedgerRules.CoFundingShares
/-! The SafeDevice statement for signF: the device's text without dNet's field and Shown.pay; DevF also keeps the words under B. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Safe
open LedgerRules.ChainCircuits List
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist}
variable (o P) in
/-- d is word i under B of cell j -/
def At (D : List (Call W)) (As : List W) (j i : Nat) (d : W) : Prop := ∃ (l : Lk W) (as : List W), As[j]? = some (l.cell (val o) P) ∧
  linkC o P l ⊆ D ∧ (DomainTagNumber.B, as) ∈ D ∧ l.b = o.H DomainTagNumber.B as ∧ as[i]? = some d
variable (o P) in
/-- what the device checked: cells under handles of au, with slots ks -/
structure DevF (D : List (Call W)) (au : W) (q : SReq W) (ks : Cell W → List (Key W)) : Prop where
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
  raw : q.cells ≠ [] ∧ (∀ f, q.fee = some f → (DomainTagNumber.k, [f.2.1, f.1]) ∈ D) ∧ ∀ (j i : Nat) x a, q.cells[j]? = some x → x.acts[i]? = some a → a.vr = none → a.sp = false →
    At o P D q.hd.As (q.lo + j) i (o.H DomainTagNumber.ao [a.th, a.nt.cm o]) ∧ (DomainTagNumber.ao, [a.th, a.nt.cm o]) ∈ D ∧ noteC o a.nt ⊆ D
  tmp : q.acts true ≠ [] → q.tau = none
variable {P' : Par} {D : List (Call W)} (c : Cx o P D) {Au : Auth} {N : Slot o P Hs} {Sg : W × W → Prop} {z : WB W}
  {au au' : W} {q q' : SReq W} {ks ks' : Cell W → List (Key W)}
include c
theorem Cx.devF (c' : Cx o P' D) (d : DevF o P' D au q ks) : DevF o P D au q ks := by
  obtain ⟨v, rfl⟩ := c.par c'; exact ⟨d.1, d.2, d.3, d.4, d.5, d.6, d.7, d.8, d.9, d.10⟩
theorem Cx.signF {chk sd Dp ss op tl ln} (h : ChainCircuits.signF o P Au chk sd ⟨q, op, tl, ln⟩ = some (Dp, ss)) (k : devC N.sc (Au.au o sd) q ⊆ D) :
    Dp = q.display o P ∧ (∀ y ∈ ss, q.tau = none ∧ y = (Au.au o sd, q.msg o P)) ∧
    DevF o P D (q.tau.getD (Au.au o sd)) q (cellKs o P (q.tau.getD (Au.au o sd))) := by
  unfold ChainCircuits.signF at h; split at h
  case isFalse => cases h
  rename_i t
  cases h
  replace t := (Bool.and_eq_true_iff.1 (all_append ▸ t)).1
  simp only [SReq.cks, filter_cons, filter_nil, bne_self_eq_false, Bool.false_and, Bool.and_false, Bool.false_eq_true, ite_false, bne_iff_ne, ne_eq, reduceCtorEq, not_false_eq_true, and_self, ite_true, c.ok.on, all_cons, all_nil, Bool.false_or, Bool.and_eq_true, all_eq_true, beq_iff_eq,
    Bool.not_eq_true', Bool.or_eq_true, decide_eq_true_eq, ChainCircuits.desc, u_on c.ok.on] at t
  obtain ⟨t1, t2, t3, t5, t6, t7, t8, _⟩ := t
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
    ⟨by simpa using t8.1, fun f e => ?_, fun j i x a e ea v s => ?_⟩, fun n => ?_⟩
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
  · obtain ⟨x, ex, fx⟩ := Option.bind_eq_some_iff.1 e
    exact k.1.2 (mem_flatMap.2 ⟨x, mem_of_getLast? ex, by simp [cellC, fx]⟩)
  · have u : cellC N.sc _ _ _ x ⊆ D := fun _ y => k.1.2 (mem_flatMap.2 ⟨x, mem_of_getElem? e, y⟩)
    simp only [cellC, append_subset, cons_subset] at u
    obtain ⟨⟨⟨⟨⟨_, hB, _⟩, _⟩, hl⟩, ha⟩, _⟩ := u
    have g : actC N.sc _ a ⊆ D := fun _ y => ha (mem_flatMap.2 ⟨(a, i), mem_zipIdx_iff_getElem?.2 ea, y⟩)
    simp only [actC, v, s, cons_subset] at g
    refine ⟨⟨_, _, t1 (x, j) (mem_zipIdx_iff_getElem?.2 e), hl, hB, rfl, ?_⟩, g⟩
    have lt := (List.getElem?_eq_some_iff.1 ea).1
    rw [Cell.as, append_assoc, getElem?_append_left (by simpa using lt), getElem?_map, getElem?_zipIdx, ea]
    simp only [Option.map_some, Act.a, v, s, ChainCircuits.desc, u_on c.ok.on, c.ok.on]; rfl
  · refine Option.isNone_iff_eq_none.1 (t3.resolve_right fun g => n (map_eq_nil_iff.2 (filter_eq_nil_iff.2 fun a m => ?_)))
    obtain ⟨x, mx, ma⟩ := mem_flatMap.1 m
    simp [(g x mx a ma).2]
omit c in
theorem DevF.hi (d : DevF o P D au q ks) (n : q.cells ≠ []) : q.hi ≤ q.hd.As.length := by
  have := length_pos_iff.2 n
  obtain ⟨⟨_, a, _⟩, _⟩ := d.cell (q.cells.length - 1) _ (getElem?_eq_getElem (by omega))
  have := (List.getElem?_eq_some_iff.1 a).1
  unfold SReq.hi; omega
theorem Cx.dev_hdF (h : BOk Au N Sg D z) (d : DevF o P D au q ks) (e : q.hd.m o P = z.b.m o P) : q.hd = z.b.toHd :=
  c.hd d.hd.1 (mC_sub h.hd) d.hd.2 h.short e
/-- the message that S names is a press on this body whose range holds the cell -/
theorem Cx.press_rangeF (h : BOk Au N Sg D z) (d : DevF o P D au q ks) {k} (hk : k < z.c) (t : q.tau = none)
    (e : q.msg o P = (z.sw k).msg (val o) P (z.b.spub o P k)) : q.hd = z.b.toHd ∧ k ∈ rng q := by
  obtain ⟨v, cs, _⟩ := h.s k hk
  simp only [SReq.msg, SWit.msg, msgOf, u_on c.ok.on] at e
  obtain ⟨m, r⟩ := c.two (d.msg t) (cs (by simp [callsS])) e
  have hd := c.dev_hdF h d m
  obtain ⟨a, b⟩ := c.num.n2 r
  have r := v.rng
  have s := (c.cells h).2
  rw [← a, ← b, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt] at r
  simp only [Hd.spub, UInt64.toNat_ofNat'] at r
  have n : q.cells ≠ [] := fun n => by simp only [SReq.hi, n, length_nil, Nat.add_zero] at r; omega
  have := d.hi n
  simp only [hd, SReq.hi, WB.c] at this r s hk
  exact ⟨hd, mem_range'_1.2 (by omega)⟩
theorem Cx.press_cellF (h : BOk Au N Sg D z) (d : DevF o P D au q ks) (hd : q.hd = z.b.toHd) {i x} (e : q.cells[i]? = some x) :
    q.lo + i < z.c ∧ ks x = z.ks o P (q.lo + i) ∧ cellFo o x = z.fo (q.lo + i) ∧ (z.vw (q.lo + i)).x1 = x.x1 ∧
    rkOf (val o) P (alOf o P x.z (.ofNat q.lo) (.ofNat q.hi)) (x.blinds.map (owOf (val o) au)) = (z.lk o P (q.lo + i)).rk := by
  obtain ⟨⟨l, a, p, r, w⟩, _⟩ := d.cell i x e
  rw [hd] at a
  have lt : q.lo + i < z.c := (List.getElem?_eq_some_iff.1 a).1
  obtain ⟨b, f⟩ := c.bodyO h lt
  obtain ⟨rfl, u, v⟩ := c.copn p b (by rw [← f, WB.A, getD_eq_getElem?_getD, a]; rfl)
  exact ⟨lt, u, v, w, r.symm⟩
/-- a press whose range holds a spend of key K was made under K's authority word -/
theorem Cx.press_ownerF (h : BOk Au N Sg D z) (d : DevF o P D au q ks) (hd : q.hd = z.b.toHd) {k a} {K : PK W} (r : k ∈ rng q)
    (m : a ∈ z.cell o P k) (s : a.p.sp = true) (kc : keyC o K ⊆ D) (pk : (a.note o P).pk = K.pk o P) : au = K.au := by
  obtain ⟨i, x, e, rfl⟩ := mem_rng.1 r
  obtain ⟨lt, _, _, _, l⟩ := c.press_cellF h d hd e
  exact c.handle h lt m s kc pk (d.cell i x e).2.1 l
/-- two presses on one body have equal or disjoint ranges -/
theorem Cx.rangesF (h : BOk Au N Sg D z) (d : DevF o P D au q ks) (d' : DevF o P D au' q' ks') (hd : q.hd = z.b.toHd)
    (hd' : q'.hd = z.b.toHd) {k} (r : k ∈ rng q) (r' : k ∈ rng q') : rng q = rng q' := by
  obtain ⟨i, x, e, a⟩ := mem_rng.1 r
  obtain ⟨i', x', e', a'⟩ := mem_rng.1 r'
  have l := (c.press_cellF h d hd e).2.2.2.2.trans (by rw [← a, a', ← (c.press_cellF h d' hd' e').2.2.2.2])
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
structure ShownF (z : WB W) (q : SReq W) : Prop where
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
  fo : ∀ f, q.fee = some f → z.fo (z.c - 1) = some (kOf (val o) f.2.1 f.1, f.2.2.1, f.2.2.2)
  win : ∀ x ∈ q.cells, z.b.x ≤ x.x1
theorem Cx.shownF (h : BOk Au N Sg D z) (d : DevF o P D au q ks) (hd : q.hd = z.b.toHd) : ShownF o P z q := by
  have sub : ∀ k ∈ rng q, k < z.c := fun k r => by
    obtain ⟨i, x, e, rfl⟩ := mem_rng.1 r; exact (c.press_cellF h d hd e).1
  have all : q.cells.flatMap ks = (rng q).flatMap (z.ks o P) := flat_idx fun i x e => (c.press_cellF h d hd e).2.1
  have sp : (rng q).flatMap (z.ks o P) <+~ (range z.c).flatMap (z.ks o P) :=
    subperm_flatMap _ (subperm_of_subset nodup_range' fun j m => mem_range.2 (sub j m))
  have fee : ∀ f, q.fee = some f → q.hi - 1 = z.c - 1 ∧ z.c - 1 ∈ rng q ∧ kOf (val o) f.2.1 f.1 = (z.vw (z.c - 1)).kF ∧
      f.2.2.1 = (z.vw (z.c - 1)).w ∧ f.2.2.2 = (z.vw (z.c - 1)).cap := fun f ef => by
    obtain ⟨x, ex, fx⟩ := Option.bind_eq_some_iff.1 ef
    rw [getLast?_eq_getElem?] at ex
    have ln := (List.getElem?_eq_some_iff.1 ex).1
    have fo := (c.press_cellF h d hd ex).2.2.1
    simp only [cellFo, fx, Option.map_some, WB.fo] at fo
    split at fo
    · have l1 : q.lo + (q.cells.length - 1) = z.c - 1 := by omega
      rw [l1] at fo
      exact ⟨by unfold SReq.hi; omega, mem_rng.2 ⟨_, x, ex, l1.symm⟩, by simpa using fo⟩
    · cases fo
  have lst : q.fee.isSome = true → z.c - 1 ∈ rng q := fun g => let ⟨f, e⟩ := Option.isSome_iff_exists.1 g; (fee f e).2.1
  refine ⟨sub, all ▸ d.ins, all ▸ d.outs, by rw [d.ins, all, mv_ins]; exact subperm_fm _ sp, ?_, ?_, fun n e => ?_,
    ⟨fun g => lst (by simpa [SReq.chg] using g), fun r => ?_⟩, fun f e => by
      obtain ⟨_, _, a, b, g⟩ := fee f e; simp only [WB.fo, Nat.sub_add_cancel (c.cells h).1, ite_true, a, b, g], fun x m => ?_⟩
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
    have fo := (c.press_cellF h d hd e).2.2.1
    have p := (c.cells h).1
    have ln := (List.getElem?_eq_some_iff.1 e).1
    have hi := d.hi (ne_nil_of_mem (mem_of_getElem? e))
    simp only [hd, SReq.hi] at hi
    simp only [WB.fo, show q.lo + i + 1 = z.c by omega, ite_true] at fo
    obtain ⟨f, ef, _⟩ := Option.map_eq_some_iff.1 fo
    rw [show i = q.cells.length - 1 by unfold WB.c at a p; omega, ← getLast?_eq_getElem?] at e
    simp [SReq.chg, SReq.fee, e, ef]
  · obtain ⟨i, e⟩ := getElem?_of_mem m
    obtain ⟨lt, _, _, l, _⟩ := c.press_cellF h d hd e
    obtain ⟨v, _, _, ex⟩ := h.v _ lt
    rw [← l, ← ex]; exact v.win
omit c in
/-- a display with nothing unopened is the whole transaction -/
theorem ShownF.complete (s : ShownF o P z q) (hd : q.hd = z.b.toHd) (r : (q.display o P).rest = 0) :
    q.acts true ~ (z.mv o P).ins ∧ (q.acts false ++ q.conds.map (·.nt)).map (svn o) ~ (z.mv o P).outs ∧
    (q.chg o P).isSome = true := by
  have n := s.rest; have a := s.inz.length_le; have b := s.conds.length_le
  simp only [SReq.display, hd] at r
  have e : ((q.acts false ++ q.conds.map (·.nt)).map (svn o)).length = (q.acts false).length + q.conds.length := by simp
  exact ⟨s.inz.perm_of_length_le (by omega), s.conds.perm_of_length_le (by omega), by split at r; assumption; omega⟩
omit c in
theorem ShownF.spend (s : ShownF o P z q) {k a} (r : k ∈ rng q) (m : a ∈ z.cell o P k) (t : a.p.sp = true) : a.note o P ∈ q.acts true := by
  rw [s.ins, ins_cells]; exact mem_map_of_mem (mem_filter.2 ⟨mem_flatMap.2 ⟨k, r, m⟩, t⟩)
/-- AUTHORITY, for any slots. A spend of a note of key K needs a signature of K.au on a message; every device run (under
    any parameters: Cx.devF) that signs it ran under K.au on this body, showed the note, and showed what its cells do. -/
theorem Cx.authorityF (h : BOk Au N Sg D z) {a} {K : PK W} (m : a ∈ z.sps o P) (kc : keyC o K ⊆ D)
    (pk : (a.note o P).pk = K.pk o P) : ∃ msg, Sg (K.au, msg) ∧ ∀ au q ks, DevF o P D au q ks → q.tau = none → q.msg o P = msg →
      au = K.au ∧ q.hd = z.b.toHd ∧ a.note o P ∈ q.acts true ∧ ShownF o P z q := by
  obtain ⟨m, s⟩ := mem_filter.1 m
  obtain ⟨k, m, y⟩ := h.ap m
  refine ⟨_, c.owner h y.lt m s kc pk ▸ (h.s k y.lt).2.2, fun au q ks d t e => ?_⟩
  obtain ⟨hd, r⟩ := c.press_rangeF h d y.lt t e
  exact ⟨c.press_ownerF h d hd r m s kc pk, hd, (c.shownF h d hd).spend r m s, c.shownF h d hd⟩
end LedgerRules.Safe
