import SigningProofs.RuleStatements
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Tactic.Abel
/-! The authority lemma and the reduction to the trial game (gameT). -/
set_option linter.unusedSectionVars false
namespace EitherOrderSigning
open LedgerRules LedgerRules.ChainCircuits LedgerRules.Safe List
variable {W : Type} [DecidableEq W] {E : Env W} {G : Cls W} {D : List (Call W)}

theorem hs_inj (nc : NC E.o.H (z E) D) {a b} (x : a ∈ D) (y : b ∈ D) (e : hs E a = hs E b) : a = b := nc.inj a x b y e
theorem ofNat_inj {a b : Nat} (x : a < 2 ^ 64) (y : b < 2 ^ 64) (e : UInt64.ofNat a = .ofNat b) : a = b := by
  have := congrArg UInt64.toNat e; simp only [UInt64.toNat_ofNat'] at this; omega
theorem word_inj (nc : NC E.o.H (z E) D) {p q : Open W} (a : p.rkC ∈ D) (b : p.aC E ∈ D) (c : q.rkC ∈ D) (d : q.aC E ∈ D)
    (e : p.word E = q.word E) : p.al = q.al ∧ p.os = q.os := by
  have := hs_inj nc b d e
  simp only [Open.aC, Prod.mk.injEq, cons.injEq, true_and] at this
  simpa [Open.rkC] using hs_inj nc a c this.1
theorem Open.sub {p : Open W} {au lo hi} (h : p.calls E G au lo hi ⊆ D) :
    p.rkC ∈ D ∧ p.aC E ∈ D ∧ alC E G p.z lo hi ∈ D ∧ ∀ b ∈ p.blinds, owC au b ∈ D := by
  simp only [Open.calls, cons_append, nil_append, cons_subset] at h
  exact ⟨h.1, h.2.1, h.2.2.1, fun b m => h.2.2.2 (mem_map_of_mem m)⟩
theorem on_au (nc : NC E.o.H (z E) D) {p : Open W} {au au' b} (h : ∀ b ∈ p.blinds, owC au b ∈ D) (a : owC au' b ∈ D)
    (m : hs E (owC au' b) ∈ p.on E au) : au = au' := by
  obtain ⟨c, mc, e⟩ := mem_map.1 m
  have := hs_inj nc (h c mc) a e
  simp only [owC, Prod.mk.injEq, cons.injEq] at this; exact this.2.1
theorem pw_inj (nc : NC E.o.H (z E) D) {k b k' b'} (x : pwC k b ⊆ D) (y : pwC k' b' ⊆ D) (e : pwOf E k b = pwOf E k' b') :
    k = k' := by
  simp only [pwC, cons_subset] at x y
  have := (nc.args x.1 y.1 e).2; simp only [cons.injEq] at this; exact this.1
theorem Lin.extract (S : Lin) {c x x' t v w} (r : S.f x - S.cY c (S.lift v) = S.rep w) (l : S.lift v = S.up (S.top t) + S.f x') :
    S.f (x - S.cX c (x' - S.low t)) - S.cY c t = S.rep w := by
  rw [← r, l, S.split]; simp only [map_sub, map_add, S.comm]; abel

section
variable (on : G.off = none')
include on
theorem u_on {α} (r) (d x : α) : u G r d x = x := by simp [u, on, none']
theorem ok_on (l) : ok G l = l.all (·.2) := by simp [ok, on, none']
theorem al_inj (num : NumInj E.o) (nc : NC E.o.H (z E) D) {c c' lo hi lo' hi'} (a : alC E G c lo hi ∈ D) (b : alC E G c' lo' hi' ∈ D)
    (e : hs E (alC E G c lo hi) = hs E (alC E G c' lo' hi')) (h : lo < 2 ^ 16 ∧ hi < 2 ^ 16) (h' : lo' < 2 ^ 16 ∧ hi' < 2 ^ 16) :
    lo = lo' ∧ hi = hi' := by
  have := hs_inj nc a b e
  simp only [alC, u_on on, Prod.mk.injEq, cons.injEq] at this
  have := num.n2 this.2.2.1
  exact ⟨ofNat_inj (by omega) (by omega) this.1, ofNat_inj (by omega) (by omega) this.2⟩
theorem ds_inj (num : NumInj E.o) (nc : NC E.o.H (z E) D) {p a m k p' a' m' k'} (x : dsC E G p a m k ∈ D) (y : dsC E G p' a' m' k' ∈ D)
    (e : hs E (dsC E G p a m k) = hs E (dsC E G p' a' m' k')) (h : k < 2 ^ 64) (h' : k' < 2 ^ 64) :
    p = p' ∧ a = a' ∧ (G.M = false → m = m') ∧ k = k' := by
  have := hs_inj nc x y e
  simp only [dsC, u_on on, Prod.mk.injEq, cons.injEq] at this
  exact ⟨this.2.2.2.2.1, this.2.1, fun q => by simpa [q] using this.2.2.1, ofNat_inj h h' (num.n this.2.2.2.1)⟩
theorem ak_inj (enc : ∀ h h', E.enc h = E.enc h' → h = h') (nc : NC E.o.H (z E) D) {k h k' h'} (x : akC E G k h ∈ D)
    (y : akC E G k' h' ∈ D) (e : hs E (akC E G k h) = hs E (akC E G k' h')) : k = k' ∧ h = h' := by
  have := hs_inj nc x y e
  simp only [akC, u_on on, Prod.mk.injEq, cons.injEq] at this
  exact ⟨Prod.ext this.2.1 this.2.2.1, enc _ _ this.2.2.2⟩
theorem mu_inj {K : List (KC E)} (nk : NK K) {k c n f k' c' n' f'} (x : muC E G k c n f ∈ K) (y : muC E G k' c' n' f' ∈ K)
    (e : muW E G k c n f = muW E G k' c' n' f') : k = k' ∧ c = c' ∧ n = n' ∧ f = f' := by
  simpa [muC, u_on on] using nk _ x _ y e
omit on in
theorem kd_inj {K : List (KC E)} (nk : NK K) {c n v v'} (x : .kd c n v ∈ K) (y : .kd c n v' ∈ K) (e : E.kd c n v = E.kd c n v') :
    v = v' := by simpa using nk _ x _ y ⟨rfl, rfl, e⟩

omit on in
structure LOk (E : Env W) (G : Cls W) (f : W) (vk : Nat → E.VK) (w : LWit E) : Prop where
  num : w.k < 2 ^ 16 ∧ w.lo < 2 ^ 16 ∧ w.hi < 2 ^ 16
  len : w.cur.os.length = G.C ∧ w.prev.os.length = G.C
  dep : ∀ n < G.T, (w.row n).path.length = G.d
  item : f = hs E (dsC E G w.Ap w.A w.m w.k)
  cell : w.A = w.cur.word E
  h : w.cur.os = w.cur.on E w.au
  al : w.cur.al = hs E (alC E G w.cur.z w.lo w.hi)
  rng : w.lo ≤ w.k ∧ w.k < w.hi
  au : w.au = hs E (auC E G w.th w.pr w.xw)
  th : w.th < 2 ^ 16 ∧ w.th ≤ G.T
  ring : ∀ n < G.T, E.lift (vk n) = E.up (w.row n).h + E.f (w.row n).x ∧ E.P (w.row n).x = true
  root : ∀ n ∈ w.real E G, climb E ((w.row n).pw E G) (w.row n).path = w.pr
  rise : ((w.real E G).map fun n => AppendTrees.idx (w.row n).path).Pairwise (· < ·)
  prev : w.k ≠ w.lo → w.Ap = w.prev.word E ∧ w.prev.al = hs E (alC E G w.prev.z w.lo w.hi) ∧
    w.prev.os.head? = some (hs E (owC w.au w.bl))
theorem L_iff {f vk w} : ok G (L E G f vk w) = true ↔ LOk E G f vk w := by
  simp only [ok_on on, L, all_cons, all_nil, Bool.and_eq_true, all_eq_true, mem_range, decide_eq_true_eq, beq_iff_eq,
    Bool.or_eq_true, and_true]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, h8⟩, d⟩, e⟩, g⟩, h1, h2, h3, h4, h5, h6, h7, h9, h10, h11, h12, h13, h14, h15, h16⟩
    exact ⟨⟨a, b, c⟩, ⟨d, e⟩, g, h1, h2, h3, h4, ⟨h5, h6⟩, h7, ⟨h8, h9⟩, fun n l => ⟨h10 n l, h11 n l⟩, h12, h13,
      fun n => ⟨h14.resolve_left n, h15.resolve_left n, h16.resolve_left n⟩⟩
  · intro h
    exact ⟨⟨⟨⟨⟨⟨⟨h.num.1, h.num.2.1⟩, h.num.2.2⟩, h.th.1⟩, h.len.1⟩, h.len.2⟩, h.dep⟩, h.item, h.cell, h.h, h.al, h.rng.1, h.rng.2, h.au,
      h.th.2, fun n l => (h.ring n l).1, fun n l => (h.ring n l).2, h.root, h.rise, (em _).imp_right fun n => (h.prev n).1,
      (em _).imp_right fun n => (h.prev n).2.1, (em _).imp_right fun n => (h.prev n).2.2⟩
theorem R_iff {ch f n v y} : ok G (R E G ch f n v y) = true ↔
    (∃ c, ch (muOf E G G.pid n v f) y.1 = some c ∧ E.f y.2 - E.cY c (E.lift v) = E.rep y.1) ∧ E.V y.2 = true := by
  simp [ok_on on, R, Option.any_eq_true]
theorem S_iff {ch f g e} : S E G ch f g e = true ↔ e.other = false ∧ LOk E G f e.vk e.l ∧ e.fR = g ∧
    ∀ n < G.T, e.vkR n = e.vk n ∧ ok G (R E G ch e.fR n (e.vkR n) (e.r n)) = true := by
  rw [← L_iff on]
  cases h : e.other <;> simp only [S, h, on, none', ok_on on, all_append, all_cons, all_nil, Bool.and_eq_true, all_eq_true, mem_range,
    beq_iff_eq, and_true, true_and, ite_true, ite_false, Bool.false_eq_true, Bool.true_eq_false, false_and, forall_and]
omit on in
structure DOk (E : Env W) (G : Cls W) (y : Pz E) : Prop where
  hi : y.hi < 2 ^ 16 ∧ y.hi = y.lo + y.cells.length
  more : y.more = true
  cell : ∀ k c, y.cells[k]? = some c → y.hd.As[y.lo + k]? = some (c.word E) ∧ c.al = hs E (alC E G c.z y.lo y.hi)
  h : ∃ c, y.cells[0]? = some c ∧ c.os = c.on E y.au
theorem logged_iff {y : Pz E} : y.logged E G = true ↔ DOk E G y := by
  simp only [Pz.logged, ok_on on, all_cons, all_nil, Bool.and_eq_true, all_eq_true, decide_eq_true_eq, beq_iff_eq, and_true]
  constructor
  · rintro ⟨⟨a, b⟩, c, d, e, f, g⟩
    refine ⟨⟨a, d⟩, c, fun k c h => ⟨e (c, k) (mem_zipIdx_iff_getElem?.2 h), f c (mem_of_getElem? h)⟩, ?_⟩
    cases q : y.cells <;> simp_all
  · rintro ⟨a, b, c, d, e, f⟩
    refine ⟨⟨a.1, ?_⟩, b, a.2, fun p m => (c _ _ (mem_zipIdx_iff_getElem?.1 m)).1,
      fun p m => let ⟨_, h⟩ := getElem?_of_mem m; (c _ _ h).2, ?_⟩ <;> cases q : y.cells <;> simp_all
theorem called_iff {y : Pz E} : y.called E G = true ↔ y.logged E G = true ∧ y.kd = E.kd y.pid y.n (y.vk E G) := by
  simp [Pz.called, ok_on on]
omit on in
theorem Pz.sub {y : Pz E} (h : y.calls E G ⊆ D) {k : Nat} {c} (e : y.cells[k]? = some c) : c.calls E G y.au y.lo y.hi ⊆ D :=
  fun _ m => h (.tail _ <| .tail _ (mem_flatMap.2 ⟨c, mem_of_getElem? e, m⟩))

variable {x : Run E} (cl : x.Clean E G D)
omit on in
theorem Run.subs (x : Run E) (G : Cls W) (D : List (Call W)) : (∀ j < x.c E, x.b.fC E G j ∈ x.calls E G ++ D ∧ (x.ev j).l.calls E G ⊆ x.calls E G ++ D) ∧
    (∀ y ∈ x.hist, y.calls E G ⊆ x.calls E G ++ D) ∧ (∀ a ∈ x.accts, a.calls E G ⊆ x.calls E G ++ D) ∧
    ∀ i ∈ x.shut, keyC E G i ∈ x.calls E G ++ D ∧ pwC (ak E G i) (E.uw i) ⊆ x.calls E G ++ D := by
  simp only [Run.calls, subset_def, mem_append, mem_flatMap, mem_range, mem_cons]
  exact ⟨fun j l => ⟨.inl (.inl (.inl (.inl ⟨j, l, .inl rfl⟩))), fun m => .inl (.inl (.inl (.inl ⟨j, l, .inr (.inr m)⟩)))⟩,
    fun y m _ q => .inl (.inl (.inl (.inr ⟨y, m, q⟩))), fun y m _ q => .inl (.inl (.inr ⟨y, m, q⟩)), fun i m => ⟨.inl (.inr ⟨i, m, .inl rfl⟩), fun q => .inl (.inr ⟨i, m, .inr q⟩)⟩⟩
omit on in
theorem LWit.sub {w : LWit E} (h : w.calls E G ⊆ D) : dsC E G w.Ap w.A w.m w.k ∈ D ∧ auC E G w.th w.pr w.xw ∈ D ∧ owC w.au w.bl ∈ D ∧
    w.cur.calls E G w.au w.lo w.hi ⊆ D ∧ w.prev.calls E G w.au w.lo w.hi ⊆ D ∧ ∀ n < G.T,
      akC E G (w.row n).kap (w.row n).h ∈ D ∧ climbC E.o TermJoins.pn ((w.row n).pw E G) (w.row n).path ⊆ D ∧
      pwC ((w.row n).ak E G) (w.row n).uw ⊆ D := by
  simp only [LWit.calls, append_subset, cons_subset] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2.1, h.1.1.1.2.2.1, h.1.1.2, h.1.2,
    fun n l => (cons_subset.1 fun _ m => h.2 (mem_flatMap.2 ⟨n, mem_range.2 l, m⟩)).imp_right append_subset.1⟩
variable (hL : ∀ j < x.c E, LOk E G (x.b.f E G j) (x.ev j).vk (x.ev j).l)
include cl hL
/-- the item opens to the body's words -/
theorem item_open {j} (l : j < x.c E) : (x.ev j).l.Ap = x.b.As.getD ((if j = 0 then x.c E else j) - 1) (z E) ∧
    x.b.As.getD j (z E) = (x.ev j).l.cur.word E ∧ (G.M = false → x.b.m = (x.ev j).l.m) ∧ (x.ev j).l.k = j := by
  obtain ⟨a, b⟩ := (x.subs G D).1 j l
  have h := hL j l
  have := cl.len.1; have := h.num.1
  obtain ⟨e1, e2, e3, e4⟩ := ds_inj on cl.num cl.nc a (LWit.sub b).1 h.item (by omega) (by omega)
  exact ⟨e1.symm, e2.trans h.cell, e3, e4.symm⟩
/-- (au, lo, hi) is equal on cell j and on cell lo -/
theorem range_shared {j} (l : j < x.c E) : let w := (x.ev j).l; let v := (x.ev w.lo).l
    w.lo ≤ j ∧ v.lo = w.lo ∧ v.hi = w.hi ∧ v.au = w.au := by
  induction j with
  | zero =>
    have := (hL 0 l).rng.1; rw [(item_open on cl hL l).2.2.2] at this
    simp [Nat.le_zero.1 this]
  | succ j ih =>
    intro w v
    have h := hL _ l; have h' := hL j (by omega)
    obtain ⟨p, _, _, k⟩ := item_open on cl hL l
    by_cases e : w.k = w.lo
    · have : v = w := by simp only [v]; rw [← e, k]
      rw [this]; exact ⟨k ▸ h.rng.1, rfl, rfl, rfl⟩
    · obtain ⟨a, b, c⟩ := h.prev e
      obtain ⟨_, _, s1, _, s2, _⟩ := LWit.sub ((x.subs G D).1 _ l).2
      obtain ⟨_, _, _, s3, _⟩ := LWit.sub ((x.subs G D).1 j (by omega)).2
      have s2 := Open.sub s2; have s3 := Open.sub s3
      simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel] at p
      obtain ⟨q1, q2⟩ := word_inj cl.nc s2.1 s2.2.1 s3.1 s3.2.1 (a.symm.trans (p.trans (item_open on cl hL (by omega)).2.1))
      obtain ⟨r1, r2⟩ := al_inj on cl.num cl.nc s2.2.2.1 s3.2.2.1 (b.symm.trans (q1.trans h'.al)) h.num.2 h'.num.2
      have r3 := on_au cl.nc s3.2.2.2 s1 (h'.h ▸ q2 ▸ mem_of_mem_head? c)
      obtain ⟨_, i2, i3, i4⟩ := ih (by omega)
      have hv : v = (x.ev (x.ev j).l.lo).l := by simp only [v, w]; rw [r1]
      rw [hv]; exact ⟨k ▸ h.rng.1, i2.trans r1.symm, i3.trans r2.symm, i4.trans r3⟩
/-- the real rows open th rising places of the account's own tree -/
theorem places {j a} (l : j < x.c E) (ma : a ∈ x.accts) (e : a.au E G = (x.ev j).l.au) : (x.ev j).l.th = a.th ∧
    ∀ n ∈ (x.ev j).l.real E G, n < G.T ∧ AppendTrees.idx ((x.ev j).l.row n).path < 2 ^ G.d ∧ ((x.ev j).l.row n).pw E G ≠ z E ∧
      ((x.ev j).l.row n).pw E G = a.ks.getD (AppendTrees.idx ((x.ev j).l.row n).path) (z E) := by
  have h := hL _ l
  obtain ⟨_, s1, _, _, _, s2⟩ := LWit.sub ((x.subs G D).1 _ l).2
  obtain ⟨s3, s4⟩ := cons_subset.1 ((x.subs G D).2.2.1 a ma)
  have := hs_inj cl.nc s3 s1 (e.trans h.au)
  simp only [Acct.auC, auC, u_on on, Prod.mk.injEq, cons.injEq] at this
  refine ⟨(ofNat_inj (cl.len.2 a ma) (by have := h.th; omega) (cl.num.pk this.2.1).1).symm, fun n m => ?_⟩
  have lt : n < G.T := by unfold LWit.real at m; split at m <;> simp at m; omega
  exact ⟨lt, h.dep n lt ▸ AppendTrees.idx_lt _, cl.nc.nz _ ((s2 n lt).2.2 (.head _)),
    cl.nc.climb (s2 n lt).2.1 s4 (h.dep n lt) ((h.root n m).trans this.2.2.1.symm)⟩
omit hL in
/-- a call at the mu of row n of cell j was a call on that (vk, f, n) -/
theorem call_at {j n y} (l : j < x.c E) (ln : n < G.T) (my : y ∈ x.hist) (c : y.called E G)
    (e : y.mu E G = muOf E G G.pid n ((x.ev j).vk n) (x.b.g E G j)) : y.vk E G = (x.ev j).vk n ∧ y.n = n ∧ y.pid = G.pid ∧
      y.hd.m = x.b.m ∧ y.lo = j ∧ y.f E G = x.b.f E G j ∧ y.hd.As.getD y.lo (z E) = x.b.As.getD j (z E) := by
  have k1 : y.kcalls E G ⊆ x.kcalls E G := fun _ m => mem_append_right _ (mem_flatMap.2 ⟨y, my, m⟩)
  have k2 : muK E G G.pid n ((x.ev j).vk n) (x.b.g E G j) ⊆ x.kcalls E G := fun _ m => mem_append_left _
    (mem_flatMap.2 ⟨j, mem_range.2 l, mem_flatMap.2 ⟨n, mem_range.2 ln, mem_append_right _ m⟩⟩)
  simp only [Pz.kcalls, muK, cons_subset] at k1 k2
  obtain ⟨c, kd⟩ := (called_iff on).1 c
  have d := (logged_iff on).1 c
  obtain ⟨e1, e2, e3, e4⟩ := mu_inj on cl.nk k1.2.1 k2.2.1 e
  have := cl.len.1; have := d.hi
  obtain ⟨e4, e5⟩ : y.f E G = x.b.f E G j ∧ (G.M = true → y.hd.m = x.b.m) := by
    simp only [Pz.g, Head.g, gOf] at e4
    cases q : G.M <;> simp only [q, ite_true, ite_false, Bool.false_eq_true] at e4
    · exact ⟨e4, nofun⟩
    · simpa [gC, u_on on] using hs_inj cl.nc ((x.subs G D).2.1 y my (.tail _ (.head _))) (mem_append_left _ (by
        simp only [Run.calls, mem_append, mem_flatMap, mem_range]; exact .inl (.inl (.inl ⟨j, l, .tail _ (.head _)⟩)))) e4
  obtain ⟨_, f2, f3, f4⟩ := ds_inj on cl.num cl.nc ((x.subs G D).2.1 y my (.head _)) ((x.subs G D).1 j l).1 e4 (by omega) (by omega)
  rw [e1, e2, e3] at kd
  exact ⟨(kd_inj cl.nk k2.1 (e2 ▸ e3 ▸ k1.1) kd).symm, e3, e2, by cases q : G.M; exact f3 q; exact e5 q, f4, e4, f2⟩
/-- A_lo is rebuilt, so the log names (au, m, lo, hi) -/
theorem call_log {j n y} (l : j < x.c E) (ln : n < G.T) (my : y ∈ x.hist) (c : y.called E G)
    (e : y.mu E G = muOf E G G.pid n ((x.ev j).vk n) (x.b.g E G j)) :
    y.log E = ((x.ev j).l.au, x.b.m, (x.ev j).l.lo, (x.ev j).l.hi) := by
  obtain ⟨_, _, _, m, _, _, a⟩ := call_at on cl l ln my c e
  have d := (logged_iff on).1 ((called_iff on).1 c).1
  have h := hL j l
  obtain ⟨p, e0, ho⟩ := d.h
  obtain ⟨w, al⟩ := d.cell 0 p e0
  have s1 := Open.sub (Pz.sub ((x.subs G D).2.1 y my) e0)
  have s2 := Open.sub (LWit.sub ((x.subs G D).1 j l).2).2.2.2.1
  rw [getD_eq_getElem?_getD, ← Nat.add_zero y.lo, w, (item_open on cl hL l).2.1] at a
  obtain ⟨q1, q2⟩ := word_inj cl.nc s1.1 s1.2.1 s2.1 s2.2.1 a
  have := d.hi
  obtain ⟨r1, r2⟩ := al_inj on cl.num cl.nc s1.2.2.1 s2.2.2.1 (al.symm.trans (q1.trans h.al)) (by omega) h.num.2
  obtain ⟨b, mb⟩ : ∃ b, b ∈ (x.ev j).l.cur.blinds := exists_mem_of_length_pos (by
    have := h.len.1; have := cl.C; have := congrArg length h.h; simp only [Open.on, length_map] at this; omega)
  have r3 := on_au cl.nc s1.2.2.2 (s2.2.2.2 b mb) (ho ▸ q2 ▸ h.h ▸ mem_map_of_mem mb)
  rw [Pz.log, ← d.hi.2, m, r1, r2, r3]
/-- if every real row of a shut key was called at its mu, Met holds on every cell -/
theorem met_of_calls (key : ∀ j < x.c E, ∀ n ∈ (x.ev j).l.real E G, n < G.T → ∀ i ∈ x.shut, ((x.ev j).l.row n).ak E G = ak E G i →
      ∃ y ∈ x.hist, y.i = i ∧ y.called E G ∧ y.mu E G = muOf E G G.pid n ((x.ev j).vk n) (x.b.g E G j))
    {j a} (l : j < x.c E) (ma : a ∈ x.accts) (e : a.au E G = (x.ev j).l.au) : x.Met E G a x.b.m (x.ev j).l.lo (x.ev j).l.hi := by
  obtain ⟨le, a1, a2, a3⟩ := range_shared on cl hL l
  rw [← a2]; rw [← a3] at e
  generalize (x.ev j).l.lo = k at *
  have l : k < x.c E := by omega
  have h := hL k l
  obtain ⟨th, pl⟩ := places on cl hL l ma e
  have len : ((x.ev k).l.real E G).length = max 1 a.th := by
    have := h.th; have := cl.C; simp only [u_on on, LWit.real, (item_open on cl hL l).2.2.2, a1, ite_true, length_range]; omega
  rw [Run.Met, ← len, ← length_map (f := fun n => AppendTrees.idx ((x.ev k).l.row n).path)]
  refine (subperm_of_subset (h.rise.imp Nat.ne_of_lt) fun p m => ?_).length_le
  obtain ⟨n, mn, rfl⟩ := mem_map.1 m
  obtain ⟨lt, b, nz, w⟩ := pl n mn
  rw [mem_filter, mem_range, ← w, Bool.or_eq_true]
  refine ⟨b, (em _).imp_right fun nb => ?_⟩
  simp only [Run.bad, Bool.and_eq_true, bne_iff_ne, all_eq_true, not_and, not_forall, ne_eq, not_not] at nb
  obtain ⟨i, mi, q⟩ := nb nz
  obtain ⟨y, my, rfl, c, mu⟩ := key k l n mn lt i mi
    (pw_inj cl.nc ((LWit.sub ((x.subs G D).1 k l).2).2.2.2.2.2 n lt).2.2 ((x.subs G D).2.2.2 i mi).2 q.symm)
  simp only [Run.pressed, any_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  exact ⟨y, my, ⟨⟨mi, q⟩, ((called_iff on).1 c).1⟩, by rw [call_log on cl hL l lt my c mu, e, a1]⟩
omit on in
/-- whoever opens cell j to a handle of a finds the cell's au -/
theorem holds_au {j p a bl} (on : G.off = none') (s : tgtC E G p a bl ⊆ D) (h : x.Holds E G j p a bl) : a.au E G = (x.ev j).l.au := by
  have s : tgtC E G p a bl ⊆ x.calls E G ++ D := fun _ m => mem_append_right _ (s m)
  simp only [tgtC, cons_subset] at s
  have s2 := Open.sub (LWit.sub ((x.subs G D).1 j h.lt).2).2.2.2.1
  have q := (word_inj cl.nc s.1 s.2.1 s2.1 s2.2.1 (h.word.symm.trans (item_open on cl hL h.lt).2.1)).2
  exact (on_au cl.nc s2.2.2.2 s.2.2.1 ((hL j h.lt).h ▸ q ▸ h.mem)).symm
omit hL in
/-- the step to the trial game -/
theorem called_or_win (acc : x.Accept E G) {j n i} (l : j < x.c E) (ln : n < G.T) (mi : i ∈ x.shut)
    (e : ((x.ev j).l.row n).ak E G = ak E G i) :
    (∃ y ∈ x.hist, y.i = i ∧ y.called E G ∧ y.mu E G = muOf E G G.pid n ((x.ev j).vk n) (x.b.g E G j)) ∨
    x.WinT E G i ((x.ev j).mu E G n) ((x.ev j).r n).1 (x.cand E G j n i) := by
  obtain ⟨_, h, wf, r⟩ := (S_iff on).1 (acc j l)
  obtain ⟨wv, r⟩ := r n ln
  obtain ⟨⟨c, ec, q⟩, v⟩ := (R_iff on).1 r
  have hh := (ak_inj on cl.enc cl.nc ((LWit.sub ((x.subs G D).1 j l).2).2.2.2.2.2 n ln).1 ((x.subs G D).2.2.2 i mi).1 e).2
  refine (em _).imp_right fun no => ⟨mi, fun y my a b d => no ⟨y, my, a, b, wf ▸ wv ▸ d⟩, c, ec, ?_⟩
  simp only [Run.cand, Ev.mu, ec]
  exact ⟨E.extract q (wv ▸ hh ▸ (h.ring n ln).1), fun k s hs => E.g3 _ _ _ _ _ k v (h.ring n ln).2 hs⟩
omit hL in
theorem called_or_forged (acc : x.Accept E G) (nf : ¬ x.Forged E G) {j n i} (l : j < x.c E) (ln : n < G.T) (mi : i ∈ x.shut)
    (e : ((x.ev j).l.row n).ak E G = ak E G i) :
    ∃ y ∈ x.hist, y.i = i ∧ y.called E G ∧ y.mu E G = muOf E G G.pid n ((x.ev j).vk n) (x.b.g E G j) :=
  (called_or_win on cl acc l ln mi e).resolve_right fun w => nf ⟨j, l, n, ln, i, w⟩
theorem good_of_calls (key : ∀ j < x.c E, ∀ n < G.T, ∀ i ∈ x.shut, ((x.ev j).l.row n).ak E G = ak E G i →
      ∃ y ∈ x.hist, y.i = i ∧ y.called E G ∧ y.mu E G = muOf E G G.pid n ((x.ev j).vk n) (x.b.g E G j)) : x.Good E G := fun j l => by
  have h := hL j l
  obtain ⟨_, a, _, k⟩ := item_open on cl hL l
  have r := h.rng; rw [k] at r
  exact ⟨a, h.h, h.len.1, h.al, r.1, r.2, h.num.2.2, fun a ma e => met_of_calls on cl hL (fun j l n _ => key j l n) l ma e⟩
end

theorem refine : Refine none' := fun _ _ E G x D on cl acc => (em _).imp_right fun nf =>
  good_of_calls on cl (fun j l => ((S_iff on).1 (acc j l)).2.1) fun j l n ln i mi e => called_or_forged on cl acc nf l ln mi e
theorem auth : Auth none' := fun W _ E G x j p a bl on _ cl acc h => (refine W E G x _ on cl acc).imp_right fun r =>
  let ⟨_, _, _, _, b, c, _, m⟩ := r j h.lt
  ⟨_, _, b, c, m a h.acct (holds_au cl (fun j l => ((S_iff on).1 (acc j l)).2.1) on (fun _ m => m) h)⟩
theorem ids : Ids none' := fun _ _ E G x on _ cl acc => (em _).imp_right fun nf j l n ln i mi e =>
  let ⟨y, my, a, b, c⟩ := called_or_forged on cl acc nf l ln mi e
  let ⟨d1, d2, d3, d4, d5, d6, _⟩ := call_at on cl l ln my b c
  ⟨y, my, a, b, d1, d2, d3, d4, d5, d6⟩
theorem ranges : Ranges none' := fun _ _ E G y y' k on num nc l l' hd a b a' b' => by
  have d := (logged_iff on).1 l; have d' := (logged_iff on).1 l'
  have e := getElem?_eq_getElem (show k - y.lo < y.cells.length by omega)
  have e' := getElem?_eq_getElem (show k - y'.lo < y'.cells.length by omega)
  obtain ⟨w, al⟩ := d.cell _ _ e; obtain ⟨w', al'⟩ := d'.cell _ _ e'
  have s := Open.sub (Pz.sub (subset_append_left (y.calls E G) (y'.calls E G)) e)
  have s' := Open.sub (Pz.sub (subset_append_right (y.calls E G) (y'.calls E G)) e')
  rw [hd, show y.lo + (k - y.lo) = y'.lo + (k - y'.lo) by omega, w'] at w
  have q := (word_inj nc s'.1 s'.2.1 s.1 s.2.1 (Option.some.inj w)).1
  have := d.hi; have := d'.hi
  have r := al_inj on num nc s'.2.2.1 s.2.2.1 (al'.symm.trans (q.trans al)) (by omega) (by omega)
  refine ⟨by omega, by omega, ?_⟩
  obtain ⟨c, e0, h0⟩ := d.h; obtain ⟨c', e0', h0'⟩ := d'.h
  have t := Open.sub (Pz.sub (subset_append_left (y.calls E G) (y'.calls E G)) e0)
  have t' := Open.sub (Pz.sub (subset_append_right (y.calls E G) (y'.calls E G)) e0')
  have v := (d.cell _ _ e0).1
  rw [hd, ← r.1, (d'.cell _ _ e0').1] at v
  have v := (word_inj nc t'.1 t'.2.1 t.1 t.2.1 (Option.some.inj v)).2
  cases g : c.blinds with
  | nil => exact .inr ⟨c, e0, by rw [h0, Open.on, g]; rfl⟩
  | cons b _ =>
    have mb : b ∈ c.blinds := g ▸ .head _
    exact .inl (on_au nc t'.2.2.2 (t.2.2.2 b mb) (h0' ▸ v ▸ h0 ▸ mem_map_of_mem mb)).symm
theorem one : One none' := fun _ _ E G y y' on nk ki c c' sh => (em _).imp_right fun np => by
  have k := subset_append_left (y.kcalls E G) (y'.kcalls E G); have k' := subset_append_right (y.kcalls E G) (y'.kcalls E G)
  generalize y.kcalls E G ++ y'.kcalls E G = K at *
  simp only [Pz.kcalls, cons_subset] at k k'
  have d := ((called_iff on).1 c).2; have d' := ((called_iff on).1 c').2
  have sh : y.r E G = y'.r E G ∨ y.vk E G = y'.vk E G := by
    rcases sh with h | h | h
    · exact .inr h
    · exact .inl h
    · obtain ⟨e1, e2, e3, _⟩ := mu_inj on nk k.2.1 k'.2.1 h
      rw [e1, e2, e3, d'] at d
      exact .inr (kd_inj nk k'.1 (e2 ▸ e3 ▸ k.1) d).symm
  obtain ⟨s, a⟩ := Prod.mk.inj (Classical.byContradiction fun n => np ⟨n, sh⟩)
  have := nk _ k.2.2.1 _ k'.2.2.1 s
  simp only [srC, u_on on, KC.sr.injEq] at this
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := this
  have e3 := ki e3
  have r : y.r E G = y'.r E G := by rw [Pz.r, Pz.r, e2, s, a]
  have v : y.vk E G = y'.vk E G := by rw [Pz.vk, Pz.vk, e2, e3, r]
  refine ⟨e3, e4, e2, s, a, e5, e6, e1, v, fun q => ?_⟩
  have g : y.g E G = y'.g E G := by
    show gOf E G (y.f E G) _ = gOf E G (y'.f E G) _
    rcases q with q | q <;> simp [gOf, q, e5]
  have m : y.mu E G = y'.mu E G := by rw [Pz.mu, Pz.mu, d, d', v, e2, g, e6]
  exact ⟨m, by simp only [Pz.reply, Pz.rho, Pz.co, e2, e3, e4, r, m, s, a]⟩
theorem nonce : Nonce none' := fun _ _ E G y y' on nk ki _ _ e => by
  have k := subset_append_left (y.kcalls E G) (y'.kcalls E G); have k' := subset_append_right (y.kcalls E G) (y'.kcalls E G)
  generalize y.kcalls E G ++ y'.kcalls E G = K at *
  simp only [Pz.kcalls, cons_subset] at k k'
  have a := nk _ k.2.2.2.2.2.1 _ k'.2.2.2.2.2.1 e
  simp only [u_on on, KC.rh.injEq] at a
  have b := nk _ k.2.2.2.2.1 _ k'.2.2.2.2.1 a.1
  simp only [u_on on, KC.co.injEq] at b
  have c := nk _ k.2.2.2.1 _ k'.2.2.2.1 b.2.2
  simp only [KC.sa.injEq] at c
  have d := (mu_inj on nk k.2.1 k'.2.1 a.2).2.1
  exact ⟨ki b.1, b.2.1, d, by rw [Pz.r, Pz.r, d, c.1, c.2], a.2⟩
theorem load : Load none' := fun _ _ E G k k' t t' on enc nc nk e => by
  obtain ⟨a, b⟩ := ak_inj on enc nc (.head _) (.tail _ (.head _)) e
  have c := nk _ (.head _) _ (.tail _ (.head _)) a
  simp only [u_on on, KC.slt.injEq] at c
  have d := congrArg E.up b
  rw [E.split, E.split, c.2] at d
  exact ⟨c.1, sub_left_injective d⟩
theorem honest : Honest := fun W _ E G x a m lo hi nz inj h => by
  have key : ∀ l : List Nat, l.Nodup → ∃ ys : List (Pz E), (ys.map (·.i)).Nodup ∧ (l.filter fun p => x.bad E G (a.ks.getD p (z E)) ||
      x.pressed E G (a.ks.getD p (z E)) (a.au E G, m, lo, hi)).length ≤ ys.length + (l.filter fun p => x.bad E G (a.ks.getD p (z E))).length ∧
      ∀ y ∈ ys, (∃ p ∈ l, pw E G y.i = a.ks.getD p (z E)) ∧ y ∈ x.hist ∧ y.i ∈ x.shut ∧ y.logged E G ∧ y.log E = (a.au E G, m, lo, hi) := by
    intro l nd
    induction l with
    | nil => exact ⟨[], .nil, Nat.le_refl _, nofun⟩
    | cons p l ih =>
      obtain ⟨ys, n, c, f⟩ := ih (nodup_cons.1 nd).2
      have f' : ∀ y ∈ ys, (∃ q ∈ p :: l, pw E G y.i = a.ks.getD q (z E)) ∧ _ := fun y m => ⟨let ⟨q, a, b⟩ := (f y m).1; ⟨q, .tail _ a, b⟩, (f y m).2⟩
      cases e : x.pressed E G (a.ks.getD p (z E)) (a.au E G, m, lo, hi) with
      | false => exact ⟨ys, n, by simp only [filter_cons, e, Bool.or_false]; split <;> (try simp only [length_cons]) <;> omega, f'⟩
      | true =>
        have e' := e
        simp only [Run.pressed, any_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at e'
        obtain ⟨y, my, ⟨⟨s, k⟩, g⟩, lg⟩ := e'
        refine ⟨y :: ys, nodup_cons.2 ⟨fun mm => ?_, n⟩, by
          simp only [filter_cons, e, Bool.or_true, ite_true]; split <;> simp only [length_cons] <;> omega,
          forall_mem_cons.2 ⟨⟨⟨p, .head _, k⟩, my, s, g, lg⟩, f'⟩⟩
        obtain ⟨y', my', ei⟩ := mem_map.1 mm
        obtain ⟨q, mq, k'⟩ := (f y' my').1
        rcases inj p q (by rw [← k, ← k', ei]) with r | r
        · exact nz _ s (k.trans r)
        · exact (nodup_cons.1 nd).1 (r ▸ mq)
  obtain ⟨ys, n, c, f⟩ := key _ nodup_range
  refine ⟨ys, n, Nat.le_trans h c, fun y m => ?_⟩
  obtain ⟨⟨p, _, k⟩, b, s, d⟩ := f y m
  refine ⟨b, s, ?_, d⟩
  rw [getD_eq_getElem?_getD] at k
  cases q : a.ks[p]? with
  | none => exact (nz _ s (by simpa [q] using k)).elim
  | some v => rw [q] at k; exact k ▸ mem_of_getElem? q
end EitherOrderSigning
#print axioms EitherOrderSigning.refine
#print axioms EitherOrderSigning.auth
#print axioms EitherOrderSigning.ids
#print axioms EitherOrderSigning.ranges
#print axioms EitherOrderSigning.one
#print axioms EitherOrderSigning.nonce
#print axioms EitherOrderSigning.load
#print axioms EitherOrderSigning.honest
