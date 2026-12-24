import LedgerRules.DraftClosedForm
/-! Join to the code: a drafted and closed plan is laid out from the words of its world; the world is well formed. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace LedgerRules.Priv.PlanLayout
open LedgerRules.ChainCircuits LedgerRules.Priv
variable (P : Par) (lt : Term → Term → Bool)
def keysOf (p : Nat) : Acct → PK Term := fun a => pak (symOps lt) box (.seed p) a.2
/-- Run r of B names the cells that the wallet code made from the request q. -/
structure Real (B : Base) (r : Nat) (q : Req (Note Term) Term) (z : Term) (carry : Option Term) (d : Draft Term) (ord : List Nat)
    (p : Plan Term) : Prop where
  run : Run P lt (keysOf lt (B.own r)) q z carry d ord (B.od r) (B.tf r) (B.hf r) (B.st r).1 (B.st r).2.1 p
  ins : ∀ y ∈ q.ins, y.2.pk = pkT (B.own r) y.1.2          -- credited notes
  seeds : ∀ y ∈ q.outs, ∃ a b, y.2.2 = .coin a b
  C : B.C = P.C
  pre : d.ck = H DomainTagNumber.ck (B.pre r) ∧ (B.st r).2.2 = d.x1 ∧ B.lo r = p.q.lo
  rs : match (generalizing := false) carry with | none => B.rs r = some r | some c => B.rs r ≠ some r ∧ c = B.tw.rho r
  ix : ∀ t i, (widx d ord)[t]? = some i → B.ix r t = if i < q.ins.length then i else i - q.ins.length
  gnd : B.gnd r = (wire d ord).findIdx? (·.2.2.2.2)
  acts : (wire d ord).map (fun y => (y.1.sp, y.1.nt)) = (B.pl r).acts.map fun a => (a.spend, B.tw.kn a.n)
  key : ∀ t, B.tw.sp r t → (B.tw.at_ r t).n.key.isSome
  chg : B.psi (B.pl r).chg.cls = p.prev.cell (val (symOps lt)) P ∧ B.rcm (B.pl r).chg.cls = coC d.ck (B.od r) 0 ∧
    B.tw.pkw (B.pl r).chg = d.chg ∧ uu (B.pl r).cap = d.w ∧ uu (B.kc r) = d.cap
  coin : (B.pl r).ext.coin = q.ext.coin
  w : (B.pl r).chg.v = (B.pl r).cap ∧ ∀ f, (B.cf r f).v = (B.pl r).cap - f
variable {P lt} {B : Base} {r q z carry d ord p} (hP : P.Ok) (R : Real P lt B r q z carry d ord p)
include hP R
theorem cw_even {a k} (e : B.cn r a = 2 * k) (b : k < 2 ^ 30) : B.tw.cw r a = coD d.ck k := by
  have : (uu (2 * k)).toNat = 2 * k := by simp only [uu, UInt64.toNat_ofNat']; omega
  show H DomainTagNumber.co (H DomainTagNumber.ck (B.pre r) :: B.arg r (uu (B.cn r a))) = _
  simp only [e, Base.arg, this, coD, R.pre.1, show 2 * k / 2 = k by omega]; rw [if_pos (by omega)]
theorem cw_odd {a k} (e : B.cn r a = 2 * k + 1) (b : k < 2 ^ 30) : B.tw.cw r a = coC d.ck (B.od r) k := by
  have : (uu (2 * k + 1)).toNat = 2 * k + 1 := by simp only [uu, UInt64.toNat_ofNat']; omega
  show H DomainTagNumber.co (H DomainTagNumber.ck (B.pre r) :: B.arg r (uu (B.cn r a))) = _
  simp only [e, Base.arg, this, coC, R.pre.1, show (2 * k + 1) / 2 = k by omega]; rw [if_neg (by omega)]
theorem real_n : B.tw.n r = (wire d ord).length := by
  show (B.pl r).acts.length = _; simpa using (congrArg List.length R.acts).symm
theorem real_at {t} (l : t < B.tw.n r) : ∃ a, (wire d ord)[t]? = some a ∧ a.1.sp = (B.tw.at_ r t).spend ∧ a.1.nt = B.tw.kn (B.tw.at_ r t).n := by
  have l' : t < (wire d ord).length := real_n hP R ▸ l
  have := congrArg (·[t]?) R.acts
  have l2 : t < (B.pl r).acts.length := l
  simp [l', l2] at this
  have e : B.tw.at_ r t = (B.pl r).acts[t] := by show (B.pl r).acts.getD t default = _; simp [l2]
  exact ⟨_, List.getElem?_eq_getElem l', e ▸ this⟩
theorem real_ok : B.Ok r := by
  have D := R.run.D; have pm := R.run.pm
  refine ⟨R.C ▸ hP.C, real_n hP R ▸ (wire_len hP D pm).2.2.1, fun t l => ?_, fun g e => ?_⟩
  · obtain ⟨a, e, s, _⟩ := real_at hP R l; obtain ⟨i, ei, bi, ci⟩ := wire_at hP D pm e
    refine ⟨by rw [R.ix t i ei]; split <;> omega, fun u lu sp ix => ?_⟩
    obtain ⟨b, f, s', _⟩ := real_at hP R lu; obtain ⟨j, ej, _, cj⟩ := wire_at hP D pm f
    rw [R.ix t i ei, R.ix u j ej] at ix; rw [← s, ← s'] at sp
    have : i = j := by
      rcases ci with ⟨_, y, rfl⟩ | ⟨y, _, _, rfl⟩ <;> rcases cj with ⟨_, w, rfl⟩ | ⟨w, _, _, rfl⟩ <;> try cases sp
      · have := (List.getElem?_eq_some_iff.1 y).1; have := (List.getElem?_eq_some_iff.1 w).1; simp_all
      · rw [if_neg (by omega), if_neg (by omega)] at ix; omega
    exact widx_inj hP D pm ei (this ▸ ej)
  · rw [R.gnd] at e; exact real_n hP R ▸ (List.findIdx?_eq_some_iff_getElem.1 e).1
theorem gnd_clr {g} (e : B.gnd r = some g) : d.hd.coin = 0 ∧ B.tw.val (B.tw.cmN (B.tw.at_ r g).n) = d.gr := by
  obtain ⟨a, f, _, n⟩ := real_at hP R ((real_ok hP R).gnd g e)
  rw [R.gnd] at e; obtain ⟨l, k, _⟩ := List.findIdx?_eq_some_iff_getElem.1 e
  rw [(List.getElem?_eq_some_iff.1 f).2] at k
  obtain ⟨i, _, _, ⟨y, _, rfl⟩ | ⟨_, _, _, rfl⟩⟩ := wire_at hP R.run.D R.run.pm f
  · simp only [spI, Bool.and_eq_true, beq_iff_eq] at k n
    exact ⟨k.1, by rw [← k.2, n]; rfl⟩
  · cases k
theorem real_gr : d.rho = B.tw.rho r ∧ (B.rs r = some r → d.gr = B.tw.gr r) ∧ (cu0 lt p = true ∨ (B.gnd r).isSome → B.rs r = some r) ∧
    (carry = none → cu0 lt p = (d.hd.coin != 0)) := by
  have D := R.run.D; have g := D.gr; have rs := R.rs; have ro := D.rho; obtain ⟨_, _, e3, e4⟩ := R.run.dr
  cases carry with
  | some c =>
    refine ⟨ro.trans rs.2, fun e => absurd e rs.1, fun k => ?_, nofun⟩
    rw [if_pos (by simp)] at g; rcases k with k | k
    · simp only [cu0, Hd.u, e3, e4, g, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at k; rw [if_neg k.1] at k; cases k.2
    · obtain ⟨i, e⟩ := Option.isSome_iff_exists.1 k; have := (gnd_clr hP R e).2; rw [g] at this; cases this
  | none =>
    rw [if_neg (by simp)] at g
    have gr : d.gr = B.tw.gr r := by
      show _ = B.grOf r
      unfold Base.grOf; cases e : B.gnd r with
      | none =>
        have c : d.hd.coin ≠ 0 := fun c => by
          obtain ⟨a, m, k⟩ := clr_some hP D R.run.pm (by simp) c
          rw [R.gnd, List.findIdx?_eq_none_iff] at e; simp [e a m] at k
        rw [if_neg c] at g; rw [g, D.coin, R.coin]
      | some i => exact (gnd_clr hP R e).2.symm
    refine ⟨by rw [ro, Base.rho_ok rs, D.au.2.1, gr, cw_even hP R (a := .tr) (k := 0) rfl (by omega)]; rfl, fun _ => gr, fun _ => rs, fun _ => ?_⟩
    by_cases c : d.hd.coin = 0
    · simp [cu0, e4, c]
    · rw [if_neg c] at g; simp only [cu0, Hd.u, e3, e4, if_neg c, g]; exact (congrArg _ (beq_self_eq_true _)).trans (Bool.and_true _)
theorem real_itm {t} (l : t < B.tw.n r) : (wire d ord)[t]? = some (B.tw.itm r t) ∧ (B.tw.sp r t → (B.tw.acc r t).1 = B.own r) ∧
    ((B.tw.at_ r t).spend = false → let k := (B.tw.at_ r t).n.cls
      B.psi k = H DomainTagNumber.pad [d.rho, B.tw.cw r (.s t)] ∧ ∃ a b, B.rcm k = H DomainTagNumber.rcm [.coin a b, B.psi k]) := by
  have D := R.run.D; have pm := R.run.pm
  obtain ⟨a, e, s, n⟩ := real_at hP R l; obtain ⟨i, ei, bi, ci⟩ := wire_at hP D pm e
  have ix := R.ix t i ei; have l2 : t < (B.pl r).acts.length := l
  have ea : (B.pl r).acts.getD t default = B.tw.at_ r t := rfl
  have cl : a.2.2.2.2 = (B.gnd r == some t) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, R.gnd, List.findIdx?_eq_some_iff_getElem]
    obtain ⟨l', rfl⟩ := List.getElem?_eq_some_iff.1 e
    exact ⟨fun c => ⟨l', c, fun j lj k => by have := clr_one hP D pm (List.getElem?_eq_getElem _) e k c; omega⟩, fun c => c.2.1⟩
  rw [e]; rcases ci with ⟨y, ey, rfl⟩ | ⟨li, y, my, rfl⟩
  · rw [if_pos (List.getElem?_eq_some_iff.1 ey).1] at ix
    have s : (B.tw.at_ r t).spend = true := s.symm
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 (R.key t ⟨l, s⟩)
    have pk := R.ins y (List.mem_of_getElem? ey)
    rw [show y.2 = _ from n] at pk; simp only [LeakWd.kn, LeakWd.pkw, hk] at pk
    have := val_inj B.tw.toWd (x := .pk _ _) (y := .pk _ _) pk; injection this with k1 k2
    refine ⟨?_, fun _ => by simp only [LeakWd.acc, hk]; exact k1, fun c => by simp [s] at c⟩
    have cl : _ = (B.tw.gnd r == some t) := cl
    simp only [LeakWd.itm, s, if_true, LeakWd.acc, hk, Option.getD_some, k1, k2, ← n, ← cl, Bool.true_and,
      cw_even hP R (a := .th t) (k := 4 * i + 4) (by simp only [Base.cn, ea, s, ix, if_true]) (by omega)]
    rfl
  · rw [if_neg (by omega)] at ix
    have s : (B.tw.at_ r t).spend = false := s.symm
    have cs := cw_even hP R (a := .s t) (k := 4 * (i - q.ins.length) + 2) (by simp only [Base.cn, ix]) (by omega)
    refine ⟨?_, fun c => by simp [LeakWd.sp, s] at c, fun _ => ?_⟩
    · simp only [LeakWd.itm, s, ← n, cs, Bool.false_and, Bool.false_eq_true, if_false,
        cw_even hP R (a := .th t) (k := 4 * (i - q.ins.length) + 1) (by simp only [Base.cn, ea, s, ix]; rfl) (by omega),
        cw_even hP R (a := .bo t) (k := 4 * (i - q.ins.length) + 3) (by simp only [Base.cn, ix, if_pos l2]) (by omega)]
      rfl
    · obtain ⟨a, b, sd⟩ := R.seeds y my
      have p1 : B.psi _ = _ := (congrArg Note.psi n).symm; have p2 : B.rcm _ = _ := (congrArg Note.rcm n).symm
      exact ⟨by rw [p1, cs]; rfl, a, b, by rw [p2, p1, ← sd]; rfl⟩
theorem real_laid : Laid P lt B.tw r d.x1 (B.st r).1 (B.st r).2.1 p := by
  have D := R.run.D; have pm := R.run.pm; have L := R.run.lay; obtain ⟨e1, e2, e3, _⟩ := R.run.dr
  have k := real_ok hP R; have c := Base.c_le k; have n := real_n hP R; have wl := wire_len hP D pm; have kn := k.n
  have ct := cw_odd hP R (a := .tm) (k := 2) rfl (by omega); obtain ⟨g1, g2, g3, _⟩ := real_gr hP R
  have al : wire d ord = (List.range (B.tw.n r)).map (B.tw.itm r) := List.ext_getElem? fun t => by
    by_cases l : t < B.tw.n r
    · rw [(real_itm hP R l).1]; simp [l]
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
  refine ⟨R.C, fun t s => ⟨(real_itm hP R s.1).2.1 s, Bool.eq_false_iff.2 fun f => ?_⟩, fun j => by rw [← R.pre.2.1]; rfl, n ▸ ⟨wl.2.1, wl.2.2.1⟩, R.w,
    by rw [← R.pre.2.2]; rfl, ⟨e1.trans g1, by rw [e2, D.au.2.1, cw_even hP R (a := .tr) (k := 0) rfl (by omega)], fun e => e3.trans (g2 e)⟩, g3,
    coC d.ck (B.od r), fun j l => (cw_odd hP R rfl (by omega)).symm,
    fun t a b => (cw_odd hP R (a := .bo t) (if_neg (Nat.not_lt.2 a)) (by omega)).symm, ct.symm, ?_⟩
  · have := R.run.tf f _ (List.mem_of_getElem? (real_itm hP R s.1).1); simp [LeakWd.itm, s.2] at this
  · have ta : tauOf (B.tf r) (coC d.ck (B.od r)) = B.tw.tau r := by unfold tauOf LeakWd.tau; rw [← ct]; rfl
    have fe : (d.chg, coC d.ck (B.od r) 0, d.w, d.cap) = B.tw.fe r := by
      rw [← R.chg.2.2.1, ← R.chg.2.2.2.1, ← R.chg.2.2.2.2, ← cw_odd hP R (a := .rf) (k := 0) rfl (by omega)]; rfl
    have nn : d.hd.n.toNat = B.tw.n r := by rw [wl.1, ← n]; simp only [uu, UInt64.toNat_ofNat']; omega
    rwa [ta, fe, nn, al, D.au.1] at L
theorem real_made : B.Made r := by
  have h := real_laid hP R; have cp := (c_pos hP h).1; have L := Base.loc (real_ok hP R)
  refine ⟨cp, fun t o => ?_, ?_, R.chg.2.1.trans (cw_odd hP R (a := .rf) (k := 0) rfl (by omega)).symm⟩
  · have := (real_itm hP R o.1).2.2 o.2; rwa [(real_gr hP R).1] at this
  · rw [R.chg.1, (own_eq hP L h R.run.own).2]; exact (link_A hP L h (by omega)).2
theorem real_solo (lo : p.q.lo = 0) (n : p.q.hd.n = d.hd.n) : Solo P lt B.tw r p :=
  ⟨R.run.own, lo, by rw [n, (wire_len hP R.run.D R.run.pm).1, real_n hP R]⟩
/-- the fresh coin is an argument of the coin key -/
theorem real_z : z ∈ B.pre r := by
  obtain ⟨l, e⟩ := R.run.D.ck; rw [R.pre.1] at e; simp at e; simp [e]
omit R in
/-- Any family of runs of the wallet code (close or part), under faithful names, is a well-formed world. -/
theorem wf_of_runs (C : B.C = P.C) (N : B.Names) (no : ∀ r, ¬B.run r → (B.pl r).acts = [] ∧ B.gnd r = none)
    (yes : ∀ r, B.run r → ∃ q z carry d ord p, Real P lt B r q z carry d ord p) : B.tw.WF := by
  refine Base.wf (fun r => ?_) N fun r u => let ⟨_, _, _, _, _, _, R⟩ := yes r u; real_made hP R
  by_cases u : B.run r
  · obtain ⟨_, _, _, _, _, _, R⟩ := yes r u; exact real_ok hP R
  · have n : B.tw.n r = 0 := congrArg List.length (no r u).1
    exact ⟨C ▸ hP.C, by omega, fun t l => by omega, fun g e => by simp [(no r u).2] at e⟩
#print axioms wf_of_runs
end LedgerRules.Priv.PlanLayout
