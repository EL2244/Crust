import LedgerRules.DiversifiedKemBinding
import LedgerRules.SafeKeep
/-! Versions of either kind: what a press shows and a chain mines is found and credited from keys and chain; codec; byte instances. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace LedgerRules.ChainCircuits
open List Safe PS
section
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par)
def Vs.chkPayee (V : Vs W) (ys : List (Payee W)) : W → W → SReq W → Option (List (ChainCircuits.Shown W)) := match V with | .inl X => X.chk o P ys | .inr X => X.chk o P ys
def Vs.adr (V : Vs W) (au vr : W) (j : Nat) : Adr W := match V with | .inl X => X.adr o P au vr j | .inr X => X.adr o P au vr j
def Vs.incoming (V : Vs W) (ik : W) (pkOf : Nat → W → Option W) (b : Body W) : List (Got W) :=
  match V with | .inl X => X.incoming o P ik pkOf b | .inr X => X.incoming o P ik pkOf b
/-- the KEM fails on address j of ik and the one coin of (ovk, fp, cm, p) in a body with head h -/
def Vs.Bad (V : Vs W) (ik : W) (j : Nat) (ovk fp cm : W) (p : Nat) (h : Hd W) : Prop := match V with
  | .inl X => X.Fails (X.dk o ik (X.scope o ik j)) (o.H DomainTagNumber.sm [ovk, fp, cm, o.num p])
  | .inr X => PD.Fails o X ik j (X.coin o ovk (X.lab o h) fp cm p) (X.lab o h)
variable {o P}
theorem Vs.mem_scan {V : Vs W} {au vr b g} : g ∈ V.scan o P au vr b ↔ g ∈ V.incoming o P (V.s.key o vr 0 0) (fun j _ => some ((pakV o au vr j).pk o P)) b ∨
    (g ∈ V.s.sent o P vr b ∧ (P.off (.slot 94) || V.s.inner g.j && g.nt.pk == (pakV o au vr g.j).pk o P) = true) ∨ g ∈ V.s.change o P au vr b := by
  cases V; exact PS.mem_scan; exact PD.mem_scan
theorem Vs.scan_sound (on : ∀ c, P.off c = false) {V : Vs W} {au vr b g} (h : g ∈ V.scan o P au vr b) : g.nt.pk = (pakV o au vr g.j).pk o P ∧ g.nt.cm o ∈ b.leaves := by
  cases V; exact PS.scan_sound on h; exact PD.scan_sound on h
theorem Vs.adr_pk {V : Vs W} {au vr j} : (V.adr o P au vr j).pk = (pakV o au vr j).pk o P := by cases V <;> rfl
end
namespace PD
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {X : PD W} {V : Vs W} {D : List (Call W)} {Au : Auth} {N : Slot o P Hs}
  {Sg : W × W → Prop} {z : WB W} {q : SReq W} {ys : List (Payee W)} {au vr : W} {P' : Par} {Hs' : Hist} {N' : Slot o P' Hs'}
/-- a line marked kept pays an address of the account -/
theorem keeps (on : ∀ c, P.off c = false) : Keeps o P (X.chk o P ys) := fun au vr q ls h y m k => by
  obtain ⟨_, l, _, _, a, b, c, rfl⟩ := (chk_iff on).1 h
  rw [SReq.paid, ← outsAt_fst (P := P), zip_append (by simp [b]), zip_map_left] at m
  rcases mem_append.1 m with m | m
  · obtain ⟨x, mx, rfl⟩ := mem_map.1 m
    have := c x mx; split at this
    · next t => obtain ⟨u, t, e⟩ := (Option.any_eq_true ..).1 t
                exact ⟨u.1, (congrArg Note.pk (beq_iff_eq.1 e)).symm.trans (((mine_some t).2.2 _).1.trans (mine_some t).1)⟩
    · obtain ⟨u, _, t, e⟩ := (line_iff on).1 this
      exact ⟨u.a.j, (congrArg Note.pk t.nt).trans (t.own (by simpa [e, face] using k))⟩
  · obtain ⟨u, t, e⟩ := a _ (Option.mem_toList.1 (of_mem_zip m).1); exact ⟨u.1, e ▸ (mine_some t).1⟩
theorem keepsBy (on : ∀ c, P.off c = false) :
    KeepsBy o P (X.chk o P ys) fun au vr q => (X.s.mine o P au vr q.hd).toList.map (·.1) ++ ys.map (·.a.j) := fun au vr q ls h y m k => by
  obtain ⟨_, l, _, _, a, b, c, rfl⟩ := (chk_iff on).1 h
  have i := fun u (t : X.s.mine o P au vr q.hd = some u) => mem_append_left (ys.map (·.a.j)) (mem_map_of_mem (f := (·.1)) (Option.mem_toList.2 t))
  rw [SReq.paid, ← outsAt_fst (P := P), zip_append (by simp [b]), zip_map_left] at m
  rcases mem_append.1 m with m | m
  · obtain ⟨x, mx, rfl⟩ := mem_map.1 m
    have := c x mx; split at this
    · next t => obtain ⟨u, t, e⟩ := (Option.any_eq_true ..).1 t
                exact ⟨u.1, i u t, (congrArg Note.pk (beq_iff_eq.1 e)).symm.trans (((mine_some t).2.2 _).1.trans (mine_some t).1)⟩
    · obtain ⟨u, f, t, e⟩ := (line_iff on).1 this
      exact ⟨u.a.j, mem_append_right _ (mem_map_of_mem (mem_of_find?_eq_some f)), (congrArg Note.pk t.nt).trans (t.own (by simpa [e, face] using k))⟩
  · obtain ⟨u, t, e⟩ := a _ (Option.mem_toList.1 (of_mem_zip m).1); exact ⟨u.1, i u t, e ▸ (mine_some t).1⟩
variable (o P D V) in
/-- PS.Delivered for a version of either kind -/
def Delivered (au vr : W) (b : Body W) (n : Note W) (l : ChainCircuits.Shown W) : Prop :=
  (l.kept = true ∨ l.first = false → ∃ g ∈ V.scan o P au vr b, g.nt = n) ∧ (l.fp = zero o ∧ (∃ g ∈ V.s.change o P au vr b, g.nt = n) ∨
    ∃ g ∈ V.s.sent o P vr b, g.nt = n ∧ g.fp = l.fp ∧ o.H DomainTagNumber.stx g.text = l.text ∧ ∀ au' vr' j, let a := V.adr o P au' vr' j; let ik := V.s.key o vr' 0 0
      V.s.has j = true → fpC o V.s a ⊆ D → l.fp = V.s.fp o a → g.j = j ∧ n.pk = a.pk ∧ ∀ pkOf, pkOf j a.pk = some a.pk → g ∈ V.incoming o P ik pkOf b ∨
        ∃ p : Nat, b.pairs[p]? = some (n.cm o, n.psi) ∧ V.Bad o ik j (V.s.key o vr 1 0) l.fp (n.cm o) p b.toHd)
/-- No strand. A valid body has the txid of a press, made under any dials; hosts, provers and co-payers are arbitrary. -/
theorem pressed1 (c : Cx o P D) (c' : Cx o P' D) (L : PS.Law o X.s) (h : BOk Au N Sg D z) {d sd cd en ln dp ls ss}
    (pr : press o P' d sd (X.chk o P' ys) cd en ln q = some (dp, ls, ss)) (dc : devC N'.sc (cd.avk o d sd) q ⊆ D) (fc : ∀ y ∈ ys, fpC o X.s y.a ⊆ D)
    (e : dp.txid = z.b.m o P) : (∀ x ∈ dp.outs.zip ls, Delivered o P (.inr X) D (cd.avk o d sd) (cd.view o sd) z.b x.1 x.2) ∧ dp.outs.length ≤ ls.length ∧
    ∀ n, dp.chg = some n → ∃ g ∈ X.s.change o P (cd.avk o d sd) (cd.view o sd) z.b, g.nt = atFee n z.b.fee.toNat := by
  have on := c.ok.on
  simp only [press, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at pr
  obtain ⟨_, _, _, ck, _, _, ⟨_, _⟩, sg, rfl, rfl, _⟩ := pr
  obtain ⟨rfl, _, dv⟩ := c'.sign sg dc
  have dv := c.dev c' dv; have bl := sign_cls c'.ok.on sg
  obtain ⟨m, l, pa, _, a, b, f, rfl⟩ := (chk_iff c'.ok.on).1 ck
  obtain ⟨v, rfl⟩ := c.par c'
  have hd := c.dev_hd h dv e
  generalize cd.avk o d sd = au at *; generalize cd.view o sd = vr at *
  rw [hd] at pa a f
  have ch {u y} (t : X.s.mine o P au vr z.b.toHd = some u) (s : y ∈ (z.b.cmF, atFee u.2.1 z.b.fee.toNat) :: z.b.pairs.map fun g => (g.1, u.2.2 g.2))
      (r : y.2.cm o = y.1) : ∃ g ∈ X.s.change o P au vr z.b, g.nt = y.2 :=
    ⟨_, mem_flatMap.2 ⟨u, Option.mem_toList.2 t, mem_map_of_mem (mem_filter.2 ⟨s, by simp [r]⟩)⟩, rfl⟩
  refine ⟨fun x mx => ?_, by simp [SReq.display, b, ← outsAt_fst (P := { v with off := P.off }) q], fun n k => ?_⟩
  · obtain ⟨⟨⟨n, p⟩, s⟩, my, rfl⟩ := zip_lines b (by rw [outsAt_fst]; exact mx)
    obtain ⟨pp, pl⟩ := place c h dv hd dc bl (of_mem_zip my).1
    have := f _ my; split at this
    · next t =>
      obtain ⟨u, t, e⟩ := (Option.any_eq_true ..).1 t
      have e := beq_iff_eq.1 e
      obtain ⟨g, a, b⟩ := ch t (.tail _ (mem_map_of_mem (mem_of_getElem? pp))) (congrArg (Note.cm o) e)
      cases this; exact ⟨fun _ => ⟨g, mem_scan.2 (.inr (.inr a)), b.trans e⟩, .inl ⟨rfl, g, a, b.trans e⟩⟩
    · obtain ⟨y, fy, t, rfl⟩ := (line_iff on).1 (show X.line o P ys au vr (X.lab o z.b.toHd) m.2 (n, p) = some s from this)
      have st : (⟨n, y.a.j, X.s.fp o y.a, y.text⟩ : Got W) ∈ X.s.sent o P vr z.b := mem_eraseDups.2
        (mem_flatMap.2 ⟨m, Option.mem_toList.2 pa, mem_filterMap.2 ⟨_, t.mem, out_entry on L t pl pp⟩⟩)
      have pk : n.pk = y.a.pk := congrArg Note.pk t.nt
      refine ⟨fun k => ⟨_, mem_scan.2 (.inr (.inl ⟨st, ?_⟩)), rfl⟩, .inr ⟨_, st, rfl, rfl, rfl, fun au' vr' j hj k e => ?_⟩⟩
      · have w : y.own = true := k.elim (fun k => (Bool.and_eq_true_iff.1 k).2) fun k => by simpa [face] using k
        simp [pk, t.own w, by simpa [w] using t.j]
      · have e := (PS.fp_binds c.nc c.num (fc y (mem_of_find?_eq_some fy)) k (t.lt L) (L.lt hj) e).2
        obtain rfl : y.a.j = j := congrArg Adr.j e
        refine ⟨rfl, pk.trans (congrArg Adr.pk e), fun pkOf w => (recv_entry on L t pl pp hj ((congrArg Adr.ek e).trans (by rw [congrArg Adr.pk e]; rfl)) (by rw [congrArg Adr.pk e]; exact w)).imp (fun r => ?_) (⟨p, pp, ·⟩)⟩
        exact mem_eraseDups.2 (mem_flatMap.2 ⟨m, Option.mem_toList.2 pa, mem_filterMap.2 ⟨_, t.mem, r⟩⟩)
  · obtain ⟨u, t, rfl⟩ := a n k
    exact ch t (.head _) (congrArg Prod.fst (cons.inj ((c.shown h dv hd).chg _ k).2.2.1).1).symm
theorem pressed (c : Cx o P D) (c' : Cx o P' D) (L : PS.Law o V.s) (h : BOk Au N Sg D z) {d sd cd en ln dp ls ss}
    (pr : press o P' d sd (V.chkPayee o P' ys) cd en ln q = some (dp, ls, ss)) (dc : devC N'.sc (cd.avk o d sd) q ⊆ D) (fc : ∀ y ∈ ys, fpC o V.s y.a ⊆ D)
    (e : dp.txid = z.b.m o P) : (∀ x ∈ dp.outs.zip ls, Delivered o P V D (cd.avk o d sd) (cd.view o sd) z.b x.1 x.2) ∧ dp.outs.length ≤ ls.length ∧
    ∀ n, dp.chg = some n → ∃ g ∈ V.s.change o P (cd.avk o d sd) (cd.view o sd) z.b, g.nt = atFee n z.b.fee.toNat := by
  cases V; exact PS.pressed c c' L h pr dc fc e; exact pressed1 c c' L h pr dc fc e
variable {Xs : List (Vs W)} {ch ch' : List (Blk W)} {ms ms' : List (Nat × Nat × W × U)} {a : Arch W (Hs.S W)} {spent used}
theorem mem_found {g} : g ∈ foundD o P Xs au vr ch ms ↔ ∃ X ∈ Xs, (∃ b ∈ ch, ∃ y ∈ b.flatten, g ∈ X.scan o P au vr y.1) ∨
    ∃ m ∈ ms, X.s.minted o P au vr m = some g := by
  simp only [foundD, mem_append, mem_flatMap, mem_filterMap]
  exact ⟨fun h => h.elim (fun ⟨b, c, y, d, X, e, f⟩ => ⟨X, e, .inl ⟨b, c, y, d, f⟩⟩) fun ⟨m, c, X, e, f⟩ => ⟨X, e, .inr ⟨m, c, f⟩⟩,
    fun ⟨X, e, h⟩ => h.imp (fun ⟨b, c, y, d, f⟩ => ⟨b, c, y, d, X, e, f⟩) fun ⟨m, c, f⟩ => ⟨m, c, X, e, f⟩⟩
/-- a cache is the scan of a part; parts may be read in any order; no note needs an earlier one -/
theorem found_append {g} : g ∈ foundD o P Xs au vr (ch' ++ ch) (ms' ++ ms) ↔ g ∈ foundD o P Xs au vr ch' ms' ∨ g ∈ foundD o P Xs au vr ch ms := by
  simp only [foundD, flatMap_append, mem_append]; exact or_or_or_comm
theorem found_perm (h : ch ~ ch') (k : ms ~ ms') : foundD o P Xs au vr ch ms ~ foundD o P Xs au vr ch' ms' := (h.flatMap_right _).append (k.flatMap_right _)
/-- with versions of the first kind alone, foundD is found -/
theorem found_inl {l : List (PS W)} : foundD o P (l.map .inl) au vr ch ms = found o P l au vr ch ms := by
  simp only [foundD, found, flatMap_map, filterMap_map]; rfl
variable (N D Xs a ch ms) in
def Held (au vr : W) : Prop := ∀ g ∈ foundD o P Xs au vr ch ms, heldC N.sc (pakV o au vr g.j) g.nt (P.x a.views.length) ⊆ D
variable (hP : P.Ok) (ao : ArchOk o P Hs a) (G : Guard Au N D a.leaves a.views spent used) (fl : Filed o a ch ms)
include hP ao G fl
/-- CREDIT: exactly the found notes that the chain has not spent -/
theorem credit_iff (k : Held D N Xs ch ms a au vr) {n} :
    n ∈ creditD o P Hs Xs au vr a ch ms ↔ (∃ g ∈ foundD o P Xs au vr ch ms, g.nt = n) ∧ ¬ spent n := by
  simp only [creditD, mem_eraseDups, mem_map, mem_filter]
  refine ⟨fun ⟨g, ⟨m, t⟩, e⟩ => ⟨⟨g, m, e⟩, e ▸ ((ao.accept_iff hP G (k g m)).1 t).2.2⟩, fun ⟨⟨g, m, e⟩, s⟩ => ⟨g, ⟨m, ?_⟩, e⟩⟩
  refine (ao.accept_iff hP G (k g m)).2 (and_assoc.1 ⟨?_, e ▸ s⟩)
  obtain ⟨_, _, ⟨b, mb, y, my, t⟩ | ⟨y, my, t⟩⟩ := mem_found.1 m
  · exact let ⟨l, ml, u⟩ := fl.1 b mb; ⟨(Vs.scan_sound hP.on t).1, l, ml, u (mem_flatMap.2 ⟨y, my, (Vs.scan_sound hP.on t).2⟩)⟩
  · obtain ⟨rfl, t⟩ := (minted_iff hP.on).1 t
    exact ⟨rfl, by rw [Note.cm, t]; exact fl.2 y my⟩
omit hP in
/-- RESTORE. The txid of a press (dials P') is on the chain, mined under rules Q. Every copy that holds (avk, vr) credits the fee note and
    what was shown as kept; every copy of an account whose address has the fingerprint shown credits its note, unless the KEM fails on that
    address and the line's one coin; until spent. -/
theorem restore {Q HQ AQ} {NQ : Slot o Q HQ} (c : Cx o P D) (c' : Cx o P' D) (cq : Cx o Q D) (L : PS.Law o V.s) (mx : V ∈ Xs) (h : BOk AQ NQ Sg D z)
    (mz : ∃ b ∈ ch, ∃ y ∈ b.flatten, y.1 = z.b) {d sd cd en ln dp ls ss}
    (pr : press o P' d sd (V.chkPayee o P' ys) cd en ln q = some (dp, ls, ss)) (dc : devC N'.sc (cd.avk o d sd) q ⊆ D)
    (fc : ∀ y ∈ ys, fpC o V.s y.a ⊆ D) (e : dp.txid = z.b.m o Q) :
    let Cr au vr n := Held D N Xs ch ms a au vr → n ∈ creditD o P Hs Xs au vr a ch ms ∨ spent n
    (∀ n, dp.chg = some n → Cr (cd.avk o d sd) (cd.view o sd) (atFee n z.b.fee.toNat)) ∧ dp.outs.length ≤ ls.length ∧ ∀ x ∈ dp.outs.zip ls,
      (x.2.kept = true ∨ x.2.first = false → Cr (cd.avk o d sd) (cd.view o sd) x.1) ∧ ∀ au vr j, V.s.has j = true → fpC o V.s (V.adr o P au vr j) ⊆ D →
        x.2.fp = V.s.fp o (V.adr o P au vr j) → Cr au vr x.1 ∨ ∃ p : Nat, z.b.pairs[p]? = some (x.1.cm o, x.1.psi) ∧
          V.Bad o (V.s.key o vr 0 0) j (V.s.key o (cd.view o sd) 1 0) x.2.fp (x.1.cm o) p z.b.toHd := by
  intro Cr
  obtain ⟨b, mb, y, my, ey⟩ := mz
  obtain ⟨p1, p2, p3⟩ := pressed cq c' L h pr dc fc e
  obtain ⟨v, rfl⟩ := c.par cq
  have f {au vr n} (g) (m : g ∈ V.scan o P au vr z.b) (e : g.nt = n) : Cr au vr n := fun k => (Classical.em _).symm.imp_left fun s =>
    (credit_iff c.ok ao G fl k).2 ⟨⟨g, mem_found.2 ⟨V, mx, .inl ⟨b, mb, y, my, ey ▸ m⟩⟩, e⟩, s⟩
  refine ⟨fun n k => let ⟨g, m, e⟩ := p3 n k; f g (Vs.mem_scan.2 (.inr (.inr m))) e, p2, fun x m => ⟨fun k => let ⟨g, m, e⟩ := (p1 x m).1 k; f g m e,
    fun au vr j hj k e => ?_⟩⟩
  obtain ⟨u, _⟩ | ⟨g, _, u, _, _, t⟩ := (p1 x m).2
  · exact (c.nc.ne (k (.head _)) (e.symm.trans u)).elim
  · exact ((t au vr j hj k e).2.2 (fun j _ => some ((pakV o au vr j).pk o P)) (congrArg some Vs.adr_pk.symm)).imp_left fun r => f g (Vs.mem_scan.2 (.inl r)) u
/-- a listed mint to an own mint address is credited until spent -/
theorem restore_mint (mx : V ∈ Xs) {m} (mm : m ∈ ms) (k : Held D N Xs ch ms a au vr) : let n := (V.s.mint o P au vr m).nt
    kOf (val o) n.rcm n.pk = m.2.2.1 → n ∈ creditD o P Hs Xs au vr a ch ms ∨ spent n := fun e => (Classical.em _).symm.imp_left fun s =>
  (credit_iff hP ao G fl k).2 ⟨⟨_, mem_found.2 ⟨V, mx, .inr ⟨m, mm, (minted_iff hP.on).2 ⟨rfl, e⟩⟩⟩, rfl⟩, s⟩
omit hP ao G fl
/-- X.build is the build of the underlying Core and a memo of the shape's length, which the device passes -/
theorem build_spec {full low live x r p} (h : X.build o P Au full low live au vr x r = some (p, ys)) : ∃ ck j rq p0 m,
    X.s.req o P full au vr x r = some (ck, j, ys, rq) ∧ ChainCircuits.build o P Au low live (fun a => pakV o au vr a.2) x rq r.z [] r.lane = some p0 ∧
    p = p0.withMemo m ∧ m.length = 3 + X.s.wide * slots P full p.q.hd ys.length ∧ m.length ≤ 32768 ∧ (X.chk o P ys au vr p.q).isSome = true := by
  simp only [build, Option.bind_eq_bind, Option.bind_eq_some_iff, gd, Option.pure_def, Option.some.injEq, Prod.mk.injEq, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨ck, j, _, rq⟩, a, p0, b, m, _, _, ⟨⟨c, d⟩, e⟩, rfl, rfl⟩ := h
  exact ⟨ck, j, rq, p0, m, a, b, rfl, d, c, e⟩
/-- SHOW prints an address that Scan serves -/
theorem shw_spec (on : ∀ c, P.off c = false) {d sd c en j r} (h : X.shw o P d sd c en j = some r) : en = c.tag o d sd ∧ X.s.has j = true ∧
    r = (X.adr o P (c.avk o d sd) (c.view o sd) j, X.s.fp o (X.adr o P (c.avk o d sd) (c.view o sd) j)) := by
  simp only [shw, Card.ok, on, Bool.false_or, Bool.and_eq_true, beq_iff_eq, Option.ite_none_right_eq_some, Option.some.injEq] at h
  exact ⟨h.1.1, h.1.2, h.2.symm⟩
/-- wire forms: parsing inverts printing, and a string has one reading -/
theorem getA_put (L : PS.Law o X.s) {a} (b : a.j < 2 ^ 128) (j : X.s.has (a.j % 2 ^ 127) = true) (l : a.ek.length = X.le + 1) : X.getA o (X.s.putA o a) = some a := by
  have e : X.un (o.num (a.j + 2 ^ 128 * (X.s.un (X.s.fp o a) % 2 ^ 128) : Nat)) % 2 ^ 128 = a.j := by rw [un' L _ (by omega)]; omega
  rw [putA, getA, e]; exact Option.filter_eq_some_iff.2 ⟨rfl, by simp only [j, l, putA, beq_self_eq_true, Bool.and_self]⟩
theorem put_getA {l a} (h : X.getA o l = some a) : X.s.putA o a = l ∧ X.s.has (a.j % 2 ^ 127) = true ∧ a.ek.length = X.le + 1 := by
  unfold getA at h; split at h; swap; cases h
  obtain ⟨⟨⟩, u⟩ := Option.filter_eq_some_iff.1 h
  simp only [Bool.and_eq_true, beq_iff_eq] at u; exact ⟨u.2, u.1⟩
theorem getY_put (L : PS.Law o X.s) {y : Payee W} (u : y.a.j < 2 ^ 128) (j : X.s.has (y.a.j % 2 ^ 127) = true) (l : y.a.ek.length = X.le + 1) (t : y.text.length = X.t) :
    X.getY o (X.s.putY o y) = some y := by
  obtain ⟨a, s, r, b⟩ := y
  have := un' L b.toNat (by cases b <;> decide)
  simp only [getY, putY, this, drop_left' t, take_left' t, getA_put L u j l]; cases b <;> simp [Option.filter]
theorem put_getY {l y} (h : X.getY o l = some y) : X.s.putY o y = l := by
  unfold getY at h; split at h; swap; cases h
  obtain ⟨h, u⟩ := Option.filter_eq_some_iff.1 h
  obtain ⟨a, b, rfl⟩ := Option.map_eq_some_iff.1 h
  rw [putY, beq_iff_eq.1 u, (put_getA b).1, take_append_drop]
theorem getYs_put (L : PS.Law o X.s) (h : ∀ y ∈ ys, y.a.j < 2 ^ 128 ∧ X.s.has (y.a.j % 2 ^ 127) = true ∧ y.a.ek.length = X.le + 1 ∧ y.text.length = X.t) :
    X.getYs o (ys.flatMap (X.s.putY o)) = some ys := by
  have w : ∀ e ∈ ys.map (X.s.putY o), e.length = X.t + X.le + 5 := forall_mem_map.2 fun y m => by simp [putY, putA, (h y m).2.2]; omega
  rw [getYs, flatMap_def, chunks_flat (by omega) w, length_flatten, map_congr_left w, map_const', sum_replicate_nat, Nat.mul_mod_left, ite_eq_left rfl]
  refine mapM_zip.2 ⟨by simp, fun x m => ?_⟩
  rw [zip_map_left, ← map_id ys, zip_map'] at m
  obtain ⟨_, m1, rfl⟩ := mem_map.1 m; obtain ⟨y, my, rfl⟩ := mem_map.1 m1
  exact let ⟨a, b, c, d⟩ := h y my; getY_put L a b c d
/-- the byte instances meet the laws, for any KEM code -/
theorem law_bytes {o : Ops W4} (e : o.num = numW) {ver lc le t K} (v : ver < 128) (g0 : 0 < le) : PS.Law o (pdB ver lc le t K).s :=
  let L := PS.law_bytes e (t := t) (K := K.s) g0; ⟨L.xor, L.un, g0, v⟩
theorem lawPd {o : Ops W4} (e : o.num = numW) (K) : PS.Law o (pd49 K).s ∧ PS.Law o (pd74 K).s := ⟨law_bytes e (by decide) (by decide), law_bytes e (by decide) (by decide)⟩
#print axioms LedgerRules.ChainCircuits.PD.restore
#print axioms LedgerRules.ChainCircuits.PD.credit_iff
#print axioms LedgerRules.ChainCircuits.PD.restore_mint
#print axioms LedgerRules.ChainCircuits.PD.keepsBy
#print axioms LedgerRules.ChainCircuits.PD.getYs_put
#print axioms LedgerRules.ChainCircuits.PD.lawPd
end LedgerRules.ChainCircuits.PD
