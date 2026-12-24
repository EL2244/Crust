import LedgerRules.StaticMemoBinding
import LedgerRules.SafeAcct
import LedgerRules.LivePack
/-! The static memo on the recursive design: what a press shows and a chain mines is found and credited from keys and chain; codec; byte instance. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace LedgerRules.ChainCircuits.PS
open List Safe
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {X : PS W} {D : List (Call W)} {Au : Auth} {N : Slot o P Hs}
  {Sg : W × W → Prop} {z : WB W} {q : SReq W} {ys : List (Payee W)} {au vr : W} {P' : Par} {Hs' : Hist} {N' : Slot o P' Hs'}
theorem sign_cls (on : ∀ c, P.off c = false) {chk sd r} (h : sign o P Au chk sd q = some r) : ∀ x ∈ q.cells, x.blinds.length = P.C := by
  have := all_eq_true.1 (Option.ite_none_right_eq_some.1 h).1 (.dSome, _) (by simp only [SReq.cks, mem_cons]; repeat first | exact .inl rfl | apply Or.inr)
  simp only [on, Bool.false_or, Bool.and_eq_true, all_eq_true, beq_iff_eq] at this; exact this.2
/-- the pair mined at an output's place is the device's (cm, pad); the device may hold other dials P' -/
theorem place (c : Cx o P D) (h : BOk Au N Sg D z) (dv : Dev o P D (q.tau.getD au) q (cellKs o P' (q.tau.getD au))) (hd : q.hd = z.b.toHd)
    (dc : devC N'.sc au q ⊆ D) (bl : ∀ x ∈ q.cells, x.blinds.length = P'.C) {n p} (m : (n, p) ∈ q.outsAt P') : z.b.pairs[p]? = some (n.cm o, n.psi) ∧ p < 2 ^ 64 := by
  simp only [SReq.outsAt, mem_flatMap, mem_map, mem_filter, mem_zipIdx_iff_getElem?, Prod.mk.injEq, Bool.and_eq_true, beq_iff_eq,
    Option.isNone_iff_eq_none] at m
  obtain ⟨⟨x, j⟩, ex, ⟨y, i⟩, ⟨ea, v, s⟩, rfl, rfl⟩ := m
  obtain ⟨lt, a, _, _, rk⟩ := c.press_cell h dv hd ex
  have eC := congrArg length (c.rk ((dv.cell j x ex).2.1 (.head _)) ((h.v _ lt).2.2.1 (by simp [callsV])) rk).2
  rw [length_map, length_map, h.plen lt, bl x (mem_of_getElem? ex)] at eC; rw [eC]
  have ac : actC N'.sc (hOf o (q.tau.getD au) x i) y ⊆ D := fun _ w => dc (by
    simp only [devC, cellC, mem_append, mem_flatMap]
    exact .inl (.inr ⟨x, mem_of_getElem? ex, .inl (.inr ⟨(y, i), mem_zipIdx_iff_getElem?.2 ea, w⟩)⟩))
  dsimp only at *
  generalize q.lo + j = k at *
  have a := congrArg (·[i]?) a
  simp only [cellKs, WB.ks] at a
  rw [getElem?_append_left (by simpa using (List.getElem?_eq_some_iff.1 ea).1)] at a
  simp only [getElem?_map, getElem?_zipIdx, ea, Option.map_some, Nat.zero_add, actKey, actC, v, s, Bool.false_eq_true, ite_false] at a ac
  obtain ⟨g, eg, a⟩ := Option.map_eq_some_iff.1 a.symm
  split at a; swap; cases a
  rename_i on
  have pk := h.cell lt (a := ⟨g.1.2, (z.vw k).rho, g.2⟩) (mem_filterMap.2 ⟨g, mem_of_getElem? eg, ite_eq_left on⟩)
  have e1 := (getElem?_zip_eq_some.1 eg).1
  have ic : i < P.C := WB.glen (o := o) (z := z) k ▸ (List.getElem?_eq_some_iff.1 e1).1
  simp only [WB.x, Body.vpub, getElem?_map, getElem?_range ic, Option.map_some, Option.some.injEq] at e1
  split at e1; swap; rw [← e1] at on; cases on
  rename_i u pr
  unfold AP.key at a
  split at a; cases a
  split at a; cases a
  rename_i n1 n2
  obtain ⟨e0, e2, _⟩ := pk.out c (by rw [AP.out, Bool.eq_false_of_ne_true n1, Bool.eq_false_of_ne_true n2]; rfl)
  have a := (Key.out.inj a).1
  have := (List.getElem?_eq_some_iff.1 pr).1; have := h.count; have := c.ok.sum.2
  refine ⟨pr.trans (congrArg some ((congrArg Prod.snd e1).trans ?_)), by omega⟩
  exact Prod.ext (e0.trans a) (e2.trans (c.cm (pk.pos (.head _)) (ac (.tail _ (.head _))) a).2.1)
theorem zip_lines {α β γ} {f : β → β} {l : List (α × γ)} {m r : List β} (e : m.length = l.length) {x} (h : x ∈ (l.map (·.1)).zip ((m ++ r).map f)) :
    ∃ y ∈ l.zip m, x = (y.1.1, f y.2) := by
  rw [map_append, ← append_nil (map _ l), zip_append (by simp [e]), zip_map] at h
  obtain ⟨y, a, b⟩ := mem_map.1 (by simpa only [zip_nil_left, append_nil] using h); exact ⟨y, a, b.symm⟩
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
variable (o P X D) in
/-- What a line promises of body b. Kept, or not marked first (the screen says: to this account): the account finds the note, with no KEM. Else the payer's Sent has it, and so has the Scan
    of any account whose address has the fingerprint shown, with this text, unless the KEM fails on that key and coin. -/
def Delivered (au vr : W) (b : Body W) (n : Note W) (l : ChainCircuits.Shown W) : Prop :=
  (l.kept = true ∨ l.first = false → ∃ g ∈ X.scan o P au vr b, g.nt = n) ∧ (l.fp = zero o ∧ (∃ g ∈ X.change o P au vr b, g.nt = n) ∨
    ∃ g ∈ X.sent o P vr b, g.nt = n ∧ g.fp = l.fp ∧ o.H DomainTagNumber.stx g.text = l.text ∧ ∀ au' vr' j, let a := X.adr o P au' vr' j; let ik := X.key o vr' 0 0
      X.has j = true → fpC o X a ⊆ D → l.fp = X.fp o a → g.j = j ∧ n.pk = a.pk ∧ ∀ pkOf, pkOf j a.pk = some a.pk → g ∈ X.incoming o P ik pkOf b ∨
        ∃ p : Nat, b.pairs[p]? = some (n.cm o, n.psi) ∧ X.Fails (X.dk o ik (X.scope o ik j)) (o.H DomainTagNumber.sm [X.key o vr 1 0, l.fp, n.cm o, o.num p]))
/-- No strand. A valid body has the txid of a press, made under any dials; hosts, provers and co-payers are arbitrary. -/
theorem pressed (c : Cx o P D) (c' : Cx o P' D) (L : Law o X) (h : BOk Au N Sg D z) {d sd cd en ln dp ls ss}
    (pr : press o P' d sd (X.chk o P' ys) cd en ln q = some (dp, ls, ss)) (dc : devC N'.sc (cd.avk o d sd) q ⊆ D) (fc : ∀ y ∈ ys, fpC o X y.a ⊆ D)
    (e : dp.txid = z.b.m o P) : (∀ x ∈ dp.outs.zip ls, Delivered o P X D (cd.avk o d sd) (cd.view o sd) z.b x.1 x.2) ∧ dp.outs.length ≤ ls.length ∧
    ∀ n, dp.chg = some n → ∃ g ∈ X.change o P (cd.avk o d sd) (cd.view o sd) z.b, g.nt = atFee n z.b.fee.toNat := by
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
  have ch {u y} (t : X.mine o P au vr z.b.toHd = some u) (s : y ∈ (z.b.cmF, atFee u.2.1 z.b.fee.toNat) :: z.b.pairs.map fun g => (g.1, u.2.2 g.2))
      (r : y.2.cm o = y.1) : ∃ g ∈ X.change o P au vr z.b, g.nt = y.2 :=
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
    · obtain ⟨y, fy, t, rfl⟩ := (line_iff on).1 (show X.line o P ys au vr m.2 (n, p) = some s from this)
      have st : (⟨n, y.a.j, X.fp o y.a, y.text⟩ : Got W) ∈ X.sent o P vr z.b := mem_eraseDups.2
        (mem_flatMap.2 ⟨m, Option.mem_toList.2 pa, mem_filterMap.2 ⟨_, t.mem, out_entry on L t pl pp⟩⟩)
      have pk : n.pk = y.a.pk := congrArg Note.pk t.nt
      refine ⟨fun k => ⟨_, mem_scan.2 (.inr (.inl ⟨st, ?_⟩)), rfl⟩, .inr ⟨_, st, rfl, rfl, rfl, fun au' vr' j hj k e => ?_⟩⟩
      · have w : y.own = true := k.elim (fun k => (Bool.and_eq_true_iff.1 k).2) fun k => by simpa [face] using k
        simp [pk, t.own w, by simpa [w] using t.j]
      · have e := (fp_binds c.nc c.num (fc y (mem_of_find?_eq_some fy)) k (t.lt L) (L.lt hj) e).2
        obtain rfl : y.a.j = j := congrArg Adr.j e
        refine ⟨rfl, pk.trans (congrArg Adr.pk e), fun pkOf w => (recv_entry on L t pl pp hj ((congrArg Adr.ek e).trans (by rw [congrArg Adr.pk e]; rfl)) (by rw [congrArg Adr.pk e]; exact w)).imp (fun r => ?_) (⟨p, pp, ·⟩)⟩
        exact mem_eraseDups.2 (mem_flatMap.2 ⟨m, Option.mem_toList.2 pa, mem_flatMap.2 ⟨_, t.mem, mem_filterMap.2 ⟨_, mem_range.2 (Nat.mod_lt _ L.g), r⟩⟩⟩)
  · obtain ⟨u, t, rfl⟩ := a n k
    exact ch t (.head _) (congrArg Prod.fst (cons.inj ((c.shown h dv hd).chg _ k).2.2.1).1).symm
variable {Xs : List (PS W)} {ch ch' : List (Blk W)} {ms ms' : List (Nat × Nat × W × U)} {a : Arch W (Hs.S W)} {spent used}
theorem mem_found {g} : g ∈ found o P Xs au vr ch ms ↔ ∃ X ∈ Xs, (∃ b ∈ ch, ∃ y ∈ b.flatten, g ∈ X.scan o P au vr y.1) ∨
    ∃ m ∈ ms, X.minted o P au vr m = some g := by
  simp only [found, mem_append, mem_flatMap, mem_filterMap]
  exact ⟨fun h => h.elim (fun ⟨b, c, y, d, X, e, f⟩ => ⟨X, e, .inl ⟨b, c, y, d, f⟩⟩) fun ⟨m, c, X, e, f⟩ => ⟨X, e, .inr ⟨m, c, f⟩⟩,
    fun ⟨X, e, h⟩ => h.imp (fun ⟨b, c, y, d, f⟩ => ⟨b, c, y, d, X, e, f⟩) fun ⟨m, c, f⟩ => ⟨m, c, X, e, f⟩⟩
/-- a cache is the scan of a part; parts may be read in any order; no note needs an earlier one -/
theorem found_append {g} : g ∈ found o P Xs au vr (ch' ++ ch) (ms' ++ ms) ↔ g ∈ found o P Xs au vr ch' ms' ∨ g ∈ found o P Xs au vr ch ms := by
  simp only [found, flatMap_append, mem_append]; exact or_or_or_comm
theorem found_perm (h : ch ~ ch') (k : ms ~ ms') : found o P Xs au vr ch ms ~ found o P Xs au vr ch' ms' := (h.flatMap_right _).append (k.flatMap_right _)
variable (o) in
def Filed (a : Arch W (Hs.S W)) (ch : List (Blk W)) (ms : List (Nat × Nat × W × U)) : Prop :=
  (∀ b ∈ ch, ∃ l ∈ a.leaves, b.leaves ⊆ l) ∧ ∀ m ∈ ms, ∃ l ∈ a.leaves, mintCm o m.2 ∈ l
theorem Filed.push (h : Filed o a ch ms) {b s} (e : apply o P Hs a.st b (ms'.map (mintCm o ·.2)) = .ok s) :
    Filed o (a.push o P Hs b (ms'.map (mintCm o ·.2))) (b :: ch) (ms' ++ ms) := by
  unfold Arch.push; rw [e]
  exact ⟨forall_mem_cons.2 ⟨⟨_, mem_append_right _ (.head _), subset_append_left ..⟩, fun b m => let ⟨l, u, v⟩ := h.1 b m; ⟨l, mem_append_left _ u, v⟩⟩,
    forall_mem_append.2 ⟨fun _ m => ⟨_, mem_append_right _ (.head _), mem_append_right _ (mem_map_of_mem m)⟩,
      fun b m => let ⟨l, u, v⟩ := h.2 b m; ⟨l, mem_append_left _ u, v⟩⟩⟩
theorem filed_chain {s} (h : Chain o P Hs ch s) : Filed o (arch o P Hs ch) ch [] :=
  ⟨fun b m => ⟨_, by rw [h.arch.2.2]; simpa [leaves] using ⟨b, m, rfl⟩, Subset.refl _⟩, nofun⟩
theorem minted_iff (on : ∀ c, P.off c = false) {m g} : X.minted o P au vr m = some g ↔ X.mint o P au vr m = g ∧ kOf (val o) g.nt.rcm g.nt.pk = m.2.2.1 := by
  simp [minted, Option.filter_eq_some_iff, on]
variable (N D Xs a ch ms) in
def Held (au vr : W) : Prop := ∀ g ∈ found o P Xs au vr ch ms, heldC N.sc (pakV o au vr g.j) g.nt (P.x a.views.length) ⊆ D
variable (hP : P.Ok) (ao : ArchOk o P Hs a) (G : Guard Au N D a.leaves a.views spent used) (fl : Filed o a ch ms)
include hP ao G fl
/-- CREDIT: exactly the found notes that the chain has not spent -/
theorem credit_iff (k : Held D N Xs ch ms a au vr) {n} :
    n ∈ credit o P Hs Xs au vr a ch ms ↔ (∃ g ∈ found o P Xs au vr ch ms, g.nt = n) ∧ ¬ spent n := by
  simp only [credit, mem_eraseDups, mem_map, mem_filter]
  refine ⟨fun ⟨g, ⟨m, t⟩, e⟩ => ⟨⟨g, m, e⟩, e ▸ ((ao.accept_iff hP G (k g m)).1 t).2.2⟩, fun ⟨⟨g, m, e⟩, s⟩ => ⟨g, ⟨m, ?_⟩, e⟩⟩
  refine (ao.accept_iff hP G (k g m)).2 (and_assoc.1 ⟨?_, e ▸ s⟩)
  obtain ⟨_, _, ⟨b, mb, y, my, t⟩ | ⟨y, my, t⟩⟩ := mem_found.1 m
  · exact let ⟨l, ml, u⟩ := fl.1 b mb; ⟨(scan_sound hP.on t).1, l, ml, u (mem_flatMap.2 ⟨y, my, (scan_sound hP.on t).2⟩)⟩
  · obtain ⟨rfl, t⟩ := (minted_iff hP.on).1 t
    exact ⟨rfl, by rw [Note.cm, t]; exact fl.2 y my⟩
omit hP in
/-- RESTORE. The txid of a press (dials P') is on the chain, mined under rules Q. Every copy that holds (avk, vr) credits the fee note and
    what was shown as kept; every copy of an account whose address has the fingerprint shown credits its note; until spent. -/
theorem restore {Q HQ AQ} {NQ : Slot o Q HQ} (c : Cx o P D) (c' : Cx o P' D) (cq : Cx o Q D) (L : Law o X) (mx : X ∈ Xs) (h : BOk AQ NQ Sg D z)
    (mz : ∃ b ∈ ch, ∃ y ∈ b.flatten, y.1 = z.b) {d sd cd en ln dp ls ss}
    (pr : press o P' d sd (X.chk o P' ys) cd en ln q = some (dp, ls, ss)) (dc : devC N'.sc (cd.avk o d sd) q ⊆ D)
    (fc : ∀ y ∈ ys, fpC o X y.a ⊆ D) (e : dp.txid = z.b.m o Q) :
    let Cr au vr n := Held D N Xs ch ms a au vr → n ∈ credit o P Hs Xs au vr a ch ms ∨ spent n
    (∀ n, dp.chg = some n → Cr (cd.avk o d sd) (cd.view o sd) (atFee n z.b.fee.toNat)) ∧ dp.outs.length ≤ ls.length ∧ ∀ x ∈ dp.outs.zip ls,
      (x.2.kept = true ∨ x.2.first = false → Cr (cd.avk o d sd) (cd.view o sd) x.1) ∧ ∀ au vr j, X.has j = true → fpC o X (X.adr o P au vr j) ⊆ D →
        x.2.fp = X.fp o (X.adr o P au vr j) → Cr au vr x.1 ∨ ∃ p : Nat, z.b.pairs[p]? = some (x.1.cm o, x.1.psi) ∧
          X.Fails (X.dk o (X.key o vr 0 0) (X.scope o (X.key o vr 0 0) j)) (o.H DomainTagNumber.sm [X.key o (cd.view o sd) 1 0, x.2.fp, x.1.cm o, o.num p]) := by
  intro Cr
  obtain ⟨b, mb, y, my, ey⟩ := mz
  obtain ⟨p1, p2, p3⟩ := pressed cq c' L h pr dc fc e
  obtain ⟨v, rfl⟩ := c.par cq
  have f {au vr n} (g) (m : g ∈ X.scan o P au vr z.b) (e : g.nt = n) : Cr au vr n := fun k => (Classical.em _).symm.imp_left fun s =>
    (credit_iff c.ok ao G fl k).2 ⟨⟨g, mem_found.2 ⟨X, mx, .inl ⟨b, mb, y, my, ey ▸ m⟩⟩, e⟩, s⟩
  refine ⟨fun n k => let ⟨g, m, e⟩ := p3 n k; f g (mem_scan.2 (.inr (.inr m))) e, p2, fun x m => ⟨fun k => let ⟨g, m, e⟩ := (p1 x m).1 k; f g m e,
    fun au vr j hj k e => ?_⟩⟩
  obtain ⟨u, _⟩ | ⟨g, _, u, _, _, t⟩ := (p1 x m).2
  · exact (c.nc.ne (k (.head _)) (e.symm.trans u)).elim
  · exact ((t au vr j hj k e).2.2 (fun j _ => some ((pakV o au vr j).pk o P)) rfl).imp_left fun r => f g (mem_scan.2 (.inl r)) u
/-- a listed mint to an own mint address is credited until spent -/
theorem restore_mint (mx : X ∈ Xs) {m} (mm : m ∈ ms) (k : Held D N Xs ch ms a au vr) : let n := (X.mint o P au vr m).nt
    kOf (val o) n.rcm n.pk = m.2.2.1 → n ∈ credit o P Hs Xs au vr a ch ms ∨ spent n := fun e => (Classical.em _).symm.imp_left fun s =>
  (credit_iff hP ao G fl k).2 ⟨⟨_, mem_found.2 ⟨X, mx, .inr ⟨m, mm, (minted_iff hP.on).2 ⟨rfl, e⟩⟩⟩, rfl⟩, s⟩
omit hP ao G fl
/-- X.build is the build of the underlying Core and a memo of the shape's length, which the device passes -/
theorem build_spec {full low live x r p} (h : X.build o P Au full low live au vr x r = some (p, ys)) : ∃ ck j rq p0 m,
    X.req o P full au vr x r = some (ck, j, ys, rq) ∧ ChainCircuits.build o P Au low live (fun a => pakV o au vr a.2) x rq r.z [] r.lane = some p0 ∧
    p = p0.withMemo m ∧ m.length = 3 + X.wide * slots P full p.q.hd ys.length ∧ m.length ≤ 32768 ∧ (X.chk o P ys au vr p.q).isSome = true := by
  simp only [build, Option.bind_eq_bind, Option.bind_eq_some_iff, gd, Option.pure_def, Option.some.injEq, Prod.mk.injEq, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨ck, j, _, rq⟩, a, p0, b, m, _, _, ⟨⟨c, d⟩, e⟩, rfl, rfl⟩ := h
  exact ⟨ck, j, rq, p0, m, a, b, rfl, d, c, e⟩
/-- SHOW prints an address that Scan serves -/
theorem shw_spec (on : ∀ c, P.off c = false) {d sd c en j r} (h : X.shw o P d sd c en j = some r) : en = c.tag o d sd ∧ X.has j = true ∧
    r = (X.adr o P (c.avk o d sd) (c.view o sd) j, X.fp o (X.adr o P (c.avk o d sd) (c.view o sd) j)) := by
  simp only [shw, Card.ok, on, Bool.false_or, Bool.and_eq_true, beq_iff_eq, Option.ite_none_right_eq_some, Option.some.injEq] at h
  exact ⟨h.1.1, h.1.2, h.2.symm⟩
/-- wire forms: parsing inverts printing, and a string has one reading -/
theorem getA_put (L : Law o X) {a} (b : a.j < 2 ^ 128) (j : X.has (a.j % 2 ^ 127) = true) (l : a.ek.length = X.len + 1) : X.getA o (X.putA o a) = some a := by
  have e : X.un (o.num (a.j + 2 ^ 128 * (X.un (X.fp o a) % 2 ^ 128) : Nat)) % 2 ^ 128 = a.j := by rw [L.un _ (by omega)]; omega
  rw [putA, getA, e]; exact Option.filter_eq_some_iff.2 ⟨rfl, by simp only [j, l, putA, beq_self_eq_true, Bool.and_self]⟩
theorem put_getA {l a} (h : X.getA o l = some a) : X.putA o a = l ∧ X.has (a.j % 2 ^ 127) = true ∧ a.ek.length = X.len + 1 := by
  unfold getA at h; split at h; swap; cases h
  obtain ⟨⟨⟩, u⟩ := Option.filter_eq_some_iff.1 h
  simp only [Bool.and_eq_true, beq_iff_eq] at u; exact ⟨u.2, u.1⟩
theorem getY_put (L : Law o X) {y : Payee W} (u : y.a.j < 2 ^ 128) (j : X.has (y.a.j % 2 ^ 127) = true) (l : y.a.ek.length = X.len + 1) (t : y.text.length = X.t) :
    X.getY o (X.putY o y) = some y := by
  obtain ⟨a, s, r, b⟩ := y
  have := L.un b.toNat (by cases b <;> decide)
  simp only [getY, putY, this, drop_left' t, take_left' t, getA_put L u j l]; cases b <;> simp [Option.filter]
theorem put_getY {l y} (h : X.getY o l = some y) : X.putY o y = l := by
  unfold getY at h; split at h; swap; cases h
  obtain ⟨h, u⟩ := Option.filter_eq_some_iff.1 h
  obtain ⟨a, b, rfl⟩ := Option.map_eq_some_iff.1 h
  rw [putY, beq_iff_eq.1 u, (put_getA b).1, take_append_drop]
theorem getYs_put (L : Law o X) (h : ∀ y ∈ ys, y.a.j < 2 ^ 128 ∧ X.has (y.a.j % 2 ^ 127) = true ∧ y.a.ek.length = X.len + 1 ∧ y.text.length = X.t) :
    X.getYs o (ys.flatMap (X.putY o)) = some ys := by
  have w : ∀ e ∈ ys.map (X.putY o), e.length = X.t + X.len + 5 := forall_mem_map.2 fun y m => by simp [putY, putA, (h y m).2.2]; omega
  rw [getYs, flatMap_def, chunks_flat (by omega) w, length_flatten, map_congr_left w, map_const', sum_replicate_nat, Nat.mul_mod_left, ite_eq_left rfl]
  refine mapM_zip.2 ⟨by simp, fun x m => ?_⟩
  rw [zip_map_left, ← map_id ys, zip_map'] at m
  obtain ⟨_, m1, rfl⟩ := mem_map.1 m; obtain ⟨y, my, rfl⟩ := mem_map.1 m1
  exact let ⟨a, b, c, d⟩ := h y my; getY_put L a b c d
/-- the byte instance meets the laws, for any KEM code -/
theorem law_bytes {o : Ops W4} (e : o.num = numW) {g t K} (g0 : 0 < g) : Law o (psB g t K) := by
  refine ⟨fun a k => by simp [psB, W4.xr, UInt64.xor_assoc], fun k l => ?_, g0, show 1 < 128 by decide⟩
  rw [e, show numW k = .ofNat k from congrArg W4.ofNat (by omega)]; exact W4.toNat_ofNat l
#print axioms restore
#print axioms one_reading
#print axioms keeps
#print axioms law_bytes
end LedgerRules.ChainCircuits.PS
