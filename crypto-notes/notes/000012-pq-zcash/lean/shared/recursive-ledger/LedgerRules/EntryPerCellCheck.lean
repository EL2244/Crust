import LedgerRules.EntryPerCellMemo
import LedgerRules.EitherVersionEnd
import LedgerRules.RecursivePayComplete
/-! One entry a cell: what the check gives, delivery, the end, shape. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace LedgerRules.ChainCircuits.Vs
open List Safe Safe.Fam PS
section
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {V : Vs W} {D : List (Safe.Call W)} {Au : Auth} {N : Slot o P Hs}
  {Sg : W × W → Prop} {z : WB W} {q : SReq W} {ys : List (Payee W)} {au vr : W} {P' : Par} {Hs' : Hist} {N' : Slot o P' Hs'}
theorem chk_iff (on : ∀ c, P.off c = false) {ys au vr q ls} : V.chk o P ys au vr q = some ls ↔ ∃ m l, V.s.parse o q.hd.memo = some m ∧ q.plain = true ∧
    (∀ n, q.chg o P = some n → ∃ y, V.s.mine o P au vr q.hd = some y ∧ y.2.1 = n) ∧ l.length = (q.outsAt P).length ∧
    (∀ x ∈ (q.outsAt P).zip l, if V.s.isMine o P au vr q.hd x.1.1 then x.2 = kept o else if void o P x.1.1 then x.2 = blank o else
      V.line o P ys au vr q.hd m.2 x.1 = some x.2) ∧ ls = l ++ (q.chg o P).toList.map fun _ => kept o := by
  simp only [chk, on, Option.bind_eq_bind, Option.bind_eq_some_iff, gd, mapM_zip, Option.pure_def, Option.some.injEq,
    Bool.false_or, Option.all_eq_true, Option.any_eq_true, beq_iff_eq, Bool.and_eq_true]
  have k {a b : Prop} [Decidable a] [Decidable b] {s t u : ChainCircuits.Shown W} {w} : (if a then some s else if b then some t else w) = some u ↔
    if a then u = s else if b then u = t else w = some u := by split; exact ⟨fun h => (Option.some.inj h).symm, fun h => h ▸ rfl⟩; split; exact ⟨fun h => (Option.some.inj h).symm, fun h => h ▸ rfl⟩; rfl
  exact ⟨fun ⟨m, a, _, ⟨b, c⟩, l, ⟨d, e⟩, g⟩ => ⟨m, l, a, b, c, d, fun x u => k.1 (e x u), g.symm⟩,
    fun ⟨m, l, a, b, c, d, e, g⟩ => ⟨m, a, (), ⟨b, c⟩, l, ⟨d, fun x u => k.2 (e x u)⟩, g.symm⟩⟩
theorem chk_len (on : ∀ c, P.off c = false) {ls} (h : V.chk o P ys au vr q = some ls) : ls.length = (q.paid o P).length := by
  obtain ⟨_, _, _, _, _, a, _, rfl⟩ := (chk_iff on).1 h
  simp [SReq.paid, a, ← outsAt_fst (P := P) q]
theorem line_own (on : ∀ c, P.off c = false) {h es x s} (hl : V.line o P ys au vr h es x = some s) (k : s.kept = true) : ∃ y ∈ ys, x.1.pk = (pakV o au vr y.a.j).pk o P := by
  cases V
  · obtain ⟨u, f, t, rfl⟩ := (PS.line_iff on).1 hl; exact ⟨u, mem_of_find?_eq_some f, (congrArg Note.pk t.nt).trans (t.own k)⟩
  · obtain ⟨u, f, t, rfl⟩ := (PD.line_iff on).1 hl; exact ⟨u, mem_of_find?_eq_some f, (congrArg Note.pk t.nt).trans (t.own k)⟩
theorem keepsBy (on : ∀ c, P.off c = false) :
    KeepsBy o P (V.chk o P ys) fun au vr q => (V.s.mine o P au vr q.hd).toList.map (·.1) ++ ys.map (·.a.j) := fun au vr q ls h y m k => by
  obtain ⟨_, l, _, _, a, b, c, rfl⟩ := (chk_iff on).1 h
  have i := fun u (t : V.s.mine o P au vr q.hd = some u) => mem_append_left (ys.map (·.a.j)) (mem_map_of_mem (f := (·.1)) (Option.mem_toList.2 t))
  rw [SReq.paid, ← outsAt_fst (P := P), zip_append (by simp [b]), zip_map_left] at m
  rcases mem_append.1 m with m | m
  · obtain ⟨x, mx, rfl⟩ := mem_map.1 m
    have := c x mx; split at this
    · next t => obtain ⟨u, t, e⟩ := (Option.any_eq_true ..).1 t
                exact ⟨u.1, i u t, (congrArg Note.pk (beq_iff_eq.1 e)).symm.trans (((mine_some t).2.2 _).1.trans (mine_some t).1)⟩
    · split at this
      · cases (congrArg Shown.kept this).symm.trans k
      · exact let ⟨u, f, t⟩ := line_own on this k; ⟨u.a.j, mem_append_right _ (mem_map_of_mem f), t⟩
  · obtain ⟨u, t, e⟩ := a _ (Option.mem_toList.1 (of_mem_zip m).1); exact ⟨u.1, i u t, e ▸ (mine_some t).1⟩
theorem line_deliv (c : Cx o P D) (L : PS.Law o V.s) (fc : ∀ y ∈ ys, fpC o V.s y.a ⊆ D) {b : Body W} {m n p s w} (pa : V.s.parse o b.memo = some m)
    (pp : b.pairs[p]? = some (n.cm o, n.psi)) (pl : p < 2 ^ 64) (hl : V.line o P ys au vr b.toHd m.2 (n, p) = some s) :
    PD.Delivered o P V D au vr b n { s with kept := w && s.kept } ∧ (s.fp = zero o → s.first = false) := by
  have on := c.ok.on
  obtain X | X := V
  · obtain ⟨y, fy, t, rfl⟩ := (PS.line_iff on).1 hl
    refine ⟨?_, fun e => (c.nc.ne (fc y (mem_of_find?_eq_some fy) (.head _)) e).elim⟩
    have L : PS.Law o X := L
    have st : (⟨n, y.a.j, X.fp o y.a, y.text⟩ : Got W) ∈ X.sent o P vr b := mem_eraseDups.2
      (mem_flatMap.2 ⟨m, Option.mem_toList.2 pa, mem_filterMap.2 ⟨_, t.mem, PS.out_entry on L t pl pp⟩⟩)
    have pk : n.pk = y.a.pk := congrArg Note.pk t.nt
    refine ⟨fun k => ⟨_, PS.mem_scan.2 (.inr (.inl ⟨st, ?_⟩)), rfl⟩, .inr ⟨_, st, rfl, rfl, rfl, fun au' vr' j hj k e => ?_⟩⟩
    · have w : y.own = true := k.elim (fun k => (Bool.and_eq_true_iff.1 k).2) fun k => by simpa [face] using k
      simp [pk, t.own w, by simpa [w] using t.j]
    · have e := (PS.fp_binds c.nc c.num (fc y (mem_of_find?_eq_some fy)) k (t.lt L) (L.lt hj) e).2
      obtain rfl : y.a.j = j := congrArg Adr.j e
      refine ⟨rfl, pk.trans (congrArg Adr.pk e), fun pkOf w => (PS.recv_entry on L t pl pp hj ((congrArg Adr.ek e).trans (by rw [congrArg Adr.pk e]; rfl)) (by rw [congrArg Adr.pk e]; exact w)).imp (fun r => ?_) (⟨p, pp, ·⟩)⟩
      exact mem_eraseDups.2 (mem_flatMap.2 ⟨m, Option.mem_toList.2 pa, mem_flatMap.2 ⟨_, t.mem, mem_filterMap.2 ⟨_, mem_range.2 (Nat.mod_lt _ L.g), r⟩⟩⟩)
  · obtain ⟨y, fy, t, rfl⟩ := (PD.line_iff on).1 hl
    refine ⟨?_, fun e => (c.nc.ne (fc y (mem_of_find?_eq_some fy) (.head _)) e).elim⟩
    have L : PS.Law o X.s := L
    have st : (⟨n, y.a.j, X.s.fp o y.a, y.text⟩ : Got W) ∈ X.s.sent o P vr b := mem_eraseDups.2
      (mem_flatMap.2 ⟨m, Option.mem_toList.2 pa, mem_filterMap.2 ⟨_, t.mem, PD.out_entry on L t pl pp⟩⟩)
    have pk : n.pk = y.a.pk := congrArg Note.pk t.nt
    refine ⟨fun k => ⟨_, PD.mem_scan.2 (.inr (.inl ⟨st, ?_⟩)), rfl⟩, .inr ⟨_, st, rfl, rfl, rfl, fun au' vr' j hj k e => ?_⟩⟩
    · have w : y.own = true := k.elim (fun k => (Bool.and_eq_true_iff.1 k).2) fun k => by simpa [face] using k
      simp [pk, t.own w, by simpa [w] using t.j]
    · have e := (PS.fp_binds c.nc c.num (fc y (mem_of_find?_eq_some fy)) k (t.lt L) (L.lt hj) e).2
      obtain rfl : y.a.j = j := congrArg Adr.j e
      refine ⟨rfl, pk.trans (congrArg Adr.pk e), fun pkOf w => (PD.recv_entry on L t pl pp hj ((congrArg Adr.ek e).trans (by rw [congrArg Adr.pk e]; rfl)) (by rw [congrArg Adr.pk e]; exact w)).imp (fun r => ?_) (⟨p, pp, ·⟩)⟩
      exact mem_eraseDups.2 (mem_flatMap.2 ⟨m, Option.mem_toList.2 pa, mem_filterMap.2 ⟨_, t.mem, r⟩⟩)
variable (o) in
/-- an output that the screen skips: key 0, value 0 -/
def Void (n : Note W) (l : ChainCircuits.Shown W) : Prop := n.v = 0 ∧ n.pk = zero o ∧ l = blank o
/-- No strand: each line is delivered as its version says (and is not one that the screen skips), or is void -/
theorem pressed (c : Cx o P D) (c' : Cx o P' D) (L : PS.Law o V.s) (h : BOk Au N Sg D z) {d sd cd en ln dp ls ss}
    (pr : press o P' d sd (V.chk o P' ys) cd en ln q = some (dp, ls, ss)) (dc : devC N'.sc (cd.avk o d sd) q ⊆ D) (fc : ∀ y ∈ ys, fpC o V.s y.a ⊆ D)
    (e : dp.txid = z.b.m o P) : (∀ x ∈ dp.outs.zip ls, PD.Delivered o P V D (cd.avk o d sd) (cd.view o sd) z.b x.1 x.2 ∧ (x.2.fp = zero o → x.2.first = false) ∨ Void o x.1 x.2) ∧ dp.outs.length ≤ ls.length ∧
    ∀ n, dp.chg = some n → ∃ g ∈ V.s.change o P (cd.avk o d sd) (cd.view o sd) z.b, g.nt = atFee n z.b.fee.toNat := by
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
  have ch {u y} (t : V.s.mine o P au vr z.b.toHd = some u) (s : y ∈ (z.b.cmF, atFee u.2.1 z.b.fee.toNat) :: z.b.pairs.map fun g => (g.1, u.2.2 g.2))
      (r : y.2.cm o = y.1) : ∃ g ∈ V.s.change o P au vr z.b, g.nt = y.2 :=
    ⟨_, mem_flatMap.2 ⟨u, Option.mem_toList.2 t, mem_map_of_mem (mem_filter.2 ⟨s, by simp [r]⟩)⟩, rfl⟩
  refine ⟨fun x mx => ?_, by simp [SReq.display, b, ← outsAt_fst (P := { v with off := P.off }) q], fun n k => ?_⟩
  · obtain ⟨⟨⟨n, p⟩, s⟩, my, rfl⟩ := zip_lines b (by rw [outsAt_fst]; exact mx)
    obtain ⟨pp, pl⟩ := place c h dv hd dc bl (of_mem_zip my).1
    have := f _ my; split at this
    · next t =>
      obtain ⟨u, t, e⟩ := (Option.any_eq_true ..).1 t
      have e := beq_iff_eq.1 e
      obtain ⟨g, a, b⟩ := ch t (.tail _ (mem_map_of_mem (mem_of_getElem? pp))) (congrArg (Note.cm o) e)
      cases this; exact .inl ⟨⟨fun _ => ⟨g, mem_scan.2 (.inr (.inr a)), b.trans e⟩, .inl ⟨rfl, g, a, b.trans e⟩⟩, fun _ => rfl⟩
    · split at this
      · next t => cases this; exact .inr (by simpa [void, on, Void, blank] using t)
      · exact .inl (line_deliv c L fc pa pp pl (show V.line o P ys au vr z.b.toHd m.2 (n, p) = some s by cases V <;> exact this))
  · obtain ⟨u, t, rfl⟩ := a n k
    exact ch t (.head _) (congrArg Prod.fst (cons.inj ((c.shown h dv hd).chg _ k).2.2.1).1).symm
theorem build_spec {low live x r p} (h : V.build o P Au low live au vr x r = some (p, ys)) : ∃ ck j rq p0 m,
    V.req o P au vr x r = some (ck, j, ys, rq) ∧ ChainCircuits.build o P Au low live (fun a => pakV o au vr a.2) x rq r.z [] r.lane = some p0 ∧ p = p0.withMemo m ∧
    p.q.hd.n.toNat = P.C * p.q.hd.As.length ∧ m.length = 3 + V.s.wide * p.q.hd.As.length ∧ m.length ≤ 32768 ∧ (V.chk o P ys au vr p.q).isSome = true := by
  simp only [build, shape, Option.bind_eq_bind, Option.bind_eq_some_iff, gd, Option.pure_def, Option.some.injEq, Prod.mk.injEq, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨ck, j, _, rq⟩, a, p0, b, m, _, _, ⟨⟨c, d, d'⟩, e⟩, rfl, rfl⟩ := h
  exact ⟨ck, j, rq, p0, m, a, b, rfl, d, d', c, e⟩
variable {Xs : List (Vs W)} {a : Arch W (Hs.S W)} {ch : List (Blk W)} {ms : List (Nat × Nat × W × U)}
theorem found_any {D P' Q H' HQ AQ Sg z} {Y : Vs W} {N' : Slot o P' H'} {NQ : Slot o Q HQ} (c : Cx o P D) (c' : Cx o P' D) (cq : Cx o Q D) (L : PS.Law o Y.s)
    (mx : Y ∈ Xs) (h : BOk AQ NQ Sg D z) {b y l} (mb : b ∈ ch) (my : y ∈ b.flatten) (ey : y.1 = z.b) (ml : l ∈ a.leaves) (s : b.leaves ⊆ l)
    {d sd R ys cd en ln own q x r as} (pr : pressL o P' d sd R (Y.chk o P' ys) cd en ln own q x = some r)
    (k : devC N'.sc (cd.avk o d sd) q ++ PD.adrC o P Y ys as ⊆ D) (e : r.1.1.1.txid = z.b.m o P) :
    PD.Found o P Hs Xs a ch ms Y (cd.avk o d sd) (cd.view o sd) z.b r.1.1.1 r.1.1.2.1 as := by
  obtain ⟨v, rfl⟩ := c.par cq
  have fc {a} (m : a ∈ ys.map (·.a) ++ as.map fun a => Y.adr o P a.1 a.2.1 a.2.2) : fpC o Y.s a ⊆ D := fun _ u => k (mem_append_right _ (mem_flatMap.2 ⟨a, m, u⟩))
  obtain ⟨p1, p2, p3⟩ := pressed cq c' L h (pressN_inv _ _ _ _ _ c'.ok.on (pressL_inv _ _ _ _ _ (c'.ok.on _) pr).1).1 (append_subset.1 k).1
    (fun y m => fc (mem_append_left _ (mem_map_of_mem m))) e
  have f {au vr n} (g) (m : g ∈ Y.scan o P au vr z.b) (e : g.nt = n) : PD.Has o P Hs Xs a ch ms au vr n := e ▸ PD.has_scan c.ok.on mx mb my ml s (ey ▸ m)
  refine ⟨fun n k => let ⟨g, m, e⟩ := p3 n k; f g (Vs.mem_scan.2 (.inr (.inr m))) e, p2, fun x m => ⟨fun k => let ⟨g, m, e⟩ := ((p1 x m).resolve_right fun w => by rw [w.2.2] at k; exact k.elim nofun nofun).1.1 k; f g m e,
    fun a ma hj e => ?_⟩⟩
  have k := fc (mem_append_right _ (mem_map_of_mem ma))
  obtain ⟨u, _⟩ | ⟨g, u0, u, u1, u2, t⟩ := ((p1 x m).resolve_right fun w => c.nc.ne (k (.head _)) (e.symm.trans (congrArg (·.fp) w.2.2))).1.2
  · exact (c.nc.ne (k (.head _)) (e.symm.trans u)).elim
  · exact ⟨⟨g, u0, u, u1, u2⟩, ((t _ _ _ hj k e).2.2 (fun j _ => some ((pakV o a.1 a.2.1 j).pk o P)) (congrArg some Vs.adr_pk.symm)).imp_left fun r => f g (Vs.mem_scan.2 (.inl r)) u⟩
end
variable {net : UInt64} {chid pk : W4} {Kp : List U → W4} {P : Par} {ad : Nat} {v : Nat → Dial} (k : DialOk P v) {ch : List (Blk W4 × List (Mt W4))}
local notation "oK" => opsQuadK net chid pk Kp
local notation "H0" => Dial.h (v 0) P
local notation "FF" => famQ net chid pk Kp ad k
/-- A body on an accepted chain has the txid of a press (dials of any height t): PD.Found, or a collision of BLAKE3 or the file hash on listed inputs. -/
theorem whole_found {Ver X} (tr : Safe.AllTrue FF Ver X) {B} (hB : Tg B) {L} {Lb : LaneB W4} {Check xs} {s : St W4 (Win W4 × Ch W4) × Lb.S}
    (h : AcceptedN oK P H0 (FF).sch L Lb Check xs ch s) {Y : Vs W4} {Xs ms} (law : PS.Law oK Y.s) (mx : Y ∈ Xs) {t d : Nat} {sd en : W4} {R : ChainCircuits.Reads W4}
    {ys ln own x r} {cd : Card W4} {q : SReq W4} {b : Body W4}
    (pr : pressL oK ((FF).at' t) d sd R (Y.chk oK ((FF).at' t) ys) cd en ln own q x = some r)
    (hb : b ∈ Safe.bodies (ch.map (·.1))) (e : r.1.1.1.txid = b.m oK P) (as : List (W4 × W4 × Nat)) :
    let C := clear1 FF ch ++ (stmtC (o := oK) (FF).at' L ch ++ (B ++ (devC ((FF).N t).sc.core (cd.avk oK d sd) q ++ PD.adrC oK P Y ys as)))
    (NC (oK).H (zero oK) B → LaneRun oK P Lb (xs.map (·.2.1)) ch s.2 → Safe.Fresh ch) →
    (NC (oK).H (zero oK) (C ++ X.flatMap (cl1 ad FF)) → Safe.Knows oK (FF).at' L Check (xs.map (·.2.2)) ch (Ans oK X L)) →
    OrBreak Kp (fun c => lanesQuad pk c.1 c.2) (oK).H (zero oK) (clear2 FF ch) X (cl2 FF) (OrBreak ByteBridge.hash (b3in net chid) (oK).H (zero oK) C X (cl1 ad FF)
      (PD.Found oK P H0 Xs (archS oK P H0 (FF).sch (ch.map (mb oK))) (ch.map (·.1)) ms Y (cd.avk oK d sd) (cd.view oK sd) b r.1.1.1 r.1.1.2.1 as)) := by
  intro C fr kn
  refine (bytesQuad k tr (Tg_app.2 ⟨hB, Tg_app.2 ⟨devC_tg (scQuad k t).a _ _, Tg_flat fun _ => by unfold fpC; tg⟩⟩) h.split.1 fun nc =>
    ⟨fr (nc.mono fun _ m => mem_append_left _ (mem_append_right _ (mem_append_right _ (mem_append_left _ m)))) h.split.2,
      (kn nc).imp fun t y ⟨e, m, it⟩ => hasQuad k tr nc m (by cases e <;> exact it)⟩).imp (·.imp fun ⟨nc2, c, Z, zb, H, _⟩ => ?_)
  obtain ⟨z, mz, ez⟩ := mem_map.1 (zb ▸ hb)
  obtain ⟨bl, m1, m2⟩ := mem_flatMap.1 hb
  obtain ⟨y, my, ey⟩ := mem_map.1 m2
  obtain ⟨u, mu, eu⟩ := mem_map.1 (mem_reverse.1 m1)
  have a3 := h.split.1.toNode.split.1.arch.2.2
  subst ez eu
  exact found_any (N' := ((FF).N t).split _ nc2) c (cx (F := FF) c t) (cx (F := FF) c z.t) law mx (H.body z mz).1 (mem_map_of_mem mu) my ey
    (by rw [a3]; exact mem_map_of_mem (mem_reverse.2 (mem_map_of_mem mu))) (subset_append_left ..) pr
    (fun _ u => mem_append_left _ (mem_append_right _ (mem_append_right _ (mem_append_right _ u)))) e
/-- with the honest holdings and device runs of Safe.whole_N: what a press showed is credited, or spent under its account's policy -/
theorem whole_owned {Ver X} (tr : Safe.AllTrue FF Ver X) {B} (hB : Tg B) {L} {Lb : LaneB W4} {Check xs} {s : St W4 (Win W4 × Ch W4) × Lb.S}
    (h : AcceptedN oK P H0 (FF).sch L Lb Check xs ch s) {Y : Vs W4} {Xs ms} (law : PS.Law oK Y.s) (mx : Y ∈ Xs) {t d : Nat} {sd en : W4} {R : ChainCircuits.Reads W4}
    {ys ln own x r} {cd : Card W4} {q : SReq W4} {b : Body W4} {hon : Hon W4} (ho : hon.Ok ad FF)
    (pr : pressL oK ((FF).at' t) d sd R (Y.chk oK ((FF).at' t) ys) cd en ln own q x = some r)
    (hb : b ∈ Safe.bodies (ch.map (·.1))) (e : r.1.1.1.txid = b.m oK P) (as : List (W4 × W4 × Nat)) :
    let C := clear1 FF ch ++ (stmtC (o := oK) (FF).at' L ch ++ ((B ++ hon.calls ad FF (P.x ch.length + 2)) ++
      (devC ((FF).N t).sc.core (cd.avk oK d sd) q ++ PD.adrC oK P Y ys as)))
    (NC (oK).H (zero oK) B → LaneRun oK P Lb (xs.map (·.2.1)) ch s.2 → Safe.Fresh ch) →
    (NC (oK).H (zero oK) (C ++ X.flatMap (cl1 ad FF)) → Safe.Knows oK (FF).at' L Check (xs.map (·.2.2)) ch (Ans oK X L)) →
    OrBreak Kp (fun c => lanesQuad pk c.1 c.2) (oK).H (zero oK) (clear2 FF ch) X (cl2 FF) (OrBreak ByteBridge.hash (b3in net chid) (oK).H (zero oK) C X (cl1 ad FF)
      (PD.FoundBy oK P (PD.Owned oK P H0 Xs (archS oK P H0 (FF).sch (ch.map (mb oK))) (ch.map (·.1)) ms ch hon Ver) Y (cd.avk oK d sd) (cd.view oK sd) b
        r.1.1.1 r.1.1.2.1 as)) := by
  intro C fr kn
  have tg := Tg_app.2 ⟨hB, Hon.tg (a := ad) (F := FF) (scQuad k) (P.x ch.length + 2) hon⟩
  have f := whole_found k tr tg h (Xs := Xs) (ms := ms) law mx pr hb e as (fun nc => fr (nc.mono (subset_append_left ..))) kn
  have g := bytesQuad k tr (Tg_app.2 ⟨tg, Tg_app.2 ⟨devC_tg (N := ((FF).N t).sc.core) (scQuad k t).a (cd.avk oK d sd) q, show Tg (PD.adrC oK P Y ys as) from Tg_flat fun _ => by unfold fpC; tg⟩⟩) h.split.1 fun nc =>
    ⟨fr (nc.mono fun _ m => mem_append_left _ (mem_append_right _ (mem_append_right _ (mem_append_left _ (mem_append_left _ m))))) h.split.2,
      (kn nc).imp fun t y ⟨e, m, it⟩ => hasQuad k tr nc m (by cases e <;> exact it)⟩
  obtain ⟨_, a2, a3⟩ := h.split.1.toNode.split.1.arch
  exact f.elim (fun f => g.imp fun g => f.elim (fun f => g.imp fun w => f.imp fun _ _ _ => PD.Has.safe (fun x m => (ho.1 x m).2) (Hon.words ho (fun _ m => mem_append_left _
    (mem_append_right _ (mem_append_right _ (mem_append_left _ (mem_append_right _ m))))) (by omega) w) (by omega) a3 a2) .inr) .inr
end LedgerRules.ChainCircuits.Vs
#print axioms LedgerRules.ChainCircuits.Vs.keepsBy
#print axioms LedgerRules.ChainCircuits.Vs.pressed
#print axioms LedgerRules.ChainCircuits.Vs.build_spec
#print axioms LedgerRules.ChainCircuits.Vs.whole_found
#print axioms LedgerRules.ChainCircuits.Vs.whole_owned
