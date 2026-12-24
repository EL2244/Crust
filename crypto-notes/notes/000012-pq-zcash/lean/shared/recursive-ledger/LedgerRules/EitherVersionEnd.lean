import LedgerRules.EitherVersionCredit
import LedgerRules.StaticMemoBytesEnd
import LedgerRules.LiveEnd
import LedgerRules.SafeEndStatement
import LedgerRules.Press
/-! The end for versions of either kind, read together: the node on bytes, the press, the byte instance around any KEM code. -/
namespace LedgerRules.ChainCircuits.PD
open Safe List Safe.Fam PS
section
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (Hs : Hist) (Xs : List (Vs W)) (a : Arch W (Hs.S W)) (ch : List (Blk W)) (ms : List (Nat × Nat × W × U))
/-- credited from keys and chain, or found, a leaf, and the chain shows its nullifier (Has.safe: that needs its owner's signatures) -/
def Has (au vr : W) (n : Note W) : Prop := n ∈ creditD o P Hs Xs au vr a ch ms ∨
  ∃ g ∈ foundD o P Xs au vr ch ms, g.nt = n ∧ n.cm o ∈ a.leaves.flatten ∧ a.live o P Hs ((pakV o au vr g.j).mkk o P n) = false
/-- Of a press (display dp, lines ls, account au, vr) and a body b: fee note, kept lines and lines not marked first are the account's; a line with the
    fingerprint of a listed address (au', vr', j) is in the payer's Sent, and is that account's unless the KEM fails on its key and the line's one coin. -/
def FoundBy (Cr : W → W → Note W → Prop) (Y : Vs W) (au vr : W) (b : Body W) (dp : Display (Note W) W) (ls : List (ChainCircuits.Shown W)) (as : List (W × W × Nat)) : Prop :=
  (∀ n, dp.chg = some n → Cr au vr (atFee n b.fee.toNat)) ∧ dp.outs.length ≤ ls.length ∧ ∀ x ∈ dp.outs.zip ls,
    (x.2.kept = true ∨ x.2.first = false → Cr au vr x.1) ∧ ∀ a ∈ as, Y.s.has a.2.2 = true → x.2.fp = Y.s.fp o (Y.adr o P a.1 a.2.1 a.2.2) →
      let ik := Y.s.key o a.2.1 0 0
      (∃ y ∈ Y.s.sent o P vr b, y.nt = x.1 ∧ y.fp = x.2.fp ∧ o.H DomainTagNumber.stx y.text = x.2.text) ∧ (Cr a.1 a.2.1 x.1 ∨ ∃ p : Nat,
        b.pairs[p]? = some (x.1.cm o, x.1.psi) ∧ Y.Bad o ik a.2.2 (Y.s.key o vr 1 0) x.2.fp (x.1.cm o) p b.toHd)
abbrev Found := FoundBy o P (Has o P Hs Xs a ch ms)
/-- all found notes being listed under policy p: credited, or a body shows the nullifier and p is met on a message of it (hon.runs: all presses; else keys lost or forged) -/
def Owned (c : List (Blk W × List (Mt W))) (hon : Hon W) (Ver : W × W → Prop) (au vr : W) (n : Note W) : Prop := ∀ p,
  (∀ g ∈ foundD o P Xs au vr ch ms, ((pakV o au vr g.j, g.nt), p) ∈ hon.notes) → n ∈ creditD o P Hs Xs au vr a ch ms ∨
    ∃ b ∈ Safe.bodies (c.map (·.1)), (∃ g ∈ foundD o P Xs au vr ch ms, g.nt = n ∧ ∃ w ∈ b.pairs, ∃ i ≤ P.x c.length,
      w.1 = Hs.Nf (val o) ((pakV o au vr g.j).mkk o P n) (.ofNat i)) ∧ ∃ lo hi, let m := msgOf (val o) P (b.m o P) lo hi
      Safe.Met p fun k => Ver (k, m) ∧ ((∃ r ∈ hon.runs, r.1.2 = k ∧ r.2.1 = au ∧ Agree o P b r.2.2 ∧ n ∈ r.2.2.acts true) ∨
      ∀ r ∈ hon.runs, r.1.2 = k → r.2.2.tau = none → r.2.2.msg o P ≠ m)
def adrC (Y : Vs W) (ys : List (Payee W)) (as : List (W × W × Nat)) : List (Safe.Call W) :=
  (ys.map (·.a) ++ as.map fun a => Y.adr o P a.1 a.2.1 a.2.2).flatMap (fpC o Y.s)
variable {o P Hs Xs a ch ms}
theorem has_scan (on : ∀ c, P.off c = false) {X : Vs W} {au vr g b y l} (mx : X ∈ Xs) (mb : b ∈ ch) (my : y ∈ b.flatten) (ml : l ∈ a.leaves) (s : b.leaves ⊆ l)
    (h : g ∈ X.scan o P au vr y.1) : Has o P Hs Xs a ch ms au vr g.nt := by
  obtain ⟨u, v⟩ := Vs.scan_sound on h
  cases e : a.live o P Hs ((pakV o au vr g.j).mkk o P g.nt)
  · exact .inr ⟨g, mem_found.2 ⟨X, mx, .inl ⟨b, mb, y, my, h⟩⟩, rfl, mem_flatten.2 ⟨l, ml, s (mem_flatMap.2 ⟨y, my, v⟩)⟩, e⟩
  · refine .inl (mem_eraseDups.2 (mem_map_of_mem (mem_filter.2 ⟨mem_found.2 ⟨X, mx, .inl ⟨b, mb, y, my, h⟩⟩, ?_⟩)))
    simp only [accept, on, e, Bool.false_or, Bool.and_true, Bool.and_eq_true, beq_iff_eq, any_eq_true, contains_iff_mem]
    exact ⟨u, l, ml, s (mem_flatMap.2 ⟨y, my, v⟩)⟩
theorem FoundBy.imp {Cr Cr' Y au vr b dp ls as} (h : FoundBy o P Cr Y au vr b dp ls as) (g : ∀ au vr n, Cr au vr n → Cr' au vr n) :
    FoundBy o P Cr' Y au vr b dp ls as := ⟨fun n e => g _ _ _ (h.1 n e), h.2.1, fun x m => ⟨fun k => g _ _ _ ((h.2.2 x m).1 k),
      fun a u v w => ((h.2.2 x m).2 a u v w).imp_right (·.imp_left (g _ _ _))⟩⟩
theorem Has.safe {c : List (Blk W × List (Mt W))} {hon : Hon W} {ad Ver J au vr n} (ok : ∀ x ∈ hon.notes, x.2.au o ad = x.1.1.au)
    (s : Words o P Hs (hon.Sg o ad Ver) J c (hon.notes.map (·.1)) (hon.runs.map (·.2))) (hJ : P.x c.length < J)
    (lv : a.leaves = leavesM (c.map (mb o))) (vw : a.views = viewsM o P (c.map (mb o))) (h : Has o P Hs Xs a ch ms au vr n) :
    Owned o P Hs Xs a ch ms c hon Ver au vr n := fun p all => h.imp_right fun ⟨f, mf, ef, lf, e⟩ => by
  have m := all f mf; rw [ef] at m
  simp only [Arch.live, vw, viewsM, all_eq_false, Bool.not_eq_true, mem_map, mem_reverse, bne_eq_false_iff_eq, length_map, length_reverse] at e
  obtain ⟨_, ⟨_, ⟨u, mu, rfl⟩, rfl⟩, g, mg, e⟩ := e
  obtain ⟨y, my, mg⟩ := mem_flatMap.1 mg
  obtain ⟨w, mw, rfl⟩ := mem_map.1 mg
  obtain ⟨i, li, e⟩ := mem_map.1 (mem_of_getElem? e)
  have mb : y.1 ∈ Safe.bodies (c.map (·.1)) := mem_flatMap.2 ⟨u.1, mem_reverse.2 (mem_map_of_mem mu), mem_map_of_mem my⟩
  obtain ⟨lo, hi, t, z⟩ := s.theft _ (mem_map_of_mem m) (lv ▸ lf :) _ mb w mw
    (any_eq_true.2 ⟨i, mem_range.2 (by have := mem_range.1 li; omega), Bool.or_eq_true_iff.2 (.inl (beq_iff_eq.2 e.symm))⟩)
  exact ⟨_, mb, ⟨f, mf, ef, w, mw, i, Nat.le_of_lt_succ (mem_range.1 li), e.symm⟩, lo, hi, (t _ m (ok _ m)).imp fun _ v =>
    ⟨v, Classical.or_iff_not_imp_left.2 fun n r mr q t e => n ⟨r, mr, q, z _ (mem_map_of_mem mr) t e⟩⟩⟩
theorem found_any {D P' Q H' HQ AQ Sg z} {Y : Vs W} {N' : Slot o P' H'} {NQ : Slot o Q HQ} (c : Cx o P D) (c' : Cx o P' D) (cq : Cx o Q D) (L : PS.Law o Y.s)
    (mx : Y ∈ Xs) (h : BOk AQ NQ Sg D z) {b y l} (mb : b ∈ ch) (my : y ∈ b.flatten) (ey : y.1 = z.b) (ml : l ∈ a.leaves) (s : b.leaves ⊆ l)
    {d sd R ys cd en ln own q x r as} (pr : pressL o P' d sd R (Y.chkPayee o P' ys) cd en ln own q x = some r)
    (k : devC N'.sc (cd.avk o d sd) q ++ adrC o P Y ys as ⊆ D) (e : r.1.1.1.txid = z.b.m o P) :
    Found o P Hs Xs a ch ms Y (cd.avk o d sd) (cd.view o sd) z.b r.1.1.1 r.1.1.2.1 as := by
  obtain ⟨v, rfl⟩ := c.par cq
  have fc {a} (m : a ∈ ys.map (·.a) ++ as.map fun a => Y.adr o P a.1 a.2.1 a.2.2) : fpC o Y.s a ⊆ D := fun _ u => k (mem_append_right _ (mem_flatMap.2 ⟨a, m, u⟩))
  obtain ⟨p1, p2, p3⟩ := pressed cq c' L h (pressN_inv _ _ _ _ _ c'.ok.on (pressL_inv _ _ _ _ _ (c'.ok.on _) pr).1).1 (append_subset.1 k).1
    (fun y m => fc (mem_append_left _ (mem_map_of_mem m))) e
  have f {au vr n} (g) (m : g ∈ Y.scan o P au vr z.b) (e : g.nt = n) : Has o P Hs Xs a ch ms au vr n := e ▸ has_scan c.ok.on mx mb my ml s (ey ▸ m)
  refine ⟨fun n k => let ⟨g, m, e⟩ := p3 n k; f g (Vs.mem_scan.2 (.inr (.inr m))) e, p2, fun x m => ⟨fun k => let ⟨g, m, e⟩ := (p1 x m).1 k; f g m e,
    fun a ma hj e => ?_⟩⟩
  have k := fc (mem_append_right _ (mem_map_of_mem ma))
  obtain ⟨u, _⟩ | ⟨g, u0, u, u1, u2, t⟩ := (p1 x m).2
  · exact (c.nc.ne (k (.head _)) (e.symm.trans u)).elim
  · exact ⟨⟨g, u0, u, u1, u2⟩, ((t _ _ _ hj k e).2.2 (fun j _ => some ((pakV o a.1 a.2.1 j).pk o P)) (congrArg some Vs.adr_pk.symm)).imp_left fun r => f g (Vs.mem_scan.2 (.inl r)) u⟩
end
variable {net : UInt64} {chid pk : W4} {Kp : List U → W4} {P : Par} {ad : Nat} {v : Nat → Dial} (k : DialOk P v) {ch : List (Blk W4 × List (Mt W4))}
local notation "oK" => opsQuadK net chid pk Kp
local notation "H0" => Dial.h (v 0) P
local notation "FF" => famQ net chid pk Kp ad k
/-- A body on an accepted chain has the txid of a press (dials of any height t): Found, or a collision of BLAKE3 or the file hash on listed inputs. -/
theorem whole_found {Ver X} (tr : Safe.AllTrue FF Ver X) {B} (hB : Tg B) {L} {Lb : LaneB W4} {Check xs} {s : St W4 (Win W4 × Ch W4) × Lb.S}
    (h : AcceptedN oK P H0 (FF).sch L Lb Check xs ch s) {Y : Vs W4} {Xs ms} (law : PS.Law oK Y.s) (mx : Y ∈ Xs) {t d : Nat} {sd en : W4} {R : ChainCircuits.Reads W4}
    {ys ln own x r} {cd : Card W4} {q : SReq W4} {b : Body W4}
    (pr : pressL oK ((FF).at' t) d sd R (Y.chkPayee oK ((FF).at' t) ys) cd en ln own q x = some r)
    (hb : b ∈ Safe.bodies (ch.map (·.1))) (e : r.1.1.1.txid = b.m oK P) (as : List (W4 × W4 × Nat)) :
    let C := clear1 FF ch ++ (stmtC (o := oK) (FF).at' L ch ++ (B ++ (devC ((FF).N t).sc.core (cd.avk oK d sd) q ++ adrC oK P Y ys as)))
    (NC (oK).H (zero oK) B → LaneRun oK P Lb (xs.map (·.2.1)) ch s.2 → Safe.Fresh ch) →
    (NC (oK).H (zero oK) (C ++ X.flatMap (cl1 ad FF)) → Safe.Knows oK (FF).at' L Check (xs.map (·.2.2)) ch (Ans oK X L)) →
    OrBreak Kp (fun c => lanesQuad pk c.1 c.2) (oK).H (zero oK) (clear2 FF ch) X (cl2 FF) (OrBreak ByteBridge.hash (b3in net chid) (oK).H (zero oK) C X (cl1 ad FF)
      (Found oK P H0 Xs (archS oK P H0 (FF).sch (ch.map (mb oK))) (ch.map (·.1)) ms Y (cd.avk oK d sd) (cd.view oK sd) b r.1.1.1 r.1.1.2.1 as)) := by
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
    (pr : pressL oK ((FF).at' t) d sd R (Y.chkPayee oK ((FF).at' t) ys) cd en ln own q x = some r)
    (hb : b ∈ Safe.bodies (ch.map (·.1))) (e : r.1.1.1.txid = b.m oK P) (as : List (W4 × W4 × Nat)) :
    let C := clear1 FF ch ++ (stmtC (o := oK) (FF).at' L ch ++ ((B ++ hon.calls ad FF (P.x ch.length + 2)) ++
      (devC ((FF).N t).sc.core (cd.avk oK d sd) q ++ adrC oK P Y ys as)))
    (NC (oK).H (zero oK) B → LaneRun oK P Lb (xs.map (·.2.1)) ch s.2 → Safe.Fresh ch) →
    (NC (oK).H (zero oK) (C ++ X.flatMap (cl1 ad FF)) → Safe.Knows oK (FF).at' L Check (xs.map (·.2.2)) ch (Ans oK X L)) →
    OrBreak Kp (fun c => lanesQuad pk c.1 c.2) (oK).H (zero oK) (clear2 FF ch) X (cl2 FF) (OrBreak ByteBridge.hash (b3in net chid) (oK).H (zero oK) C X (cl1 ad FF)
      (FoundBy oK P (Owned oK P H0 Xs (archS oK P H0 (FF).sch (ch.map (mb oK))) (ch.map (·.1)) ms ch hon Ver) Y (cd.avk oK d sd) (cd.view oK sd) b
        r.1.1.1 r.1.1.2.1 as)) := by
  intro C fr kn
  have tg := Tg_app.2 ⟨hB, Hon.tg (a := ad) (F := FF) (scQuad k) (P.x ch.length + 2) hon⟩
  have f := whole_found k tr tg h (Xs := Xs) (ms := ms) law mx pr hb e as (fun nc => fr (nc.mono (subset_append_left ..))) kn
  have g := bytesQuad k tr (Tg_app.2 ⟨tg, Tg_app.2 ⟨devC_tg (N := ((FF).N t).sc.core) (scQuad k t).a (cd.avk oK d sd) q, show Tg (adrC oK P Y ys as) from Tg_flat fun _ => by unfold fpC; tg⟩⟩) h.split.1 fun nc =>
    ⟨fr (nc.mono fun _ m => mem_append_left _ (mem_append_right _ (mem_append_right _ (mem_append_left _ (mem_append_left _ m))))) h.split.2,
      (kn nc).imp fun t y ⟨e, m, it⟩ => hasQuad k tr nc m (by cases e <;> exact it)⟩
  obtain ⟨_, a2, a3⟩ := h.split.1.toNode.split.1.arch
  exact f.elim (fun f => g.imp fun g => f.elim (fun f => g.imp fun w => f.imp fun _ _ _ => Has.safe (fun x m => (ho.1 x m).2) (Hon.words ho (fun _ m => mem_append_left _
    (mem_append_right _ (mem_append_right _ (mem_append_left _ (mem_append_right _ m))))) (by omega) w) (by omega) a3 a2) .inr) .inr
theorem laws (Ka Kb K3) : ∀ V ∈ ([.inl (ps1 Ka), .inr (pd49 Kb), .inr (pd74 K3)] : List (Vs W4)), PS.Law oK V.s := by
  simp only [forall_mem_cons]; exact ⟨lawGap Ka, (lawPd rfl Kb).1, (lawPd rfl K3).2, nofun⟩
end LedgerRules.ChainCircuits.PD
#print axioms LedgerRules.ChainCircuits.PD.whole_found
#print axioms LedgerRules.ChainCircuits.PD.whole_owned
