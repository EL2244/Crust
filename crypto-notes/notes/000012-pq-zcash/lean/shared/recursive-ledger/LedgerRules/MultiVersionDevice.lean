import LedgerRules.EntryPerCellCheck
/-! The device with several versions (chkB): readers need only the row of the mined body's branch. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.ChainCircuits.BranchPress
open List Safe Safe.Fam PS
section
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist}
variable (o) in
/-- the version that the device used -/
def pick (row : U → List (Vs W × Bool)) (h : Hd W) : Option (Vs W × Bool) := (row h.branch).find? fun V => h.memo.head? == some (V.1.s.par o)
theorem chkB_eq {row ys au vr} {q : SReq W} {Y fl} (h : pick o row q.hd = some (Y, fl)) :
    chkB o P row ys au vr q = if fl then Y.chk o P ys au vr q else Y.chkPayee o P ys au vr q := by
  unfold pick at h; unfold chkB; rw [h]; cases fl <;> cases Y <;> rfl
theorem chkB_pick {row ys au vr ls} {q : SReq W} (h : chkB o P row ys au vr q = some ls) : ∃ V, pick o row q.hd = some V :=
  let ⟨V, a, _⟩ := Option.bind_eq_some_iff.1 h; ⟨V, a⟩
theorem press_pick {row ys d sd R c en ln own x r} {q : SReq W} (on : ∀ c, P.off c = false) (h : pressL o P d sd R (chkB o P row ys) c en ln own q x = some r) :
    ∃ V, pick o row q.hd = some V := by
  have := (pressN_inv _ _ _ _ _ on (pressL_inv _ _ _ _ _ (on _) h).1).1
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 this
  obtain ⟨_, h, _⟩ := Option.bind_eq_some_iff.1 h
  exact chkB_pick h
theorem chk_len (on : ∀ c, P.off c = false) {row ys au vr q ls} (h : chkB o P row ys au vr q = some ls) : ls.length = (q.paid o P).length := by
  obtain ⟨⟨Y, fl⟩, a⟩ := chkB_pick h
  rw [chkB_eq a] at h; cases fl
  · cases Y; exact PS.chk_len on h; exact PD.chk_len on h
  · exact Vs.chk_len on h
theorem keepsBy (on : ∀ c, P.off c = false) {row ys} : KeepsBy o P (chkB o P row ys) fun au vr q =>
    (pick o row q.hd).toList.flatMap fun V => (V.1.s.mine o P au vr q.hd).toList.map (·.1) ++ ys.map (·.a.j) := fun au vr q ls h y m k => by
  obtain ⟨⟨Y, fl⟩, a⟩ := chkB_pick h
  rw [chkB_eq a] at h; simp only [a, Option.toList_some, flatMap_singleton]; cases fl
  · cases Y; exact PS.keepsBy on au vr q ls h y m k; exact PD.keepsBy on au vr q ls h y m k
  · exact Vs.keepsBy on au vr q ls h y m k
theorem press_hd {D P' H' Au Sg z} {N : Slot o P Hs} {N' : Slot o P' H'} (c : Cx o P D) (c' : Cx o P' D) (h : BOk Au N Sg D z) {d sd chk cd en ln q r}
    (pr : press o P' d sd chk cd en ln q = some r) (dc : devC N'.sc (cd.avk o d sd) q ⊆ D) (e : r.1.txid = z.b.m o P) : q.hd = z.b.toHd := by
  simp only [press, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at pr
  obtain ⟨_, _, _, _, _, _, ⟨_, _⟩, sg, rfl⟩ := pr
  obtain ⟨rfl, _, dv⟩ := c'.sign sg dc
  have dv := c.dev c' dv
  obtain ⟨v, rfl⟩ := c.par c'
  exact c.dev_hd h dv e
theorem line_face (on : ∀ c, P.off c = false) {Y : Vs W} (L : PS.Law o Y.s) {ys au vr h es x s} (e : Y.line o P ys au vr h es x = some s) :
    ∃ y ∈ ys, s.fp = Y.s.fp o y.a ∧ y.a.j < 2 ^ 128 := by
  cases Y
  · obtain ⟨y, f, t, rfl⟩ := (PS.line_iff on).1 e; exact ⟨y, mem_of_find?_eq_some f, rfl, t.lt L⟩
  · obtain ⟨y, f, t, rfl⟩ := (PD.line_iff on).1 e; exact ⟨y, mem_of_find?_eq_some f, rfl, t.lt L⟩
/-- every line is the record's, void, or a payee's under the picked version -/
theorem press_lines {D H'} {N : Slot o P H'} (c : Cx o P D) {row ys d sd cd en ln Y fl dp ls ss} {q : SReq W} (L : PS.Law o Y.s) (pi : pick o row q.hd = some (Y, fl))
    (pr : press o P d sd (chkB o P row ys) cd en ln q = some (dp, ls, ss)) (dc : devC N.sc (cd.avk o d sd) q ⊆ D) : ∀ x ∈ dp.outs.zip ls,
    x.2.fp = zero o ∧ (x.2.first = true → x.1.v = 0 ∧ x.1.pk = zero o) ∨ ∃ y ∈ ys, x.2.fp = Y.s.fp o y.a ∧ y.a.j < 2 ^ 128 := by
  have on := c.ok.on
  simp only [press, chkB_eq pi, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at pr
  obtain ⟨_, _, _, ck, _, _, ⟨_, _⟩, sg, rfl, rfl, _⟩ := pr
  obtain ⟨rfl, _⟩ := c.sign sg dc
  intro x mx
  cases fl
  · obtain X | X := Y
    · obtain ⟨m, l, _, _, _, b, f, rfl⟩ := (PS.chk_iff (X := X) on).1 ck
      obtain ⟨⟨⟨n, p⟩, s⟩, my, rfl⟩ := zip_lines b (by rw [outsAt_fst]; exact mx)
      have := f _ my; split at this
      · cases this; exact .inl ⟨rfl, nofun⟩
      · exact .inr (line_face (h := q.hd) (s := s) on L this)
    · obtain ⟨m, l, _, _, _, b, f, rfl⟩ := (PD.chk_iff (X := X) on).1 ck
      obtain ⟨⟨⟨n, p⟩, s⟩, my, rfl⟩ := zip_lines b (by rw [outsAt_fst]; exact mx)
      have := f _ my; split at this
      · cases this; exact .inl ⟨rfl, nofun⟩
      · exact .inr (line_face (h := q.hd) (s := s) on L this)
  · obtain ⟨m, l, _, _, _, b, f, rfl⟩ := (Vs.chk_iff on).1 ck
    obtain ⟨⟨⟨n, p⟩, s⟩, my, rfl⟩ := zip_lines b (by rw [outsAt_fst]; exact mx)
    have := f _ my; split at this
    · cases this; exact .inl ⟨rfl, nofun⟩
    · split at this
      · next t => cases this; exact .inl ⟨rfl, fun _ => by simpa [Vs.void, on] using t⟩
      · exact .inr (line_face (s := s) on L this)
variable (o) in
/-- the screen skips only outputs of value 0 to key 0 -/
def Skips (dp : Display (Note W) W) (ls : List (ChainCircuits.Shown W)) : Prop := ∀ x ∈ dp.outs.zip ls, x.2.fp = zero o → x.2.first = true → x.1.v = 0 ∧ x.1.pk = zero o
/-- a line that shows the fingerprint of an address of version Z was checked under Z's par -/
theorem line_par {D H'} {N : Slot o P H'} (c : Cx o P D) {row ys d sd cd en ln Y fl dp ls ss} {q : SReq W} (L : PS.Law o Y.s) (pi : pick o row q.hd = some (Y, fl))
    (pr : press o P d sd (chkB o P row ys) cd en ln q = some (dp, ls, ss)) (dc : devC N.sc (cd.avk o d sd) q ⊆ D) (fc : ∀ y ∈ ys, fpC o Y.s y.a ⊆ D)
    {Z : PS W} {a} (k : fpC o Z a ⊆ D) (j : a.j < 2 ^ 128) {x} (m : x ∈ dp.outs.zip ls) (e : x.2.fp = Z.fp o a) : Y.s.par o = Z.par o :=
  (press_lines c L pi pr dc x m).elim (fun u => (c.nc.ne (k (.head _)) (e.symm.trans u.1)).elim) fun ⟨y, my, u, l⟩ =>
    (PS.fp_binds c.nc c.num (fc y my) k l j (u.symm.trans e)).1
/-- in a row of distinct par the memo's own version is picked: Build's plans pass chkB as they pass their version's check -/
theorem pick_of {row : U → List (Vs W × Bool)} {h : Hd W} {V} (m : V ∈ row h.branch) (d : ∀ V' ∈ row h.branch, V'.1.s.par o = V.1.s.par o → V' = V)
    (e : (V.1.s.parse o h.memo).isSome = true) : pick o row h = some V := by
  have t : h.memo.head? = some (V.1.s.par o) := by
    unfold PS.parse at e; split at e
    · next g => split at e
                · next u => rw [g, u]; rfl
                · cases e
    · cases e
  obtain ⟨V', f⟩ := Option.isSome_iff_exists.1 (find?_isSome.2 ⟨V, m, beq_iff_eq.2 t⟩ : (pick o row h).isSome = true)
  exact d V' (mem_of_find?_eq_some f) (Option.some.inj ((beq_iff_eq.1 (find?_some (p := fun V : Vs W × Bool => h.memo.head? == some (V.1.s.par o)) f)).symm.trans t)) ▸ f
variable {Xs : List (Vs W)} {a : Arch W (Hs.S W)} {ch : List (Blk W)} {ms : List (Nat × Nat × W × U)}
theorem found_any {D P' Q H' HQ AQ Sg z} {Y : Vs W} {N' : Slot o P' H'} {NQ : Slot o Q HQ} (c : Cx o P D) (c' : Cx o P' D) (cq : Cx o Q D) {row : U → List (Vs W × Bool)} {fl}
    (rw : ∀ V ∈ row z.b.branch, V.1 ∈ Xs ∧ PS.Law o V.1.s) (h : BOk AQ NQ Sg D z) {b y l} (mb : b ∈ ch) (my : y ∈ b.flatten) (ey : y.1 = z.b) (ml : l ∈ a.leaves) (s : b.leaves ⊆ l)
    {d sd R ys cd en ln own} {q : SReq W} {x r as} (pi : pick o row q.hd = some (Y, fl)) (pr : pressL o P' d sd R (chkB o P' row ys) cd en ln own q x = some r)
    (k : devC N'.sc (cd.avk o d sd) q ++ PD.adrC o P Y ys as ⊆ D) (e : r.1.1.1.txid = z.b.m o P) :
    PD.Found o P Hs Xs a ch ms Y (cd.avk o d sd) (cd.view o sd) z.b r.1.1.1 r.1.1.2.1 as ∧ Skips o r.1.1.1 r.1.1.2.1 := by
  have hd : q.hd = z.b.toHd := press_hd cq c' h (pressN_inv _ _ _ _ _ c'.ok.on (pressL_inv _ _ _ _ _ (c'.ok.on _) pr).1).1 (append_subset.1 k).1
    (by obtain ⟨v, rfl⟩ := c.par cq; exact e)
  obtain ⟨mx, L⟩ := rw _ (hd ▸ mem_of_find?_eq_some pi)
  refine ⟨?_, fun x m z f => (press_lines c' L pi (pressN_inv _ _ _ _ _ c'.ok.on (pressL_inv _ _ _ _ _ (c'.ok.on _) pr).1).1 (append_subset.1 k).1 x m).elim (·.2 f)
    fun ⟨y, my, u, _⟩ => (c.nc.ne (k (mem_append_right _ (mem_flatMap.2 ⟨y.a, mem_append_left _ (mem_map_of_mem my), .head _⟩))) (u.symm.trans z)).elim⟩
  simp only [pressL, pressN, press, chkB_eq pi] at pr
  cases fl
  · exact PD.found_any c c' cq L mx h mb my ey ml s pr k e
  · exact Vs.found_any c c' cq L mx h mb my ey ml s pr k e
end
variable {net : UInt64} {chid pk : W4} {Kp : List U → W4} {P : Par} {ad : Nat} {v : Nat → Dial} (k : DialOk P v) {ch : List (Blk W4 × List (Mt W4))}
local notation "oK" => opsQuadK net chid pk Kp
local notation "H0" => Dial.h (v 0) P
local notation "FF" => famQ net chid pk Kp ad k
/-- A body on an accepted chain has the txid of a press (dials of any height t): PD.Found, or a collision of BLAKE3 or the file hash on listed inputs. -/
theorem whole_found {Ver X} (tr : Safe.AllTrue FF Ver X) {B} (hB : Tg B) {L} {Lb : LaneB W4} {Check xs} {s : St W4 (Win W4 × Ch W4) × Lb.S}
    (h : AcceptedN oK P H0 (FF).sch L Lb Check xs ch s) {Y : Vs W4} {Xs ms} {row : U → List (Vs W4 × Bool)} {fl} {t d : Nat} {sd en : W4} {R : ChainCircuits.Reads W4}
    {ys ln own x r} {cd : Card W4} {q : SReq W4} {b : Body W4}
    (rw : ∀ V ∈ row b.branch, V.1 ∈ Xs ∧ PS.Law oK V.1.s) (pi : pick oK row q.hd = some (Y, fl))
    (pr : pressL oK ((FF).at' t) d sd R (chkB oK ((FF).at' t) row ys) cd en ln own q x = some r)
    (hb : b ∈ Safe.bodies (ch.map (·.1))) (e : r.1.1.1.txid = b.m oK P) (as : List (W4 × W4 × Nat)) :
    let C := clear1 FF ch ++ (stmtC (o := oK) (FF).at' L ch ++ (B ++ (devC ((FF).N t).sc.core (cd.avk oK d sd) q ++ PD.adrC oK P Y ys as)))
    (NC (oK).H (zero oK) B → LaneRun oK P Lb (xs.map (·.2.1)) ch s.2 → Safe.Fresh ch) →
    (NC (oK).H (zero oK) (C ++ X.flatMap (cl1 ad FF)) → Safe.Knows oK (FF).at' L Check (xs.map (·.2.2)) ch (Ans oK X L)) →
    OrBreak Kp (fun c => lanesQuad pk c.1 c.2) (oK).H (zero oK) (clear2 FF ch) X (cl2 FF) (OrBreak ByteBridge.hash (b3in net chid) (oK).H (zero oK) C X (cl1 ad FF)
      (PD.Found oK P H0 Xs (archS oK P H0 (FF).sch (ch.map (mb oK))) (ch.map (·.1)) ms Y (cd.avk oK d sd) (cd.view oK sd) b r.1.1.1 r.1.1.2.1 as ∧ Skips oK r.1.1.1 r.1.1.2.1)) := by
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
  exact found_any (N' := ((FF).N t).split _ nc2) c (cx (F := FF) c t) (cx (F := FF) c z.t) rw (H.body z mz).1 (mem_map_of_mem mu) my ey
    (by rw [a3]; exact mem_map_of_mem (mem_reverse.2 (mem_map_of_mem mu))) (subset_append_left ..) pi pr
    (fun _ u => mem_append_left _ (mem_append_right _ (mem_append_right _ (mem_append_right _ u)))) e
/-- with the honest holdings and device runs of Safe.whole_N: what a press showed is credited, or spent under its account's policy -/
theorem whole_owned {Ver X} (tr : Safe.AllTrue FF Ver X) {B} (hB : Tg B) {L} {Lb : LaneB W4} {Check xs} {s : St W4 (Win W4 × Ch W4) × Lb.S}
    (h : AcceptedN oK P H0 (FF).sch L Lb Check xs ch s) {Y : Vs W4} {Xs ms} {row : U → List (Vs W4 × Bool)} {fl} {t d : Nat} {sd en : W4} {R : ChainCircuits.Reads W4}
    {ys ln own x r} {cd : Card W4} {q : SReq W4} {b : Body W4} {hon : Hon W4} (ho : hon.Ok ad FF)
    (rw : ∀ V ∈ row b.branch, V.1 ∈ Xs ∧ PS.Law oK V.1.s) (pi : pick oK row q.hd = some (Y, fl))
    (pr : pressL oK ((FF).at' t) d sd R (chkB oK ((FF).at' t) row ys) cd en ln own q x = some r)
    (hb : b ∈ Safe.bodies (ch.map (·.1))) (e : r.1.1.1.txid = b.m oK P) (as : List (W4 × W4 × Nat)) :
    let C := clear1 FF ch ++ (stmtC (o := oK) (FF).at' L ch ++ ((B ++ hon.calls ad FF (P.x ch.length + 2)) ++
      (devC ((FF).N t).sc.core (cd.avk oK d sd) q ++ PD.adrC oK P Y ys as)))
    (NC (oK).H (zero oK) B → LaneRun oK P Lb (xs.map (·.2.1)) ch s.2 → Safe.Fresh ch) →
    (NC (oK).H (zero oK) (C ++ X.flatMap (cl1 ad FF)) → Safe.Knows oK (FF).at' L Check (xs.map (·.2.2)) ch (Ans oK X L)) →
    OrBreak Kp (fun c => lanesQuad pk c.1 c.2) (oK).H (zero oK) (clear2 FF ch) X (cl2 FF) (OrBreak ByteBridge.hash (b3in net chid) (oK).H (zero oK) C X (cl1 ad FF)
      (PD.FoundBy oK P (PD.Owned oK P H0 Xs (archS oK P H0 (FF).sch (ch.map (mb oK))) (ch.map (·.1)) ms ch hon Ver) Y (cd.avk oK d sd) (cd.view oK sd) b
        r.1.1.1 r.1.1.2.1 as ∧ Skips oK r.1.1.1 r.1.1.2.1)) := by
  intro C fr kn
  have tg := Tg_app.2 ⟨hB, Hon.tg (a := ad) (F := FF) (scQuad k) (P.x ch.length + 2) hon⟩
  have f := whole_found k tr tg h (Xs := Xs) (ms := ms) rw pi pr hb e as (fun nc => fr (nc.mono (subset_append_left ..))) kn
  have g := bytesQuad k tr (Tg_app.2 ⟨tg, Tg_app.2 ⟨devC_tg (N := ((FF).N t).sc.core) (scQuad k t).a (cd.avk oK d sd) q, show Tg (PD.adrC oK P Y ys as) from Tg_flat fun _ => by unfold fpC; tg⟩⟩) h.split.1 fun nc =>
    ⟨fr (nc.mono fun _ m => mem_append_left _ (mem_append_right _ (mem_append_right _ (mem_append_left _ (mem_append_left _ m))))) h.split.2,
      (kn nc).imp fun t y ⟨e, m, it⟩ => hasQuad k tr nc m (by cases e <;> exact it)⟩
  obtain ⟨_, a2, a3⟩ := h.split.1.toNode.split.1.arch
  exact f.elim (fun f => g.imp fun g => f.elim (fun f => g.imp fun w => f.imp_left (·.imp fun _ _ _ => PD.Has.safe (fun x m => (ho.1 x m).2) (Hon.words ho (fun _ m => mem_append_left _
    (mem_append_right _ (mem_append_right _ (mem_append_left _ (mem_append_right _ m))))) (by omega) w) (by omega) a3 a2)) .inr) .inr
/-- the three memo formats ps1, pd49 and pd74 have distinct par -/
theorem pars (Ka Kb K3) : (([.inl (ps1 Ka), .inr (pd49 Kb), .inr (pd74 K3)] : List (Vs W4)).map (·.s.par oK)).Nodup :=
  show ([(1, 8, 49), (3, 49, 49), (10, 78, 74)].map fun x : Nat × Nat × Nat =>
    numW (x.1 + 2 ^ 64 * x.2.1 + 2 ^ 128 * 2 + 2 ^ 192 * x.2.2 : Nat)).Nodup by decide +kernel
end LedgerRules.ChainCircuits.BranchPress
#print axioms LedgerRules.ChainCircuits.BranchPress.line_par
#print axioms LedgerRules.ChainCircuits.BranchPress.pick_of
#print axioms LedgerRules.ChainCircuits.BranchPress.pars
#print axioms LedgerRules.ChainCircuits.BranchPress.keepsBy
#print axioms LedgerRules.ChainCircuits.BranchPress.chk_len
#print axioms LedgerRules.ChainCircuits.BranchPress.whole_found
#print axioms LedgerRules.ChainCircuits.BranchPress.whole_owned
