import LedgerRules.DefaultMemoPages
/-! End theorems of the default memo: approved pages, mints, the seed alone, honest presses. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.ChainCircuits.DefaultFormat
open List Safe Safe.Fam PS
section
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {A A' : Tab W}
/-- a payment that the user means: version, account and index of the address whose fingerprint she holds (shw_spec), and the value -/
structure Mean (W : Type) where
  Z : Vs W
  (au vr : W)
  j : Nat
  v : U
variable (o P) in
def Mean.pg (m : Mean W) : W × U := (m.Z.s.fp o (m.Z.adr o P m.au m.vr m.j), m.v)
variable (o P) in
def calls (Y : Vs W) (ys : List (Payee W)) (M : List (Mean W)) : List (Safe.Call W) :=
  PD.adrC o P Y ys (M.map fun m => (m.au, m.vr, m.j)) ++ M.flatMap fun m => fpC o m.Z.s (m.Z.adr o P m.au m.vr m.j)
variable (o P) in
/-- The outputs part into those meant, one each, credited to the account meant (or the KEM fails on the one coin), in Sent with the text shown;
    and the rest, the payer's or void. -/
def Paid (Cr : W → W → Note W → Prop) (Y : Vs W) (au vr : W) (b : Body W) (dp : Display (Note W) W) (ps : List (Page W)) (M : List (Mean W)) : Prop :=
  (∀ n, dp.chg = some n → Cr au vr (atFee n b.fee.toNat)) ∧ ∃ (pay : List (Note W × W)) (rest : List (Note W)), pay.map (·.1) ++ rest ~ dp.outs ∧
    (∀ n ∈ rest, Cr au vr n ∨ n.v = 0 ∧ n.pk = zero o) ∧ pay.map (fun x => (x.2, x.1.v)) ~ M.map (·.pg o P) ∧ ∀ x ∈ pay, ∀ m ∈ M, (m.pg o P).1 = x.2 →
      (∃ g ∈ Y.s.sent o P vr b, g.nt = x.1 ∧ g.fp = x.2 ∧ ∃ t, [.to x.2 x.1.v, .text t] <:+: ps ∧ o.H DomainTagNumber.stx t = o.H DomainTagNumber.stx g.text) ∧ (Cr m.au m.vr x.1 ∨ ∃ p : Nat,
        b.pairs[p]? = some (x.1.cm o, x.1.psi) ∧ Y.Bad o (Y.s.key o m.vr 0 0) m.j (Y.s.key o vr 1 0) x.2 (x.1.cm o) p b.toHd)
theorem pages {ys} (on : ∀ c, P.off c = false) : ∀ {l : List (Note W × ChainCircuits.Shown W)} {pp}, l.mapM (page o P ys) = some pp →
    (pp.flatten.filterMap fun | .to f v => some (f, v) | _ => none) = (l.filter fun x => x.2.first && x.2.fp != zero o).map (fun x => (x.2.fp, x.1.v)) ∧
    ∀ x ∈ l, x.2.first = true → x.2.fp ≠ zero o → ∃ t, [.to x.2.fp x.1.v, .text t] <:+: pp.flatten ∧ o.H DomainTagNumber.stx t = x.2.text
  | [], _, h => by cases h; exact ⟨rfl, nofun⟩
  | x :: l, _, h => by
    simp only [mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨p, e, pp, h, rfl⟩ := h
    obtain ⟨i, j⟩ := pages on h
    have j : ∀ x ∈ l, _ := fun x m u v => (j x m u v).imp fun t g => And.intro (g.1.trans (suffix_append p _).isInfix) g.2
    simp only [flatten_cons, filterMap_append, i, filter_cons, forall_mem_cons]
    unfold page at e; split at e
    · next g => cases e; simp only [Bool.not_eq_true'] at g; exact ⟨by simp [g], by simp [g], j⟩
    · next g =>
      split at e
      · next z => cases e; exact ⟨by simp [z], fun _ n => (n z).elim, j⟩
      · next z =>
        obtain ⟨y, f, rfl⟩ := Option.map_eq_some_iff.1 e
        exact ⟨by simp at g; simp [g, z], fun _ _ => ⟨_, (prefix_append ..).isInfix, by simpa [on] using find?_some f⟩, j⟩
theorem press_inv {d sd R ys c en ln own q x r} (h : press o P A d sd R ys c en ln own q x = some r) :
    pressL o P d sd R (chkB o P (row A) ys) c en ln own q x = some r.1 ∧ ∃ pp, (r.1.1.1.1.outs.zip r.1.1.1.2.1).mapM (page o P ys) = some pp ∧ lim o P A c = true ∧
      r.2 = .acct (c.avk o d sd) c.label c.t.toNat c.n :: pp.flatten ++ r.1.1.1.1.chg.toList.map fun n => Page.own (n.v - UInt64.ofNat r.1.1.1.1.cap) (c.own o P ln q) := by
  simp only [press, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨_, l, _, u, _, v, rfl⟩ := h; exact ⟨u, _, v, gd.1 l, rfl⟩
/-- value from elsewhere enters the card's account only if the user means that account -/
theorem into_spec {d sd R ys c en ln own q x r M into} (on : ∀ c, P.off c = false) (h : press o P A d sd R ys c en ln own q x = some r) (ap : approves M into r.2 = true) :
    into = some (c.avk o d sd) ∨ c.own o P ln q = true ∨ r.1.1.1.1.chg = none ∧ ∀ y ∈ r.1.1.1.1.outs.zip r.1.1.1.2.1, y.2.first = true := by
  obtain ⟨p1, pp, p2, _, e⟩ := press_inv h
  obtain g | g := Bool.or_eq_true_iff.1 (Bool.and_eq_true_iff.1 ap).2 <;> rw [e] at g
  swap; exact .inl (by simpa using g)
  refine .inr ((Bool.eq_false_or_eq_true _).imp_right fun no => ⟨?_, fun y m => ?_⟩)
  · cases f : r.1.1.1.1.chg; rfl; simp [f, no] at g
  · obtain ⟨s, ms, es⟩ : ∃ s ∈ pp, page o P ys y = some s := by
      obtain ⟨a, b⟩ := mapM_zip.1 p2
      obtain ⟨i, li, rfl⟩ := getElem_of_mem m
      exact ⟨pp[i]'(a ▸ li), getElem_mem _, b (_, _) (mem_iff_getElem.2 ⟨i, by rw [length_zip, a, Nat.min_self]; exact li, getElem_zip⟩)⟩
    cases f : y.2.first; swap; rfl
    simp only [page, f, Bool.not_false, ite_true, Option.some.injEq] at es
    have k : y.2.kept = true := all_eq_true.1 g (.own y.1.v y.2.kept) (.tail _ (mem_append_left _ (mem_flatten.2 ⟨s, ms, es ▸ .head _⟩)))
    have p0 := (pressN_inv _ _ _ _ _ on (pressL_inv _ _ _ _ _ (on _) p1).1).1
    simp only [ChainCircuits.press, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at p0
    obtain ⟨_, _, ls, _, _, _, ⟨_, _⟩, _, e⟩ := p0
    have m := (of_mem_zip m).2; rw [← e] at m
    obtain ⟨_, _, u⟩ := mem_map.1 m
    rw [← u] at k; simp [no] at k
theorem paid_of {D P' H' Cr Y fl b} {N' : Slot o P' H'} (c' : Cx o P' D) {d sd R ys cd en ln own} {q : SReq W} {x r} {M : List (Mean W)} (L : PS.Law o Y.s)
    (pi : BranchPress.pick o (row A') q.hd = some (Y, fl)) (pr : press o P' A' d sd R ys cd en ln own q x = some r) {into} (ap : approves (M.map (·.pg o P)) into r.2 = true)
    (hm : ∀ m ∈ M, m.Z.s.has m.j = true ∧ m.Z.s.ver < 128 ∧ (Y.s.par o = m.Z.s.par o → Y = m.Z)) (k : devC N'.sc (cd.avk o d sd) q ++ calls o P Y ys M ⊆ D)
    (f : PD.FoundBy o P Cr Y (cd.avk o d sd) (cd.view o sd) b r.1.1.1.1 r.1.1.1.2.1 (M.map fun m => (m.au, m.vr, m.j)) ∧ BranchPress.Skips o r.1.1.1.1 r.1.1.1.2.1) :
    Paid o P Cr Y (cd.avk o d sd) (cd.view o sd) b r.1.1.1.1 r.2 M := by
  obtain ⟨p1, pp, p2, _, e⟩ := press_inv pr
  obtain ⟨i, j⟩ := pages c'.ok.on p2
  obtain ⟨⟨f1, f2, f3⟩, sk⟩ := f
  have p0 := (pressN_inv _ _ _ _ _ c'.ok.on (pressL_inv _ _ _ _ _ (c'.ok.on _) p1).1).1
  have ap := (Bool.and_eq_true_iff.1 ap).1
  have inf : pp.flatten <:+: r.2 := e ▸ ⟨[_], _, rfl⟩
  rw [e, filterMap_append, filterMap_cons_none rfl, filterMap_map, (filterMap_eq_nil_iff (l := r.1.1.1.1.chg.toList)).2 (by intro _ _; rfl), append_nil] at ap
  let t (x : Note W × ChainCircuits.Shown W) := x.2.first && x.2.fp != zero o
  refine ⟨f1, ((r.1.1.1.1.outs.zip r.1.1.1.2.1).filter t).map fun x => (x.1, x.2.fp), ((r.1.1.1.1.outs.zip r.1.1.1.2.1).filter (!t ·)).map (·.1), ?_, ?_, ?_, ?_⟩
  · rw [map_map]; exact (map_append ..).symm ▸ ((filter_append_perm t _).map (·.1)).trans (by rw [map_fst_zip f2])
  · intro n m
    obtain ⟨x, m', rfl⟩ := mem_map.1 m; clear m; obtain ⟨m, g⟩ := mem_filter.1 m'
    cases h : x.2.first
    · exact .inl ((f3 x m).1 (.inr h))
    · exact .inr (sk x m (by simpa [t, h] using g) h)
  · rw [map_map]; exact i ▸ isPerm_iff.1 ap
  · intro x m u mu e
    obtain ⟨x, m', rfl⟩ := mem_map.1 m; clear m; obtain ⟨m, g⟩ := mem_filter.1 m'
    simp only [t, Bool.and_eq_true, bne_iff_ne] at g
    obtain ⟨h1, h2, h3⟩ := hm u mu
    have lj : (u.Z.adr o P u.au u.vr u.j).j < 2 ^ 128 := by
      have : (u.Z.adr o P u.au u.vr u.j).j = u.j := by cases u.Z <;> rfl
      simp only [has, beq_iff_eq] at h1; omega
    have ez := h3 (BranchPress.line_par c' L pi p0 (append_subset.1 k).1 (fun y my _ s => k (mem_append_right _ (mem_append_left _
      (mem_flatMap.2 ⟨y.a, mem_append_left _ (mem_map_of_mem my), s⟩)))) (fun _ s => k (mem_append_right _ (mem_append_right _ (mem_flatMap.2 ⟨u, mu, s⟩)))) lj m e.symm)
    subst ez
    obtain ⟨⟨y, my, a1, a2, a3⟩, w⟩ := (f3 x m).2 _ (mem_map_of_mem mu) h1 e.symm
    exact ⟨⟨y, my, a1, a2, (j x m g.1 g.2).imp fun _ s => ⟨s.1.trans inf, s.2.trans a3.symm⟩⟩, w⟩
/-- LIVE: what passes its version's check gets its pages -/
theorem press_live (on : ∀ c, P.off c = false) {Y : Vs W} {ys d sd R c en ln own x t} {q : SReq W} (lm : lim o P A c = true) (m : (Y, true) ∈ row A q.hd.branch)
    (u : ∀ V ∈ row A q.hd.branch, V.1.s.par o = Y.s.par o → V = (Y, true)) (h : pressL o P d sd R (Y.chk o P ys) c en ln own q x = some t) :
    ∃ ps, press o P A d sd R ys c en ln own q x = some (t, ps) := by
  have p0 := (pressN_inv _ _ _ _ _ on (pressL_inv _ _ _ _ _ (on _) h).1).1
  simp only [ChainCircuits.press, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at p0
  obtain ⟨_, _, ls, ck, _, _, ⟨_, _⟩, _, e⟩ := p0
  obtain ⟨mm, l, pm, _, _, b, f, rfl⟩ := (Vs.chk_iff on).1 ck
  have g : ∀ x ∈ t.1.1.1.outs.zip t.1.1.2.1, (page o P ys x).isSome = true := fun x mx => by
    have mx := (of_mem_zip mx).2
    rw [← e] at mx
    obtain ⟨s, ms, es⟩ := mem_map.1 mx
    have : s.first = false ∨ s.fp = zero o ∨ ∃ y ∈ ys, o.H DomainTagNumber.stx y.text = s.text := by
      rcases mem_append.1 ms with ms | ms
      · obtain ⟨i, li, rfl⟩ := getElem_of_mem ms
        have := f ((q.outsAt P)[i]'(b ▸ li), l[i]) (mem_iff_getElem.2 ⟨i, by simp [← b, li], getElem_zip⟩)
        split at this; exact .inl (congrArg Shown.first this)
        split at this; exact .inr (.inl (congrArg Shown.fp this))
        cases Y
        · obtain ⟨y, f, _, e⟩ := (PS.line_iff on).1 this; exact .inr (.inr ⟨y, mem_of_find?_eq_some f, (congrArg Shown.text e).symm⟩)
        · obtain ⟨y, f, _, e⟩ := (PD.line_iff on).1 this; exact .inr (.inr ⟨y, mem_of_find?_eq_some f, (congrArg Shown.text e).symm⟩)
      · obtain ⟨_, _, rfl⟩ := mem_map.1 ms; exact .inl rfl
    unfold page; rw [← es]; split; rfl; split; rfl
    next a b => rcases this with g | g | ⟨y, my, g⟩
                · simp [g] at a
                · exact (b g).elim
                · rw [Option.isSome_map, find?_isSome]; exact ⟨y, my, by simp [g]⟩
  have : ∀ l : List (Note W × ChainCircuits.Shown W), (∀ x ∈ l, (page o P ys x).isSome = true) → ∃ pp, l.mapM (page o P ys) = some pp := fun l => by
    induction l with
    | nil => exact fun _ => ⟨_, rfl⟩
    | cons x l i => intro g; obtain ⟨_, a⟩ := Option.isSome_iff_exists.1 (g x (.head _)); obtain ⟨_, b⟩ := i fun y m => g y (.tail _ m); simp [a, b]
  obtain ⟨pp, g⟩ := this _ g
  exact ⟨_, by simp only [press, lm, guard, Option.pure_def, BranchPress.press_row m u (by rw [pm]; rfl), ite_true, h, g, Option.bind_eq_bind, Option.bind_some]; rfl⟩
end
/-- MINTS: shown by any device, paid, found by every reader with the same m -/
theorem shown_found {net ch rows} {A A' : Tab W4} (em : A'.m = A.m) {o : Ops W4} {P : Par} {Hs : Hist} {c : TransparentLane.Cf W4 Bytes} {a : Arch W4 (Hs.S W4)} (on : ∀ c, P.off c = false)
    (off : c.off = 0) (dn : c.dn = W4.ofNat) {s n lb hs ms s' x l d sd cd en k} {q : Lane.Out Nat}
    (h : (TransparentLane.laneNet net o c).block s n lb hs ms = .ok s') (hx : x ∈ (TransparentLane.reads c).secs ((TransparentLane.cutG lb).1, hs, ms)) (m : q ∈ x.1.2.2.outs)
    (sh : shwM o P A' d sd cd en k = some (q.kind, q.d, .ofNat q.w)) (r : TransparentLane.mintRows c lb hs ⊆ rows) (ml : l ∈ a.leaves) (f : ms.map (mintCm o) ⊆ l) :
    q ∈ TransparentLane.marks (ownRow o P A.m (cd.avk o d sd) (cd.view o sd)) x.1.2.2 ∧ lim o P A' cd = true ∧ Minted o P A.m (cd.avk o d sd) (cd.view o sd) (TransparentLane.mintRows c lb hs) q (Has o P Hs A a ch rows (cd.avk o d sd) (cd.view o sd)) :=
  have sh := Option.filter_eq_some_iff.1 sh
  have g := PD.shown_found (X := .inl A.m) (Xs := [.inl A.m]) (ch := []) on off dn h hx m (em ▸ sh.1) (.head _) r ml f
  ⟨shown_marked on (em ▸ sh.1) m, sh.2, g.1, fun i u => (g.2 i u).imp_right (has_of (by rw [found_eq]; exact subset_append_right ..))⟩
variable {net : UInt64} {chid pk : W4} {Kp : List U → W4} {P : Par} {ad : Nat} {v : Nat → Dial} (k : DialOk P v) {ch : List (Blk W4 × List (Mt W4))}
local notation "oK" => opsQuadK net chid pk Kp
local notation "H0" => Dial.h (v 0) P
local notation "FF" => famQ net chid pk Kp ad k
/-- APPROVED, MINED, FOUND. Any host. The reader's table A holds the device's row of the body's branch; a par names one version. -/
theorem whole_paid {Ver X} (tr : Safe.AllTrue FF Ver X) {B} (hB : Tg B) {L} {Lb : LaneB W4} {Check xs} {s : St W4 (Win W4 × Ch W4) × Lb.S}
    (h : AcceptedN oK P H0 (FF).sch L Lb Check xs ch s) {Y : Vs W4} {ms fl} {A A' : Tab W4} {t d : Nat} {sd en : W4} {R : ChainCircuits.Reads W4}
    {ys ln own x r} {cd : Card W4} {q : SReq W4} {b : Body W4} {M : List (Mean W4)}
    (rw : row A' b.branch ⊆ row A b.branch) (law : ∀ V ∈ all A', PS.Law oK V.s) (pi : BranchPress.pick oK (row A') q.hd = some (Y, fl))
    (pr : press oK ((FF).at' t) A' d sd R ys cd en ln own q x = some r) {into} (ap : approves (M.map (·.pg oK P)) into r.2 = true)
    (hm : ∀ m ∈ M, m.Z.s.has m.j = true ∧ m.Z.s.ver < 128 ∧ (Y.s.par oK = m.Z.s.par oK → Y = m.Z))
    (hb : b ∈ Safe.bodies (ch.map (·.1))) (e : r.1.1.1.1.txid = b.m oK P) :
    let C := clear1 FF ch ++ (stmtC (o := oK) (FF).at' L ch ++ (B ++ (devC ((FF).N t).sc.core (cd.avk oK d sd) q ++ calls oK P Y ys M)))
    (NC (oK).H (zero oK) B → LaneRun oK P Lb (xs.map (·.2.1)) ch s.2 → Safe.Fresh ch) →
    (NC (oK).H (zero oK) (C ++ X.flatMap (cl1 ad FF)) → Safe.Knows oK (FF).at' L Check (xs.map (·.2.2)) ch (Ans oK X L)) →
    OrBreak Kp (fun c => lanesQuad pk c.1 c.2) (oK).H (zero oK) (clear2 FF ch) X (cl2 FF) (OrBreak ByteBridge.hash (b3in net chid) (oK).H (zero oK) C X (cl1 ad FF)
      (Paid oK P (Has oK P H0 A (archS oK P H0 (FF).sch (ch.map (mb oK))) (ch.map (·.1)) ms) Y (cd.avk oK d sd) (cd.view oK sd) b r.1.1.1.1 r.2 M)) := by
  intro C fr kn
  refine (bytesQuad k tr (Tg_app.2 ⟨hB, Tg_app.2 ⟨devC_tg (scQuad k t).a _ _, Tg_app.2 ⟨Tg_flat fun _ => by unfold fpC; tg, Tg_flat fun _ => by unfold fpC; tg⟩⟩⟩) h.split.1 fun nc =>
    ⟨fr (nc.mono fun _ m => mem_append_left _ (mem_append_right _ (mem_append_right _ (mem_append_left _ m)))) h.split.2,
      (kn nc).imp fun t y ⟨e, m, it⟩ => hasQuad k tr nc m (by cases e <;> exact it)⟩).imp (·.imp fun ⟨nc2, c, Z, zb, H, _⟩ => ?_)
  obtain ⟨z, mz, ez⟩ := mem_map.1 (zb ▸ hb)
  obtain ⟨bl, m1, m2⟩ := mem_flatMap.1 hb
  obtain ⟨y, my, ey⟩ := mem_map.1 m2
  obtain ⟨u, mu, eu⟩ := mem_map.1 (mem_reverse.1 m1)
  have a3 := h.split.1.toNode.split.1.arch.2.2
  subst ez eu
  refine paid_of (N' := ((FF).N t).split _ nc2) (cx (F := FF) c t) (law _ (row_all (mem_of_find?_eq_some pi))) pi pr ap hm
    (fun _ u => mem_append_left _ (mem_append_right _ (mem_append_right _ (mem_append_right _ u)))) (And.imp_left (PD.FoundBy.imp · fun _ _ _ => has_of (subset_append_left ..)) ?_)
  exact BranchPress.found_any (N' := ((FF).N t).split _ nc2) c (cx (F := FF) c t) (cx (F := FF) c z.t) (fun V m => ⟨row_all (rw m), law _ (row_all m)⟩) (H.body z mz).1
    (mem_map_of_mem mu) my ey (by rw [a3]; exact mem_map_of_mem (mem_reverse.2 (mem_map_of_mem mu))) (subset_append_left ..) pi (press_inv pr).1
    (fun _ u => mem_append_left _ (mem_append_right _ (mem_append_right _ (mem_append_right _ ((mem_append.1 u).elim (mem_append_left _) fun u =>
      mem_append_right _ (mem_append_left _ u)))))) e
local notation "QQ" => Fam.at' FF (length ch)
/-- Seed alone: each note of the wallet is swept by Build, gets its pages under the row, and lives -/
theorem whole_seed {Ver X} (tr : Safe.AllTrue FF Ver X) {B} (hB : Tg B) {L} {Lb : LaneB W4} {Check xs} {s : St W4 (Win W4 × Ch W4) × Lb.S}
    (h : AcceptedN oK P H0 (FF).sch L Lb Check xs ch s) (wi : (QQ).Wide) (hm : (QQ).C ≤ (v ch.length).m)
    (wd : ∀ t < ch.length, (v t).p.room ≤ wideQuad P false (v ch.length).d) (dl : (QQ).own = false ∧ (QQ).C * Vs.cells QQ 1 0 ≤ (QQ).maxN ∧ (QQ).win.toNat < 2 ^ 63 ∧
      0 < (v ch.length).r ∧ ad ≤ 64) (room : ch.length + 1 < 2 ^ P.dH) {Y : Vs W4} (law : Y.s.Law oK) (ct : Y.Sized)
    (sz : 3 + Y.s.wide * Vs.cells QQ 1 0 ≤ 32768) {A : Tab W4} (my : (Y, true) ∈ row A (QQ).branch) (u : ∀ V ∈ row A (QQ).branch, V.1.s.par oK = Y.s.par oK → V = (Y, true))
    {KL sd i m bs ms} (w : (i, m) ∈ wallet oK P H0 A bs ms (now FF ch) [(KL, ad)] sd) {cap chg : U} (low z) (R : ChainCircuits.Reads W4)
    (val' : m.v ≤ P.MAX ∧ cap.toNat + chg.toNat = m.v.toNat) (age : P.x ch.length - (now FF ch).born P (m.cm oK) ≤ (v ch.length).R) :
    ∃ c en j, enrol oK P A KL ad sd (fun _ => zero oK) i = some (c, en) ∧ (∃ g ∈ DefaultFormat.found oK P A bs ms (c.avk oK ad sd) (c.view oK sd), g.nt = m ∧ g.j = j) ∧
    let au := c.avk oK ad sd; let vr := c.view oK sd; let x := (ch.length - 1) / P.E; let live := (now FF ch).live oK P H0
    let r : PS.Ask W4 := ⟨[((0, j), m)], [], 0, cap, chg, {}, zero oK, z⟩
    let sig := (⟨1, [KL (c.seed oK sd)], (oK).H DomainTagNumber.hv [vr]⟩ : Quo W4).rows oK (v ch.length).r ad [0]
    ∃ p ys q t, (∃ c0 j0, Y.req oK QQ au vr x r = some (c0, j0, ys, q)) ∧
      build oK QQ ((FF).Au ch.length) Y low live au vr x r [] = some (p, ys) ∧ press oK QQ A ad sd R ys c en none false p.q none = some t ∧
      ((FF).Au ch.length).ports (val oK) p.au (p.q.msg oK QQ) sig ⊆ t.1.1.1.2.2 ∧ ∀ fee ≤ cap.toNat,
      LivesOr net chid pk Kp ad k ch X B L Lb Check xs s (fun a => pakV oK au vr a.2) (fun j => (pakV oK au vr j).nk) { q with memo := p.q.hd.memo }
        (buildCk oK QQ live (fun a => pakV oK au vr a.2) x r.z r.lane q) p sig fee ch.length := by
  obtain ⟨_, mk, c, en, e, w⟩ := wallet_sound w
  cases mem_singleton.1 mk
  simp only [credit, mem_eraseDups, mem_map, mem_filter] at w
  obtain ⟨g, ⟨gm, acc⟩, rfl⟩ := w
  have hQ : (QQ).Ok := (FF).ok ch.length
  have e1 : enrol1 oK QQ KL ad sd i (fun _ => zero oK) = some (c, en) := by simpa only [enrol1, hQ.on, k.base.1.on] using (enrol_one k.base.1.on e).2
  have lm : lim oK QQ A c = true := by
    obtain ⟨_, u⟩ := Option.ite_none_right_eq_some.1 e1; cases u
    exact Bool.or_eq_true_iff.2 (.inr (any_eq_true.2 ⟨i, mem_range.2 (enrol_one k.base.1.on e).1, beq_self_eq_true _⟩))
  refine ⟨c, en, g.j, e, ⟨g, gm, rfl, rfl⟩, ?_⟩
  intro au vr x live r sig
  obtain ⟨p, ys, _, _, q, t, b, a, pr, po, l⟩ := whole_seedC k tr hB h wi hm wd dl room law ct sz e1 low z R acc val' age
  obtain ⟨_, _, _, _, _, _, Bt, _⟩ := Vs.build_built (rg := False) hQ b (fun y m => by
    cases mem_singleton.1 m; simp only [accept, k.base.1.on, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at acc; exact acc.1.1) nofun
  obtain ⟨ps, pe⟩ := press_live hQ.on lm (Bt.ok.branch ▸ my) (Bt.ok.branch ▸ u) pr
  obtain ⟨k0, a0, _⟩ := Option.bind_eq_some_iff.1 a
  refine ⟨p, ys, q, _, ⟨_, _, a⟩, ?_, pe, po, l⟩
  have : ask oK QQ Y au vr x r [] = some r := Option.bind_eq_some_iff.2 ⟨(), gd.2 (Bool.or_true _), Option.bind_eq_some_iff.2 ⟨k0, a0, rfl⟩⟩
  rw [build, this]; exact b
theorem pars (Ka Kb) : (([vsDf Ka, vsDv Kb, vsLT Ka, .inl (ps1 Ka)] : List (Vs W4)).map (·.s.par oK)).Nodup :=
  show ([(2, 8, 2, 49), (3, 49, 2, 49), (4, 8, 16, 49), (1, 8, 2, 49)].map fun x : Nat × Nat × Nat × Nat =>
    numW (x.1 + 2 ^ 64 * x.2.1 + 2 ^ 128 * x.2.2.1 + 2 ^ 192 * x.2.2.2 : Nat)).Nodup by decide +kernel
theorem laws (Ka Kb) : ∀ V ∈ [vsDf Ka, vsDv Kb, vsLT Ka], PS.Law oK V.s := by
  simp only [forall_mem_cons]
  have L : PS.Law oK (ps1 Ka) := lawGap Ka
  exact ⟨⟨L.xor, L.un, L.g, show 2 < 128 by decide⟩, PD.law_bytes rfl (by decide) (by decide), ⟨L.xor, L.un, L.g, show 4 < 128 by decide⟩, nofun⟩
end LedgerRules.ChainCircuits.DefaultFormat
#print axioms LedgerRules.ChainCircuits.DefaultFormat.whole_paid
#print axioms LedgerRules.ChainCircuits.DefaultFormat.shown_found
#print axioms LedgerRules.ChainCircuits.DefaultFormat.into_spec
#print axioms LedgerRules.ChainCircuits.DefaultFormat.press_live
#print axioms LedgerRules.ChainCircuits.DefaultFormat.whole_seed
