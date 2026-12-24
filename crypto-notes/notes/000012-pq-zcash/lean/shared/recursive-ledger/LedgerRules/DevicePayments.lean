import LedgerRules.MemoTailWords
import LedgerRules.DevicePress
/-! The payment end theorems on the device (pressK), whole requests. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.ChainCircuits.DevicePress
open List Safe Safe.Fam DefaultFormat
section
open PS hiding gd
open Vs
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par}
theorem sweep_till {V : Vs W} {Au low live au vr x z lane tl} (hP : P.Ok) (ow : P.own = false) (L : V.s.Law o) (ct : V.Sized) (hN : P.C * cells P 1 0 ≤ P.maxN)
    (sz : 3 + V.s.wide * cells P 1 0 ≤ 32768)
    {a : Acct} {m : Note W} {cap chg : U} (pk : m.pk = (pakV o au vr a.2).pk o P) (v : m.v ≤ P.MAX) (e : cap.toNat + chg.toNat = m.v.toNat)
    (lv : live ((pakV o au vr a.2).mkk o P m) = true) (tb : tl < 2 ^ 32) (w : x + P.win.toNat + 1 < 2 ^ 64) :
    (V.build o P Au low live au vr x ⟨[(a, m)], [], 0, cap, chg, { till := tl }, lane, z⟩).isSome = true := by
  have v := UInt64.le_iff_toNat_le.1 v
  have dr : ∀ (l : W → Bool) c s mm (n : Nat) (f : Nat → W), 2 + n ≤ P.maxN → l ((pakV o au vr a.2).mkk o P m) = true → List.length mm ≤ 2 → (draft o P l (fun a => pakV o au vr a.2) x
      ⟨[(a, m)], [(c, chg.toNat, s)] ++ (range n).map fun a => (zero o, 0, f a), 0, cap.toNat, c, mm, { till := tl }⟩ z [] none lane).isSome = true := fun l c s mm n f hn h k => by
    rw [draft_eq, if_pos]; rfl
    simp [bGuard, bTot, bW, bN, bOuts, bFold, ow, sumO, sumV, h, UInt64.size, Function.comp_def, map_const', filter_eq_self.2]; omega
  have := Vs.cells_le hP.C.1 1 0
  obtain ⟨d, a0⟩ := Option.isSome_iff_exists.1 (dr (fun _ => true) (zero o) (zero o) [V.s.par o, o.num true.toNat] 0 (fun _ => z) (by omega) rfl (Nat.le_refl _))
  have rq : V.req o P au vr x ⟨[(a, m)], [], 0, cap, chg, { till := tl }, lane, z⟩ = some _ := Option.bind_eq_some_iff.2 ⟨_, Option.bind_eq_some_iff.2 ⟨d, a0, rfl⟩, rfl⟩
  obtain ⟨p, b⟩ := Option.isSome_iff_exists.1 (build_some (Au := Au) (low := low) hP (dr live _ _ [] (P.C * cells P 1 0 - (1 + 0 + 1)) _ (by omega) lv (Nat.zero_le _)))
  have hi : ∀ y ∈ [(a, m)], y.2.pk = (pakV o au vr y.1.2).pk o P := fun y h => by cases mem_singleton.1 h; exact pk
  exact Vs.build_answers hP ow L ct rq b hi nofun sz nofun
/-- the device answers on what Build returns, given an expiry or a window -/
theorem build_pressK (hP : P.Ok) {tab : List BrRow} {rr cc sp A} {V : Vs W} (tb : tab.find? (·.par.branch == P.branch) = some ⟨P, rr, cc, sp⟩) (my : (V, true) ∈ row A P.branch)
    (u : ∀ Z ∈ row A P.branch, Z.1.s.par o = V.s.par o → Z = (V, true)) {d sd} {c : Card W} (lm : lim o P A c = true) (t1 : c.t.toNat ≤ rr ∧ c.t.toNat ≤ sp) {Au low live x r p0 p ys w}
    (h : V.build o P Au low live (c.avk o d sd) (c.view o sd) x r = some (p0, ys)) (lw : w.length = cc.toNat * p0.q.hd.As.length) (ep : p = p0.withMemo (p0.q.hd.memo ++ w)) (tl : r.ext.till ≠ 0 ∨ P.win ≠ 0)
    (hi : ∀ y ∈ r.ins, y.2.pk = (pakV o (c.avk o d sd) (c.view o sd) y.1.2).pk o P) {R : ChainCircuits.Reads W} {one sole y s ln own}
    (e : R.surplus o P p.q.hd y = some s) (nz : ∀ u ∈ y, R.dig u ≠ zero o) (so : (ln.isSome || own) = true → y.all sole = true) (lc : ln.all (· < A.cap) = true := by rfl) : ∃ t,
    pressK o A d sd R one sole tab ys [] c (c.tag o d sd) ln own ⟨p.q, [], none, false⟩ y = some t ∧ t.1.2.1 = if r.ins = [] then [] else [(c.key, p.q.msg o P)] := by
  obtain ⟨t, pr, sg⟩ := Vs.press_tail (ln := ln) (own := own) hP h lw hi (ep ▸ e) nz
  obtain ⟨_, _, _, q, _, _, a, B, _, k⟩ := Vs.build_tail (rg := False) hP h lw hi nofun
  have fu : (!cc || p.q.hd.full P) = true := by cases cc; rfl; simp [ep, Hd.full, Plan.withMemo, lw]
  rw [← ep] at pr sg B k
  have br := B.ok.branch
  obtain ⟨ps, pe⟩ := press_live hP.on lm (br ▸ my) (br ▸ u) pr
  obtain ⟨_, k⟩ := Option.isSome_iff_exists.1 k
  obtain ⟨_, _, pm, _⟩ := (Vs.chk_iff hP.on).1 k
  have en : p.q.ends = true := tl.elim (fun tl => by
      have : p.q.hd.till ≠ 0 := fun g => tl (by have := B.hd.2.2.2; rw [g] at this; rw [← (Vs.req_inv a).2.2.2.1]; exact this.symm)
      simp [SReq.ends, this]) fun w => by simpa [w] using B.ok.life.ends B.ok.win (length_pos_iff.1 (B.ok.cells_pos hP).1)
  obtain ⟨z, a, _, b⟩ := pressK_live (B := ⟨P, rr, cc, sp⟩) (gs := []) (l := false) (one := one) (br ▸ tb) hP.on fu pe (BranchPress.pick_of (br ▸ my) (br ▸ u) (by rw [pm]; rfl))
    ⟨B.ok.lo, by simp [SReq.hi, B.ok.lo, B.ok.As, Plan.lks]⟩ (B.disp hP).2.1 ((B.disp hP).2.2.2.2.1.trans B.hd.1.symm) ⟨en, by simp [BrRow.fits, Card.fits, t1], lc⟩ so
  exact ⟨z, a, by rw [b]; exact sg⟩
end
variable {net : UInt64} {chid pk : W4} {Kp : List U → W4} {P : Par} {ad : Nat} {v : Nat → Dial} (k : DialOk P v) {ch : List (Blk W4 × List (Mt W4))}
local notation "oK" => opsQuadK net chid pk Kp
local notation "H0" => Dial.h (v 0) P
local notation "FF" => famQ net chid pk Kp ad k
local notation "QQ" => Fam.at' FF (length ch)
/-- whole_paid on pressK -/
theorem paidK {Ver X} (tr : Safe.AllTrue FF Ver X) {B} (hB : Tg B) {L} {Lb : LaneB W4} {Check xs} {s : St W4 (Win W4 × Ch W4) × Lb.S}
    (h : AcceptedN oK P H0 (FF).sch L Lb Check xs ch s) {Y : Vs W4} {ms fl} {A A' : Tab W4} {t d : Nat} {sd en : W4} {R : ChainCircuits.Reads W4}
    {one sole tab ys gs ln own x r} {cd : Card W4} {F : FReq W4} {b : Body W4} {M : List (Mean W4)}
    (rw : row A' b.branch ⊆ row A b.branch) (law : ∀ V ∈ all A', PS.Law oK V.s) (pi : BranchPress.pick oK (row A') F.q.hd = some (Y, fl))
    (tb : ∀ B ∈ tab, ∀ k, B.par.off k = false) (tq : ∀ B ∈ tab, B.par.branch = F.q.hd.branch → B.par = (FF).at' t) (wh : F.whole = true)
    (pr : pressK oK A' d sd R one sole tab ys gs cd en ln own F x = some r) {into} (ap : approvesK (M.map (·.pg oK P)) into [] r.2 = true)
    (hm : ∀ m ∈ M, m.Z.s.has m.j = true ∧ m.Z.s.ver < 128 ∧ (Y.s.par oK = m.Z.s.par oK → Y = m.Z))
    (hb : b ∈ Safe.bodies (ch.map (·.1))) (e : r.1.1.1.txid = b.m oK P) :
    let C := clear1 FF ch ++ (stmtC (o := oK) (FF).at' L ch ++ (B ++ (devC ((FF).N t).sc.core (cd.avk oK d sd) F.q ++ calls oK P Y ys M)))
    (NC (oK).H (zero oK) B → LaneRun oK P Lb (xs.map (·.2.1)) ch s.2 → Safe.Fresh ch) →
    (NC (oK).H (zero oK) (C ++ X.flatMap (cl1 ad FF)) → Safe.Knows oK (FF).at' L Check (xs.map (·.2.2)) ch (Ans oK X L)) →
    OrBreak Kp (fun c => lanesQuad pk c.1 c.2) (oK).H (zero oK) (clear2 FF ch) X (cl2 FF) (OrBreak ByteBridge.hash (b3in net chid) (oK).H (zero oK) C X (cl1 ad FF)
      (DefaultFormat.Paid oK P (DefaultFormat.Has oK P H0 A (archS oK P H0 (FF).sch (ch.map (mb oK))) (ch.map (·.1)) ms) Y (cd.avk oK d sd) (cd.view oK sd) b r.1.1.1 (Pg.base r.2) M)) := by
  obtain ⟨g, u, _⟩ := pressK_whole tb pr wh
  obtain ⟨Q, a, p⟩ := Option.bind_eq_some_iff.1 g
  have a := (Option.filter_eq_some_iff.1 a).1
  obtain ⟨Z, m, rfl⟩ := mem_map.1 (mem_of_find?_eq_some a)
  exact whole_paid k tr hB h rw law pi (tq Z m (beq_iff_eq.1 (find?_some (p := fun Q : Par => Q.branch == F.q.hd.branch) a)) ▸ p) (u _ _ ▸ ap) hm hb e
/-- whole_seed on pressK, with an expiry or a window; cw: the cc words, if the dial is on (the family is the tower's: no test of cc) -/
theorem seedK {Ver X} (tr : Safe.AllTrue FF Ver X) {B} (hB : Tg B) {L} {Lb : LaneB W4} {Check xs} {s : St W4 (Win W4 × Ch W4) × Lb.S}
    (h : AcceptedN oK P H0 (FF).sch L Lb Check xs ch s) (wi : (QQ).Wide) (hm : (QQ).C ≤ (v ch.length).m)
    (wd : ∀ t < ch.length, (v t).p.room ≤ wideQuad P false (v ch.length).d) (dl : (QQ).own = false ∧ (QQ).C * Vs.cells QQ 1 0 ≤ (QQ).maxN ∧ (QQ).win.toNat < 2 ^ 63 ∧
      0 < (v ch.length).r ∧ ad ≤ 64) (room : ch.length + 1 < 2 ^ P.dH) {Y : Vs W4} (law : Y.s.Law oK) (ct : Y.Sized)
    (sz : 3 + Y.s.wide * Vs.cells QQ 1 0 ≤ 32768) {A : Tab W4} (my : (Y, true) ∈ row A (QQ).branch) (u : ∀ V ∈ row A (QQ).branch, V.1.s.par oK = Y.s.par oK → V = (Y, true))
    {KL sd i m bs ms} (w : (i, m) ∈ wallet oK P H0 A bs ms (now FF ch) [(KL, ad)] sd) {cap chg : U} (low z) (R : ChainCircuits.Reads W4) (one sole)
    {tab : List BrRow} {rr cc sp} {cw : Plan W4 → List W4} (lw : ∀ p, (cw p).length = cc.toNat * p.q.hd.As.length) (tb : tab.find? (·.par.branch == (QQ).branch) = some ⟨QQ, rr, cc, sp⟩) (r0 : 0 < rr ∧ 0 < sp) {tl} (tt : (tl ≠ 0 ∨ (QQ).win ≠ 0) ∧ (tl = 0 ∨ ch.length ≤ tl) ∧ tl < 2 ^ 32)
    (val' : m.v ≤ P.MAX ∧ cap.toNat + chg.toNat = m.v.toNat) (age : P.x ch.length - (now FF ch).born P (m.cm oK) ≤ (v ch.length).R) :
    ∃ c en j, DefaultFormat.enrol oK P A KL ad sd (fun _ => zero oK) i = some (c, en) ∧ (∃ g ∈ DefaultFormat.found oK P A bs ms (c.avk oK ad sd) (c.view oK sd), g.nt = m ∧ g.j = j) ∧
    let au := c.avk oK ad sd; let vr := c.view oK sd; let x := (ch.length - 1) / P.E; let live := (now FF ch).live oK P H0
    let r : PS.Ask W4 := ⟨[((0, j), m)], [], 0, cap, chg, { till := tl }, zero oK, z⟩
    let sig := (⟨1, [KL (c.seed oK sd)], (oK).H DomainTagNumber.hv [vr]⟩ : Quo W4).rows oK (v ch.length).r ad [0]
    ∃ p0 p ys q t, (∃ c0 j0, Y.req oK QQ au vr x r = some (c0, j0, ys, q)) ∧
      DefaultFormat.build oK QQ ((FF).Au ch.length) Y low live au vr x r [] = some (p0, ys) ∧ p = p0.withMemo (p0.q.hd.memo ++ cw p0) ∧
      Y.shapeT QQ cc p.q.hd = true ∧ pressK oK A ad sd R one sole tab ys [] c en none false ⟨p.q, [], none, false⟩ none = some t ∧
      ((FF).Au ch.length).ports (val oK) p.au (p.q.msg oK QQ) sig ⊆ t.1.2.1 ∧ ∀ fee ≤ cap.toNat,
      LivesOr net chid pk Kp ad k ch X B L Lb Check xs s (fun a => pakV oK au vr a.2) (fun j => (pakV oK au vr j).nk) { q with memo := p.q.hd.memo }
        (buildCk oK QQ live (fun a => pakV oK au vr a.2) x r.z r.lane q) p sig fee ch.length := by
  obtain ⟨_, mk, c, en, e, w⟩ := wallet_sound w
  cases mem_singleton.1 mk
  simp only [DefaultFormat.credit, mem_eraseDups, mem_map, mem_filter] at w
  obtain ⟨g, ⟨gm, acc⟩, rfl⟩ := w
  have hQ : (QQ).Ok := (FF).ok ch.length
  have e1 : enrol1 oK QQ KL ad sd i (fun _ => zero oK) = some (c, en) := by simpa only [enrol1, hQ.on, k.base.1.on] using (enrol_one k.base.1.on e).2
  have lm : lim oK QQ A c = true := by
    obtain ⟨_, u⟩ := Option.ite_none_right_eq_some.1 e1; cases u
    exact Bool.or_eq_true_iff.2 (.inr (any_eq_true.2 ⟨i, mem_range.2 (enrol_one k.base.1.on e).1, beq_self_eq_true _⟩))
  refine ⟨c, en, g.j, e, ⟨g, gm, rfl, rfl⟩, ?_⟩
  intro au vr x live r sig
  have ac := acc
  simp only [accept, k.base.1.on, Bool.false_or, Bool.and_eq_true, beq_iff_eq, any_eq_true, contains_iff_mem] at ac
  have : x ≤ ch.length - 1 := Nat.div_le_self ..
  have := Nat.pow_le_pow_right (n := 2) (by omega) k.base.1.d.2
  obtain ⟨⟨p0, ys⟩, b⟩ := Option.isSome_iff_exists.1 (sweep_till (tl := tl) (Au := (FF).Au ch.length) (low := low) (live := live)
    (x := x) (z := z) (lane := zero oK) (a := (0, g.j)) hQ dl.1 law ct dl.2.1 sz ac.1.1 val'.1 val'.2 ac.2 tt.2.2 (by have := dl.2.2.1; omega))
  have hi : ∀ y ∈ r.ins, y.2.pk = (pakV oK au vr y.1.2).pk oK QQ := fun y g => by cases mem_singleton.1 g; exact ac.1.1
  obtain ⟨sh, c0, j0, q, _, _, a, Bt, _⟩ := Vs.build_tail (rg := False) hQ b (lw p0) hi nofun
  generalize ep : p0.withMemo (p0.q.hd.memo ++ cw p0) = p at sh Bt
  obtain ⟨e5, e2, _, e4, _⟩ := Vs.req_inv a
  obtain ⟨rfl, hs, po⟩ := single_rows e1 dl.2.2.2.1 (k.each ch.length).2 dl.2.2.2.2 (p.q.msg oK QQ)
  have t1 : c.t.toNat ≤ rr ∧ c.t.toNat ≤ sp := by obtain ⟨_, u⟩ := Option.ite_none_right_eq_some.1 e1; cases (Prod.mk.inj (Option.some.inj u)).1; exact r0
  obtain ⟨t, pr, sg⟩ := build_pressK (ln := none) (own := false) (one := one) (sole := sole) hQ tb my u lm t1 b (lw p0) ep.symm tt.1 hi
    (no_section R (ep ▸ (Vs.build_lane b :)) (Bt.hd.2.2.1.trans (congrArg Ext.coin e4)) (Bt.hd.1.trans e2)) nofun nofun
  have pa : p.au = au := (Bt.au.resolve_right fun g => cons_ne_nil _ _ (e5.symm.trans g.1)).2.2
  have ln := congrArg length h.split.1.toNode.split.1.arch.2.2
  have u' := P.x_hi ch.length; have := k.base.1.lag
  have wx : P.x ch.length ≤ x := Nat.div_le_div_right (Nat.sub_le ..)
  rw [← show p.au = c.avk oK ad sd from pa] at hs
  obtain ⟨k0, a0, _⟩ := Option.bind_eq_some_iff.1 a
  have ak : ask oK QQ Y au vr x r [] = some r := Option.bind_eq_some_iff.2 ⟨(), gd.2 (Bool.or_true _), Option.bind_eq_some_iff.2 ⟨k0, a0, rfl⟩⟩
  refine ⟨p0, p, ys, q, t, ⟨_, _, a⟩, by rw [DefaultFormat.build, ak]; exact b, ep.symm, sh, pr, by rw [sg, if_neg (cons_ne_nil _ _)]; exact po, fun fee hf => ?_⟩
  subst ep
  refine whole_payT (r := r) (sig := sig) k tr hB h wi hm wd a b (lw p0) (Nat.le_refl _) (fun y g => ?_) (.inl rfl) tt.2.1
    (by rw [Nat.add_mul] at u' ⊢; omega) (.inr (Nat.le_add_right_of_le wx)) hf room hs
  cases mem_singleton.1 g
  refine ⟨acc, by rw [take_of_length_le (by simpa [leavesM] using Nat.le_of_eq ln)]; exact ac.1.2, ?_⟩
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.min_le_right ..)) (Nat.le_trans (Nat.le_of_eq (Nat.one_mul _)) age)
end LedgerRules.ChainCircuits.DevicePress
#print axioms LedgerRules.ChainCircuits.DevicePress.paidK
#print axioms LedgerRules.ChainCircuits.DevicePress.seedK
