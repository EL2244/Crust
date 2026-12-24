import LedgerRules.SeedRecovery
/-! Recovery from any WitClean on the plain family (the recursive design's end): the node under the row, re-joining, view, quorums above r. -/
set_option linter.deprecated false
namespace LedgerRules.ChainCircuits.DevicePress
open List DefaultFormat Safe TransparentLane LedgerRules.ChainCircuits.SingleDevice Safe.Fam
open PS hiding gd
/-- the history list of a witness may grow (it is no part of the recursive design's list) -/
theorem wit_more {W} [DecidableEq W] {o : Ops W} {P Hs} {F : Fam o P Hs} {Sg ch D D2 E} (w : WitClean F Sg ch D D2) (n : ¬ D2 ⊆ D) (nc : NC o.H (zero o) (D2 ++ E)) : WitClean F Sg ch D (D2 ++ E) := by
  obtain ⟨_, c, Z, e, H, L⟩ := w
  have k {l : List (Safe.Call W)} (h : (if l ⊆ D2 then [] else l ++ D2) ⊆ D) : (if l ⊆ D2 ++ E then [] else l ++ (D2 ++ E)) ⊆ D := by
    split at h
    · rw [if_pos (Subset.trans ‹_› (subset_append_left ..))]; exact h
    · exact (n (append_subset.1 h).2).elim
  refine ⟨nc, c, Z, e, { H with body := fun z m => ⟨{ (H.body z m).1 with v := fun j l => ?_ }, (H.body z m).2⟩, file := fun z m => k (H.file z m) }, { L with }⟩
  obtain ⟨a, b, d, f⟩ := (H.body z m).1.v j l
  obtain ⟨d1, d2⟩ := append_subset.1 d
  exact ⟨a, b, append_subset.2 ⟨d1, k d2⟩, f⟩
section
variable {nt : Prim} {c : Cf W4 Bytes} {KL : Nat → W4 → W4 × W4} {occ : W4 → Card W4 → SReq W4 → Bool} {T T0 : Table W4} {B : Branch W4} {o : Ops W4} {seed : Nat}
/-- what she compares at a join -/
def joinHead (o : Ops W4) (d : Nat) (R : Roster W4) (z : Option Text) : List W4 :=
  (R.quo o).au o d :: (val o).n R.t :: o.num R.ks.length :: if R.lz = zero o then [] else z.toList.flatMap fun z => (z.less ++ z.keys).map .ofNat
/-- RE-JOIN: roster, lane text (unless lz = 0) and seed give the card -/
theorem give_join {br R z} (tb : T.at? br = some B) (al : R.label.toNat % 256 = B.alg) (t : 2 ≤ R.t)
    (lz : (R.lz == zero o || z.any fun z => z.th' != 1 && lzRead nt o c seed (KL B.alg) z (acctSeed nt seed) R) = true)
    (ck : (R.cks o (KL B.alg) (T.dev.foldr (min ·.tmax) (2 ^ B.d)) B.d (acctSeed nt seed)).all (·.2) = true) : let k := R.card o (KL B.alg) B.d (acctSeed nt seed)
    give nt o T KL c occ seed .new (.see 9 (joinHead o B.d R z)) br (.join R z) = some (.card (k, k.tag o B.d (acctSeed nt seed))) := by
  intro k
  have (x : W4) : x.toNat < 256 ^ 32 := x.toNat_lt
  have dv : SingleDevice.device nt o T KL c occ seed br (.join R z) = some (⟨9, joinHead o B.d R z, [banner o B.d (acctSeed nt seed) k], none, [], .z⟩, .card (k, k.tag o B.d (acctSeed nt seed))) := by
    simp only [SingleDevice.device, tb, Option.filter, Ask.alg, Ask.lq, Ask.card, Option.all_some, Option.all_none, al, beq_self_eq_true, Bool.and_self, ite_true, Option.bind_some, Table.enrol, enrolK, t, enrolN,
      B.on, Bool.false_or, lz, ChainCircuits.enrol, ck, Option.map_some]; rfl
  simp [give, SingleDevice.release, dv, Option.filter, Who.act, yes, Screen.fit, Screen.rows, -Nat.reducePow, this]; decide
/-- a join that once passed passes under every later table -/
theorem rejoin {br br0 w a R z y} (f : T0.rows <+: T.rows) (tb : T.at? br = some B) (h : give nt o T0 KL c occ seed w a br0 (.join R z) = some (.card y)) :
    give nt o T KL c occ seed .new (.see 9 (joinHead o B.d R z)) br (.join R z) = some (.card y) := by
  simp only [give, SingleDevice.release, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.filter_eq_some_iff] at h
  obtain ⟨_, _, _, _, ⟨_, _⟩, ⟨h, _⟩, rfl⟩ := h
  simp only [SingleDevice.device, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.filter_eq_some_iff, Prod.mk.injEq, Ans.card.injEq, Ask.alg, Option.all_some, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨b, ⟨t0, al, _⟩, _, e, _, rfl⟩ := h
  obtain ⟨l, p⟩ := f
  have ok := (Option.filter_eq_some_iff.1 tb).2
  have ns := Table.no_strand (later := l.map (·.row)) e (by rw [Table.dev, ← map_append, p]; exact (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 ok).1).2)
  rw [Table.dev, ← map_append, p] at ns
  obtain ⟨e1, e2⟩ := (at_ok tb).2.2.2.2 b (p ▸ mem_append_left _ (at_ok t0).1)
  simp only [Table.enrol, t0, Option.bind_some, enrolK, enrolN, ChainCircuits.enrol, b.on, Bool.false_or, Option.ite_none_right_eq_some, Option.some.injEq, e1, e2] at e
  obtain ⟨t, lz, ck, rfl⟩ := e
  refine give_join tb (al.trans e1) t lz ?_
  simp only [Roster.cks, all_cons, all_nil, Bool.and_eq_true, decide_eq_true_eq] at ck ⊢
  refine ⟨⟨⟨⟨⟨ck.1.1.1.1.1, ?_⟩, ck.1.1.1.2⟩, ck.1.1.2⟩, ck.1.2⟩, ck.2⟩
  have : R.t.toNat ≤ 2 ^ B.d := Nat.le_trans ck.1.1.1.2 ck.1.1.2
  rw [Table.dev]; generalize T.rows.map (·.row) = u at ns
  induction u with | nil => exact this | cons x u i => exact Nat.le_min.2 ⟨ns x (.head _), i fun _ m => ns _ (.tail _ m)⟩
/-- the host gets avk and view root from any holder -/
theorem give_view {br Q vr i w k en} (tb : T.at? br = some B) (h : Holds nt KL seed o T B Q vr i w k en) :
    ∃ l, give nt o T KL c occ seed w (.see 5 []) br (.view k en) = some (.words (Q.au o B.d :: vr :: l)) := by
  obtain ⟨⟨m1, m2, m3⟩, rfl, rfl', rfl, -, lm, -, wh⟩ := h
  have (x : W4) : x.toNat < 256 ^ 32 := x.toNat_lt
  have r : (!k.single || k.root == root o ChainCircuits.DomainTagNumber.kn B.d [o.H ChainCircuits.DomainTagNumber.kl [(KL B.alg (k.seed o (acctSeed nt seed))).1, (KL B.alg (k.seed o (acctSeed nt seed))).2]]) = true := by
    cases g : k.single; rfl; simpa using m3 g
  obtain ⟨l, dv⟩ : ∃ l, SingleDevice.device nt o T KL c occ seed br (.view k (k.tag o B.d (acctSeed nt seed))) =
      some (⟨5, [Q.au o B.d], [banner o B.d (acctSeed nt seed) k], none, [], .z⟩, .words (Q.au o B.d :: k.view o (acctSeed nt seed) :: l)) := ⟨_, by
    simp only [SingleDevice.device, tb, Option.filter, Ask.alg, Ask.lq, Ask.card, Option.all_some, Option.all_none, m1, ← m2, beq_self_eq_true, Bool.true_and]
    rw [m2, if_pos r]; simp only [Option.bind_some, Card.ok, lm, beq_self_eq_true, Bool.or_true, Bool.and_self, ite_true, rfl']; rfl⟩
  refine ⟨l, ?_⟩
  obtain rfl | ⟨a, rfl, h1, h2, h3⟩ := wh <;> simp [give, SingleDevice.release, Option.filter, Who.act, Act.under, yes, Screen.fit, Screen.rows, banner, -Nat.reducePow, *] <;> decide
end
section
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par}
theorem sweep_wide {V : Vs W} {Au low live au vr x z lane tl t r bs} (hP : P.Ok) (ow : P.own = false) (L : V.s.Law o) (ct : V.Sized) (c1 : Vs.cells P 1 0 = 1) (r0 : 0 < r) (w1 : 1 ≤ (t + r - 1) / r)
    (hN : P.C * ((t + r - 1) / r) ≤ P.maxN) (sz : 3 + V.s.wide * ((t + r - 1) / r) ≤ 32768) {a : Acct} {m : Note W} {cap chg : U} (pk : m.pk = (pakV o au vr a.2).pk o P) (v : m.v ≤ P.MAX)
    (e : cap.toNat + chg.toNat = m.v.toNat) (lv : live ((pakV o au vr a.2).mkk o P m) = true) (tb : tl < 2 ^ 32) (w : x + P.win.toNat + 1 < 2 ^ 64) :
    (DefaultFormat.buildW o P Au V low live au vr x ⟨[(a, m)], [], 0, cap, chg, { till := tl }, lane, z⟩ [] t r bs).isSome = true := by
  have v := UInt64.le_iff_toNat_le.1 v
  have dr : ∀ z (l : W → Bool) c s mm (f : List W), 2 + f.length ≤ P.maxN → l ((pakV o au vr a.2).mkk o P m) = true → List.length mm ≤ 2 → (draft o P l (fun a => pakV o au vr a.2) x
      ⟨[(a, m)], [(c, chg.toNat, s)] ++ f.map fun a => (zero o, 0, a), 0, cap.toNat, c, mm, { till := tl }⟩ z [] none lane).isSome = true := fun z l c s mm f hn h k => by
    rw [draft_eq, if_pos]; rfl
    simp [bGuard, bTot, bW, bN, bOuts, bFold, ow, sumO, sumV, h, UInt64.size, Function.comp_def, map_const', filter_eq_self.2]; omega
  have := Vs.cells_le hP.C.1 1 0; rw [c1] at this
  have := Nat.mul_le_mul_left P.C w1
  generalize ez : (PS.Ask.quo o ⟨[(a, m)], [], 0, cap, chg, { till := tl }, lane, z⟩ 0 t r bs).z = z'
  obtain ⟨d, a0⟩ := Option.isSome_iff_exists.1 (dr z' (fun _ => true) (zero o) (zero o) [V.s.par o, o.num true.toNat] [] (by simp; omega) rfl (Nat.le_refl _))
  have r1 : V.s.req o P true au vr x ⟨[(a, m)], [], 0, cap, chg, { till := tl }, lane, z'⟩ = some _ := Option.bind_eq_some_iff.2 ⟨d, a0, rfl⟩
  have rq : V.req o P au vr x ⟨[(a, m)], [], 0, cap, chg, { till := tl }, lane, z'⟩ = some _ := Option.bind_eq_some_iff.2 ⟨_, r1, rfl⟩
  obtain ⟨ex, e1, e2⟩ := more_eq (o := o) (P := P) d.ck 1 0 ((t + r - 1) / r)
  obtain ⟨p, b⟩ := Option.isSome_iff_exists.1 (build_some (Au := Au) (low := low) hP (dr z' live _ _ [] (((range (P.C * Vs.cells P 1 0 - (1 + 0 + 1))).map fun a : Nat => o.H DomainTagNumber.sco [d.ck, o.num a, zero o, zero o]) ++ ex)
    (by rw [length_append, length_map, length_range, e2, c1, Nat.mul_sub]; omega) lv (Nat.zero_le _)))
  rw [map_append, map_map, ← e1] at b
  subst ez
  exact wide_answers hP ow L ct r0 (Option.bind_eq_some_iff.2 ⟨(), gd.2 (Bool.or_true _), Option.bind_eq_some_iff.2 ⟨_, r1, rfl⟩⟩) rq b (fun y h => by cases mem_singleton.1 h; exact pk) nofun
    (by show 3 + _ * max (Vs.cells P 1 0) _ ≤ _; rw [c1, Nat.max_eq_right w1]; exact sz) nofun
end
theorem wide_give {nt c KL occ seed} {o : Ops W4} {T : Table W4} {B P} {Y : Vs W4} {Q : Quo W4} {Au low live vr x j m cap chg tl z p ys i w cd en bs} (hP : P.Ok) (num : NumInj o) (tb : T.at? P.branch = some B) (eP : B.par = P)
    (cc : (B.cc || B.au == .e) = false) (my : (Y, true) ∈ B.memo) (u : ∀ Z ∈ B.memo, Z.1.s.par o = Y.s.par o → Z = (Y, true)) (law : Y.s.Law o) (ow : P.own = false) (c1 : Vs.cells P 1 0 = 1)
    (t : 1 ≤ (Q.t.toNat + B.r - 1) / B.r ∧ Q.t.toNat ≤ B.tmax) (n : Q.ks.length < 2 ^ 64) (pk : m.pk = (pakV o (Q.au o B.d) vr j).pk o P) (tt : tl ≠ 0 ∨ P.win ≠ 0)
    (b : DefaultFormat.buildW o P Au Y low live (Q.au o B.d) vr x ⟨[((0, j), m)], [], 0, cap, chg, { till := tl }, zero o, z⟩ [] Q.t.toNat B.r bs = some (p, ys)) (nc : NC o.H (zero o) (meanC o P Y ys (Q.au o B.d) vr chg p.q))
    (h : Holds nt KL seed o T B Q vr i w cd en) : give nt o T KL c occ seed w (.pay { sweepM o P (Q.au o B.d) x tl cap m.v with cells := ((Q.t.toNat + B.r - 1) / B.r : Nat) } none (names o 0 [m]).head?) P.branch
      (.press cd en ys p.q none) = some (.sigs [((Q.ks.getD i (zero o, zero o)).1, p.q.msg o P)] []) := by
  have hi : ∀ y ∈ [(((0, j) : Acct), m)], y.2.pk = (pakV o (Q.au o B.d) vr y.1.2).pk o P := fun y g => by cases mem_singleton.1 g; exact pk
  obtain ⟨-, r0, -, cp, -⟩ := at_ok tb
  obtain ⟨mad, e, h1, h2, h3, lm, ky, wh⟩ := h
  obtain ⟨r', ck, _, q, p1, mm, all, _, _, ak, a, b1, B1, _, ep, sz, s, -⟩ := wide_inv (rg := False) hP b hi nofun
  obtain ⟨_, _, _, er⟩ := ask_spec hP.on ak
  dsimp only [PS.Ask.quo] at er; subst er
  have Bt := ep ▸ (B1.wide (rr := B.r) (bs := bs)).withMemo mm _ (by omega)
  obtain ⟨e5, e2, e3, e4, -, -, l0, vs, ey, eo, lv, ly, -⟩ := Vs.req_inv a
  have la : p.q.hd.lane = zero o := by rw [ep]; exact (core_lane b1 :)
  have co : p.q.hd.coin = 0 := Bt.hd.2.2.1.trans (congrArg Ext.coin e4)
  have pi : p.q.acts true = [m] := perm_singleton.1 (by have : p.q.acts true ~ q.ins.map (·.2) := (Bt.disp hP).1; rw [e5] at this; exact this)
  have cl : p.q.hd.As.length ≤ (Q.t.toNat + B.r - 1) / B.r := by
    have g := (build_outs (nk := fun j => (pakV o (Q.au o B.d) vr j).nk) hP ow b1 fun y m => ⟨hi y (e5 ▸ m :), rfl, rfl⟩).1.symm.trans
      ((show p1.q.hd.n.toNat = p.q.hd.n.toNat by rw [ep]; rfl).trans (beq_iff_eq.1 (Bool.and_eq_true_iff.1 s).1))
    have := Vs.cells_le hP.C.1 1 0; have z := Nat.mul_le_mul_left P.C t.1
    simp only [e5, eo, ey, lv, c1, Vs.more, length_range', Nat.mul_sub, length_cons, length_append, length_map, length_nil, Nat.zero_add, zipIdx_nil] at g ly this
    exact Nat.le_of_mul_le_mul_left (by omega) hP.C.1
  have g := wide_release (w := []) (M := { sweepM o P (Q.au o B.d) x tl cap m.v with cells := ((Q.t.toNat + B.r - 1) / B.r : Nat) }) (c := cd) (sd := acctSeed nt seed) (R := TransparentLane.reads c) (occ := occ) (one := TransparentLane.one c)
    (sole := fun _ => true) (ln := none) (own := false) (y := none) (s := 0) nc hP ow num law tb eP my u
    (by rw [h1, h2, h3.1]; exact b) (by rw [h1, h2]; exact hi) (fun _ m => (not_mem_nil m).elim) (by rw [(Bool.or_eq_false_iff.1 cc).1]; simp) ⟨eP ▸ lm, rfl⟩ (by rw [h3.1]; omega) ⟨by omega, cp⟩ tt (Nat.zero_le _)
  simp only [append_nil] at g
  obtain ⟨y, pr, yes, sg⟩ := g (by rw [h1, h2]; exact Subset.refl _) (by rw [cc]; nofun) ⟨no_section _ la co (Bt.hd.1.trans e2), by decide, Int.le_refl _⟩ nofun nofun h1.symm (.refl _) rfl
    (.inr (.inl ⟨nofun, trivial⟩)) ⟨rfl, rfl, Int.le_refl _⟩ (Int.ofNat_le.2 cl) (Int.le_refl _) rfl rfl
    ((Decidable.em (tl = 0)).symm.imp (⟨·, Int.le_refl _⟩) fun e => by subst e; exact Int.le_refl _)
  have br : p.q.hd.branch = P.branch := Bt.ok.branch
  have := give_of (q := p.q) (w := w) (g := (names o 0 [m]).head?) (br ▸ tb) mad pr yes ⟨h1.symm, nofun, la.symm⟩
    ((Decidable.em (tl = 0)).imp (congrArg Int.ofNat) fun e => by simp [sweepM, e]) (.inl (by rw [pi]; simp [sweepM, sumV])) (.inl ⟨_, by rw [co, pi]; exact .head _, rfl⟩) wh
  rw [e, ← br, this, sg, if_neg (cons_ne_nil _ _), ky]; rfl
variable {net : UInt64} {chid pk : W4} {Kp : List U → W4} {P : Par} {ad : Nat} {v : Nat → Dial} (k : DialOk P v) {ch : List (Blk W4 × List (Mt W4))}
  {nt : Prim} {c : Cf W4 Bytes} {KL : Nat → W4 → W4 × W4} {occ : W4 → Card W4 → SReq W4 → Bool} {T : Table W4} {B : Branch W4} {Y : Vs W4}
local notation "oK" => opsQuadK net chid pk Kp
local notation "H0" => Dial.h (v 0) P
local notation "FF" => famQ net chid pk Kp ad k
local notation "QQ" => Fam.at' FF (length ch)
local notation "GG" => upH H0 (Fam.h FF (length ch))
theorem lives_wit {Sg D D2} {Lb : LaneB W4} {s : St W4 (Win W4 × Ch W4) × Lb.S} (w : WitClean FF Sg ch D D2) (cs : ChainS oK P H0 (FF).sch (ch.map (mb oK)) s.1)
    (one : ∀ a ∈ D, (oK).H a.1 a.2 ≠ oneQuad (val oK)) (cD : ancsC oK P (now FF ch).ancs ⊆ D) (wi : (QQ).Wide) (hm : (QQ).C ≤ (v ch.length).m)
    (wd : ∀ t < ch.length, (v t).p.room ≤ wideQuad P false (v ch.length).d) {Au' ks nk x q ck p all f sig fee n}
    (b : Built oK QQ Au' ks nk x q ck p all f) (le : n ≤ ch.length)
    (ins : ∀ y ∈ q.ins, accept oK P H0 (now FF ch) (ks y.1) y.2 = true ∧ (∃ l ∈ (now FF ch).leaves.take n, y.2.cm oK ∈ l) ∧
      min (QQ).C q.ins.length * (P.x n - (now FF ch).born P (y.2.cm oK)) ≤ (v ch.length).R)
    (coin : q.ext.coin = 0 ∨ ∀ y ∈ Safe.bodies (ch.map (·.1)), y.coin ≠ q.ext.coin)
    (till : (q.ext.till = 0 ∨ ch.length ≤ q.ext.till) ∧ p.q.hd.till.toNat < 2 ^ 32) (age : ch.length < (P.x n + 2) * P.E)
    (win : (QQ).win = 0 ∨ P.x n ≤ x + (QQ).win.toNat) (hfee : fee ≤ q.cap) (room : ch.length + 1 < 2 ^ P.dH)
    (vD : versC ((FF).N ch.length).sc.core ks nk q ck p (now FF ch) sig fee n ⊆ D) (vD2 : versS ((FF).N ch.length).sc nk p (now FF ch) sig fee n ⊆ D2)
    (hs : sig.map Row.shape = ((FF).Au ch.length).shape ∧ (QQ).ok (((FF).Au ch.length).met (val oK) p.au (p.q.msg oK QQ) sig) = true) (L Check) :
    Lives net chid pk Kp ad k ch L Lb Check s nk p sig fee n := by
  obtain ⟨nc2, c, Z, zb, H, _⟩ := w
  obtain ⟨a1, a2, a3⟩ := cs.arch
  have A : ArchOk oK QQ GG (now FF ch) := archS_ok (FF).sch_ok _ QQ GG
  have ln : (now FF ch).views.length = ch.length := by rw [a2]; simp [viewsM]
  have G := guard_fam c H
  rw [← show _ = viewsM oK P _ from a2, ← show _ = leavesM _ from a3] at G; rw [ln] at G
  obtain ⟨y, s', hd, fe, ⟨vb, _, cv⟩, ap, pr⟩ := live_pool_built k c.nc nc2 one cs H zb rfl rfl rfl hm wd
    cD (fun _ => b) vD vD2 le
    (fun y m => by
      obtain ⟨pk, _, u⟩ := (A.accept_iff ((FF).ok _) G fun _ g =>
        vD (mem_append_left _ (mem_append_right _ (mem_flatMap.2 ⟨y, m, g⟩)))).1 (ins y m).1
      exact ⟨pk, (ins y m).2.1, fun z mz g => u ⟨z, mz, g⟩, (ins y m).2.2⟩)
    (coin.imp_right fun g z mz => g _ (zb ▸ mem_map_of_mem mz)) till.1 age win hfee room hs
  refine ⟨y, hd, fe, vb ▸ cv, pr, fun lb ms l' ev la rg rm ck e z => ?_⟩
  have sp : Spec oK QQ GG _ _ s.1 := a1 ▸ A.spec
  obtain ⟨s2, ap⟩ := sp.mints (ms := ms.map (mintCm oK)) ((FF).ok _) ((FF).N _).toSound
    (hQuad_blind (two := false) (cv := true) (d := 0) (m := 0) (R := 0) ((FF).ok _)) ap
    (by simpa [Blk.leaves] using rm)
  exact ⟨s2, node_live (l := [([y], ev)]) (s' := (s2, l')) ((FF).ok _) wi ((FF).N _).toSound sp ((applyN_iff ((FF).ok _)).2 ⟨rg, ap, la⟩) (by simp)
    (fun p q => by cases mem_singleton.1 q; exact ⟨nofun, e, fun z r => by cases mem_singleton.1 r; exact hd ▸ till.2⟩)
    (by simpa using ck) z (sorted_one ..)⟩
/-- a credited note is in range -/
theorem val_wit {F : Fam oK P H0} {Sg D D2 s K m} (w : WitClean F Sg ch D D2) (cs : ChainS oK P H0 (FF).sch (ch.map (mb oK)) s) (acc : accept oK P H0 (now FF ch) K m = true) (d : openC oK K m ⊆ D) : m.v ≤ P.MAX := by
  obtain ⟨_, c, Z, _, H, _⟩ := w
  simp only [accept, k.base.1.on, Bool.false_or, Bool.and_eq_true, any_eq_true, contains_iff_mem] at acc
  obtain ⟨l, a, b⟩ := acc.1.2
  exact (guard_fam c H).rng d (cs.arch.2.2 ▸ a :) b
/-- the row's counts take one built bundle -/
theorem row_close {br Hs L Lb Ck s hd lb x s' ms} {o : Ops W4} {p : Plan W4} {nk all f x1 rg} {y : Ent W4} (tb : T.at? br = some B) (cc : B.cc = false) (h : PlanOk o B.par p nk all f x1 rg) (e : y.1.toHd = p.q.hd)
    (a : checkNode B.par o Hs L Lb (Ck · []) s hd lb x = .ok (s', [[y]], ms)) : checkRow Hs B o L Lb Ck s hd lb x = .ok (s', [[y]], ms) := by
  obtain ⟨m, ok⟩ := Option.filter_eq_some_iff.1 tb; have m := mem_of_find?_eq_some m
  simp only [Table.ok, Bool.and_eq_true, all_eq_true, decide_eq_true_eq] at ok
  have g := ok.2.1.1.1.1 B m B m
  have : B.par.cells all.length ≤ B.par.cells B.par.maxN := Nat.div_le_div_right (by have := h.n; omega)
  have := h.len; have := h.lenAs; have := g.1.2; have := g.2
  exact (checkRow_ok ..).2 ⟨by rw [Branch.port, cc]; exact a, by simp [Branch.takes, e]; omega⟩
variable (net chid pk Kp ad ch B) in
/-- what the node accepts of p alone, the node under the row Lb also accepts -/
def Closes (p : Plan W4) {Lb : LaneB W4} (st : St W4 (Win W4 × Ch W4) × Lb.S) : Prop := ∀ (y : Ent W4) L (Ck : List W4 → List (W4 × W4) → Bytes → Bool) hd lb x s' ms, y.1.toHd = p.q.hd →
  checkNode QQ oK GG L Lb (Ck · []) st hd lb x = .ok (s', [[y]], ms) → checkRow GG B oK L Lb Ck st hd lb x = .ok (s', [[y]], ms)
variable (net chid pk Kp ad ch B Y) in
/-- the plan of Swept lives on any witness of the plain family (span_deviceH; wit_more adds the history calls) -/
def SweptW (Q : Quo W4) (vr : W4) (j : Nat) (m : Note W4) (cap chg : U) (tl : Nat) (low : W4 → U) (z : W4) {Lb : LaneB W4} (st : St W4 (Win W4 × Ch W4) × Lb.S) : Prop :=
  let au := Q.au oK ad; let x := (ch.length - 1) / P.E; let live := (now FF ch).live oK P H0; let ks := fun a : Acct => pakV oK au vr a.2; let nk := fun j => (pakV oK au vr j).nk
  let r : PS.Ask W4 := ⟨[((0, j), m)], [], 0, cap, chg, { till := tl }, zero oK, z⟩
  ∀ p ys q c0 j0, Y.req oK QQ au vr x r = some (c0, j0, ys, q) → DefaultFormat.build oK QQ ((FF).Au ch.length) Y low live au vr x r [] = some (p, ys) → Closes net chid pk Kp ad k ch B p st ∧
    ∀ fee ≤ cap.toNat, ∀ l : List Nat, l ≠ [] → (∀ i ∈ l, i < Q.ks.length) → Q.t.toNat ≤ l.length → l.length ≤ B.r → l.Pairwise (· < ·) → let sig := Q.rows oK B.r ad l
      ∀ Sg D D2, WitClean FF Sg ch D D2 → (∀ a ∈ D, (oK).H a.1 a.2 ≠ oneQuad (val oK)) → ancsC oK P (now FF ch).ancs ++
        versC ((FF).N ch.length).sc.core ks nk { q with memo := p.q.hd.memo } (buildCk oK QQ live ks x z (zero oK) q) p (now FF ch) sig fee ch.length ⊆ D →
      versS ((FF).N ch.length).sc nk p (now FF ch) sig fee ch.length ⊆ D2 → ∀ L Check, Lives net chid pk Kp ad k ch L Lb Check st nk p sig fee ch.length
variable (a : RowAt net chid pk Kp ad k ch T B Y) {Lb : LaneB W4} {st : St W4 (Win W4 × Ch W4) × Lb.S} (cs : ChainS (opsQuadK net chid pk Kp) P ((v 0).h P) (famQ net chid pk Kp ad k).sch (ch.map (mb (opsQuadK net chid pk Kp))) st.1)
include cs in
theorem in_ok {K m} (acc : accept oK P H0 (now FF ch) K m = true) (age : P.x ch.length - (now FF ch).born P (m.cm oK) ≤ (v ch.length).R) :
    (m.pk = K.pk oK P ∧ (now FF ch).live oK P H0 (K.mkk oK P m) = true) ∧ ((∃ l ∈ (now FF ch).leaves.take ch.length, m.cm oK ∈ l) ∧ min (QQ).C 1 * (P.x ch.length - (now FF ch).born P (m.cm oK)) ≤ (v ch.length).R) ∧
    ch.length < (P.x ch.length + 2) * P.E ∧ P.x ch.length ≤ (ch.length - 1) / P.E := by
  simp only [accept, k.base.1.on, Bool.false_or, Bool.and_eq_true, beq_iff_eq, any_eq_true, contains_iff_mem] at acc
  have ln := congrArg length cs.arch.2.2
  have u' := P.x_hi ch.length; have := k.base.1.lag
  exact ⟨⟨acc.1.1, acc.2⟩, ⟨by rw [take_of_length_le (by simpa [leavesM] using Nat.le_of_eq ln)]; exact acc.1.2,
    Nat.le_trans (Nat.mul_le_mul_right _ (Nat.min_le_right ..)) (Nat.le_trans (Nat.le_of_eq (Nat.one_mul _)) age)⟩, by rw [Nat.add_mul] at u' ⊢; omega, Nat.div_le_div_right (Nat.sub_le ..)⟩
include a cs
theorem note_wit {Q : Quo W4} {vr j m} {cap chg : U} {tl} (low z) (n : Q.ks.length ≤ 2 ^ ad) (acc : accept oK P H0 (now FF ch) (pakV oK (Q.au oK ad) vr j) m = true)
    (tt : tl = 0 ∨ ch.length ≤ tl) (val' : m.v ≤ P.MAX) (age : P.x ch.length - (now FF ch).born P (m.cm oK) ≤ (v ch.length).R) : SweptW net chid pk Kp ad k ch B Y Q vr j m cap chg tl low z st := by
  obtain ⟨⟨i1, -⟩, i2, ag, wx⟩ := in_ok k cs acc age
  obtain ⟨⟨tb, eP, ed, er, cc⟩, -, ⟨wi, hm, -, -, -, dl, rl⟩, wd, room⟩ := a
  unfold SweptW; intro au x live ks nk r p ys q c0 j0 a b
  have hQ := (FF).ok ch.length
  obtain ⟨r', ak, b⟩ := Option.bind_eq_some_iff.1 b
  obtain rfl : r' = r := let ⟨_, _, _, e⟩ := ask_spec hQ.on ak; e
  obtain ⟨_, _, _, all, _, a', Bt, _, tb2, _⟩ := Vs.build_built (rg := True) hQ b (fun y g => by cases mem_singleton.1 g; exact i1) fun _ y g => by cases mem_singleton.1 g; exact val'
  cases a.symm.trans a'
  obtain ⟨e5, e2, e3, e4, -⟩ := Vs.req_inv a
  have pa : p.au = au := (Bt.au.resolve_right fun g => cons_ne_nil _ _ (e5.symm.trans g.1)).2.2
  refine ⟨fun y L Ck hd lb x s' ms e g => row_close tb (Bool.or_eq_false_iff.1 cc).1 (by rw [eP]; exact Bt.ok) e (by rw [eP]; exact g), fun fee hf l ne li t1 t2 up Sg D D2 w one cD vD => ?_⟩
  obtain ⟨q1, q2, -⟩ := quorum_full (o := oK) (alg := 1) Q l (p.q.msg oK QQ) (show B.r < _ by omega) (Nat.le_of_lt dl) n ne li t1 t2 up
  dsimp only [r, ks, nk] at Bt cD vD ⊢
  exact lives_wit k w cs one (append_subset.1 cD).1 wi hm wd Bt (Nat.le_refl _) (fun y g => by rw [show q.ins = _ from e5] at g ⊢; cases mem_singleton.1 g; exact ⟨acc, i2⟩) (.inl (congrArg Ext.coin e4))
    ⟨(e4 ▸ tt : q.ext.till = 0 ∨ ch.length ≤ q.ext.till), tb2⟩ ag (.inr (Nat.le_add_right_of_le wx)) (e3 ▸ hf :) room (append_subset.1 cD).2 vD
    (by rw [pa]; rw [er] at q1 q2 ⊢; exact ⟨q1, all_eq_true.2 fun c g => by rw [q2 c g, Bool.or_true]⟩)
/-- Seed alone, both forms of life -/
theorem seed_back {seed i m bs ms} (w : (i, m) ∈ T.wallet oK H0 KL (acctSeed nt seed) P bs ms (now FF ch)) {cap chg : U} {tl} (low z)
    (tt : (tl ≠ 0 ∨ (QQ).win ≠ 0) ∧ (tl = 0 ∨ ch.length ≤ tl) ∧ tl < 2 ^ 32) (val' : m.v ≤ P.MAX ∧ cap.toNat + chg.toNat = m.v.toNat)
    (age : P.x ch.length - (now FF ch).born P (m.cm oK) ≤ (v ch.length).R) :
    let s := sub oK (acctSeed nt seed) 0 [(oK).num i]; let vr := ChainCircuits.key oK s 4 0; let Q : Quo W4 := ⟨1, [KL B.alg s], (oK).H ChainCircuits.DomainTagNumber.hv [vr]⟩
    (∃ cd en l, give nt oK T KL c occ seed .new (.see 8 [(oK).num i]) (QQ).branch (.one i) = some (.card (cd, en)) ∧ Holds nt KL seed oK T B Q vr 0 (.idx i) cd en ∧
      give nt oK T KL c occ seed (.idx i) (.see 5 []) (QQ).branch (.view cd en) = some (.words (Q.au oK ad :: vr :: l))) ∧
    ∃ g ∈ DefaultFormat.found oK P T.tab bs ms (Q.au oK ad) vr, g.nt = m ∧ Swept net chid pk Kp ad k ch nt c KL occ T B Y Q vr g.j m cap chg tl low z st ∧ SweptW net chid pk Kp ad k ch B Y Q vr g.j m cap chg tl low z st := by
  obtain ⟨l, g, gm, e, acc⟩ := wallet_one a.row.1 k.base.1.on w
  rw [a.row.2.2.1] at gm acc
  obtain ⟨cd, en, u, h⟩ := give_one (nt := nt) (c := c) (KL := KL) (occ := occ) (seed := seed) (o := oK) a.row.1 l
  obtain ⟨_, s⟩ := give_view (c := c) (occ := occ) a.row.1 h
  rw [a.row.2.2.1] at s
  exact ⟨⟨cd, en, _, u, h, s⟩, g, gm, e, note_give k a cs low z (at_ok a.row.1).2.1.1 Nat.one_le_two_pow acc tt val' age, note_wit k a cs low z Nat.one_le_two_pow acc tt.2.1 val'.1 age⟩
omit cs in
/-- t seeds that once joined (R, z), with distinct keys, get their cards again and hold t rising places -/
theorem group_holds (d8 : ad < 8) {R z} {S : List (Nat × Card W4 × W4)} (j : ∀ s ∈ S, ∃ (T0 : Table W4) (w : Who), ∃ x b, T0.rows <+: T.rows ∧ give nt oK T0 KL c occ s.1 w x b (.join R z) = some (.card s.2))
    (nd : (S.map (·.2.1.key)).Nodup) (t : R.t.toNat ≤ S.length) (ne : S ≠ []) : let Q := R.quo oK
    (∀ s ∈ S, give nt oK T KL c occ s.1 .new (.see 9 (joinHead oK ad R z)) (QQ).branch (.join R z) = some (.card s.2) ∧ Holds nt KL s.1 oK T B Q (R.vr oK) s.2.1.place (.avk (Q.au oK ad)) s.2.1 s.2.2) ∧
    Q.ks.length ≤ 2 ^ ad ∧ ∃ l : List Nat, l.length = Q.t.toNat ∧ l.Pairwise (· < ·) ∧ ∀ i ∈ l, i < Q.ks.length ∧ ∃ s ∈ S, s.2.1.place = i := by
  obtain ⟨tb, -, rfl, -⟩ := a.row
  have h := fun s m => let ⟨_, _, _, _, f, g⟩ := j s m; have u := rejoin f tb g; And.intro u (join_holds tb d8 u)
  obtain ⟨s0, m0⟩ := exists_mem_of_ne_nil _ ne
  let l := (range R.ks.length).filter (S.map (·.2.1.place)).contains
  have n : (S.map (·.2.1.place)).Nodup := pairwise_map.2 ((pairwise_map.1 nd).imp_of_mem fun x y u e => u (by rw [(h _ x).2.1.2.2.2.2.2.2.1, (h _ y).2.1.2.2.2.2.2.2.1, e]))
  have le := (subperm_of_subset n (show _ ⊆ l from fun i m => mem_filter.2 ⟨by obtain ⟨s, u, rfl⟩ := mem_map.1 m; exact mem_range.2 (h s u).2.2.1, contains_iff_mem.2 m⟩)).length_le
  rw [length_map] at le
  exact ⟨fun s m => ⟨(h s m).1, (h s m).2.1⟩, (h _ m0).2.2.2, l.take R.t.toNat, length_take_of_le (by omega), (pairwise_lt_range.filter _).sublist (take_sublist ..),
    fun i m => have u := mem_filter.1 (mem_of_mem_take m); ⟨mem_range.1 u.1, mem_map.1 (contains_iff_mem.1 u.2)⟩⟩
/-- a note that (avk, vr) of the roster credits is swept, t <= r -/
theorem group_back {Q : Quo W4} {vr m bs ms} (w : m ∈ T.credit oK H0 P bs ms (now FF ch) (Q.au oK ad) vr) (t : Q.t.toNat ≤ B.r) (n : Q.ks.length ≤ 2 ^ ad) {cap chg : U} {tl} (low z)
    (tt : (tl ≠ 0 ∨ (QQ).win ≠ 0) ∧ (tl = 0 ∨ ch.length ≤ tl) ∧ tl < 2 ^ 32) (val' : m.v ≤ P.MAX ∧ cap.toNat + chg.toNat = m.v.toNat)
    (age : P.x ch.length - (now FF ch).born P (m.cm oK) ≤ (v ch.length).R) : ∃ g ∈ DefaultFormat.found oK P T.tab bs ms (Q.au oK ad) vr, g.nt = m ∧
      Swept net chid pk Kp ad k ch nt c KL occ T B Y Q vr g.j m cap chg tl low z st ∧ SweptW net chid pk Kp ad k ch B Y Q vr g.j m cap chg tl low z st := by
  simp only [Table.credit, DefaultFormat.credit, mem_eraseDups, mem_map, mem_filter] at w
  obtain ⟨g, ⟨gm, acc⟩, rfl⟩ := w
  exact ⟨g, gm, rfl, note_give k a cs low z t n acc tt val' age, note_wit k a cs low z n acc tt.2.1 val'.1 age⟩
/-- t > r on a spread row: the members at places s sweep the note -/
theorem wide_back {Q : Quo W4} {vr j m} {cap chg : U} {tl} (low z) {s : Nat → Nat} (t : B.r < Q.t.toNat ∧ Q.t.toNat ≤ B.tmax) (n : Q.ks.length ≤ 2 ^ ad) (sl : ∀ i, s i < Q.ks.length)
    (up : ∀ i, i + 1 < Q.t.toNat → s i < s (i + 1)) (sz : (QQ).C * ((Q.t.toNat + B.r - 1) / B.r) ≤ (QQ).maxN ∧ 3 + Y.s.wide * ((Q.t.toNat + B.r - 1) / B.r) ≤ 32768)
    (acc : accept oK P H0 (now FF ch) (pakV oK (Q.au oK ad) vr j) m = true) (tt : (tl ≠ 0 ∨ (QQ).win ≠ 0) ∧ (tl = 0 ∨ ch.length ≤ tl) ∧ tl < 2 ^ 32)
    (val' : m.v ≤ P.MAX ∧ cap.toNat + chg.toNat = m.v.toNat) (age : P.x ch.length - (now FF ch).born P (m.cm oK) ≤ (v ch.length).R) (Au : Auth) :
    let au := Q.au oK ad; let x := (ch.length - 1) / P.E; let live := (now FF ch).live oK P H0; let ks := fun a : Acct => pakV oK au vr a.2; let nk := fun j => (pakV oK au vr j).nk
    let r : PS.Ask W4 := ⟨[((0, j), m)], [], 0, cap, chg, { till := tl }, zero oK, z⟩; let key i := (Q.ks.getD i (zero oK, zero oK)).1; let bs := tight B.r s; let w := (Q.t.toNat + B.r - 1) / B.r
    ∃ p ys r' ck j0 q, DefaultFormat.buildW oK QQ Au Y low live au vr x r [] Q.t.toNat B.r bs = some (p, ys) ∧ ask oK QQ Y au vr x (r.quo oK 0 Q.t.toNat B.r bs) [] = some r' ∧ Y.req oK QQ au vr x r' = some (ck, j0, ys, q) ∧
      (NC (oK).H (zero oK) (meanC oK QQ Y ys au vr chg p.q) → ∀ seed i h cd en, Holds nt KL seed oK T B Q vr i h cd en → give nt oK T KL c occ seed h
        (.pay { sweepM oK QQ au x tl cap m.v with cells := w } none (names oK 0 [m]).head?) (QQ).branch (.press cd en ys p.q none) = some (.sigs [(key i, p.q.msg oK QQ)] [])) ∧
      Closes net chid pk Kp ad k ch B p st ∧ let q' := { q with outs := q.outs ++ Vs.more oK QQ ck r'.ins.length r'.to.length w }
      ∀ fee ≤ cap.toNat, ∀ Sg D D2, WitClean (FF).boxed Sg ch D D2 → (∀ a ∈ D, (oK).H a.1 a.2 ≠ oneQuad (val oK)) → ancsC oK P (now FF ch).ancs ++
        versC ((FF).N ch.length).sc.core ks nk { q' with memo := p.q.hd.memo } (buildCk oK QQ live ks x r'.z r'.lane q') p (now FF ch) [] fee ch.length ⊆ D →
        versS ((FF).N ch.length).sc nk p (now FF ch) [] fee ch.length ⊆ D2 → LivesS net chid pk Kp ad k ch Lb st nk p (p.unspread.rowsAt oK QQ B.r ad Q s bs) (fun y => ∃ i, y = key (s i)) fee ch.length := by
  obtain ⟨⟨i1, lv⟩, i2, ag, wx⟩ := in_ok k cs acc age
  obtain ⟨⟨tb, eP, rfl, er, cc⟩, ⟨my, u, law, ct, -⟩, ⟨wi, hm, ow, cn, wn, dl, rl⟩, wd, room⟩ := a
  intro au x live ks nk r key bs w
  have hQ := (famQ net chid pk Kp B.d k).ok ch.length
  obtain ⟨-, r0, -⟩ := at_ok tb
  have : x ≤ ch.length - 1 := Nat.div_le_self ..
  have := Nat.pow_le_pow_right (n := 2) (by omega) k.base.1.d.2
  have := Nat.pow_le_pow_right (n := 2) (by omega) (show B.d ≤ 63 by omega)
  have c1 : Vs.cells (Fam.at' (famQ net chid pk Kp B.d k) ch.length) 1 0 = 1 := by simp only [Vs.cells, Par.cells, Nat.zero_max]; exact Nat.div_eq_of_lt_le (by omega) (by omega)
  have w1 : 1 ≤ (Q.t.toNat + B.r - 1) / B.r := (Nat.le_div_iff_mul_le r0.1).2 (by omega)
  obtain ⟨⟨p, ys⟩, b⟩ := Option.isSome_iff_exists.1 (sweep_wide (tl := tl) (Au := Au) (low := low) (live := live) (x := x) (z := z) (lane := zero oK) (a := (0, j)) (bs := bs) hQ ow law ct c1 r0.1 w1 sz.1 sz.2
    i1 val'.1 val'.2 lv tt.2.2 (by change _ + (Fam.at' (famQ net chid pk Kp B.d k) ch.length).win.toNat + 1 < _; omega))
  obtain ⟨r', ck, j0, q, all, f, ak, rq, Bt, tb2, ⟨e5, e3, e4⟩, fit⟩ := wide_fit hQ rl r0.1 (Nat.le_of_lt dl) n sl up (fun y g => by cases mem_singleton.1 g; exact ⟨i1, val'.1⟩) (cons_ne_nil _ _) t.1 b
  refine ⟨p, ys, r', ck, j0, q, b, ak, rq, fun nc seed i h cd en => wide_give hQ (opsQuad_num net chid pk Kp) tb eP cc my u law ow c1 ⟨w1, t.2⟩ (by omega) i1 tt.1 b nc,
    fun y L Ck hd lb x s' ms e g => row_close tb (Bool.or_eq_false_iff.1 cc).1 (by rw [eP]; exact Bt.ok) e (by rw [eP]; exact g), fun fee hf Sg D D2 W one cD vD => ?_⟩
  dsimp only [ks, nk, key, w, bs] at cD vD ⊢
  exact lives_box k W cs one (append_subset.1 cD).1 wi hm wd Bt (Nat.le_refl _) (fun y g => by rw [show q.ins = _ from e5] at g ⊢; cases mem_singleton.1 g; exact ⟨acc, i2⟩) (.inl (congrArg Ext.coin e4))
    ⟨(e4 ▸ tt.2.1 : q.ext.till = 0 ∨ ch.length ≤ q.ext.till), tb2⟩ ag (.inr (Nat.le_add_right_of_le wx)) (e3 ▸ hf :) room (append_subset.1 cD).2 vD (by rw [← er]; exact fit)
end LedgerRules.ChainCircuits.DevicePress
#print axioms LedgerRules.ChainCircuits.DevicePress.wit_more
#print axioms LedgerRules.ChainCircuits.DevicePress.rejoin
#print axioms LedgerRules.ChainCircuits.DevicePress.val_wit
#print axioms LedgerRules.ChainCircuits.DevicePress.seed_back
#print axioms LedgerRules.ChainCircuits.DevicePress.group_holds
#print axioms LedgerRules.ChainCircuits.DevicePress.group_back
#print axioms LedgerRules.ChainCircuits.DevicePress.wide_back
