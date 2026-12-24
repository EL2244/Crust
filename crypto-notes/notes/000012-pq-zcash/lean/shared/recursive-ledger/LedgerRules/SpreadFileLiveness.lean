import LedgerRules.LiveEnd
import LedgerRules.LiveMemo
import LedgerRules.SpreadWideLiveness
/-! Liveness under the spread S file, any t: the twin of whole_live on a witnessed chain. -/
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace LedgerRules.ChainCircuits
open Safe List
open Safe.Fam
section
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (Hs : Hist) (r d : Nat)
/-- the host's plan and rows: spread if the quorum is wider than a cell (buildW, proveW), else the plan itself, the same r rows in every cell -/
def Plan.forS (p : Plan W) (t : Nat) (bs : Nat → U) : Plan W := if r < t then p.spread o P r bs else p
def Plan.rowsS (p : Plan W) (Q : Quo W) (s : Nat → Nat) (bs : Nat → U) (k : Nat) : Rows W :=
  if r < Q.t.toNat then p.rowsAt o P r d Q s bs k else Q.spreadRows o r d s 0 (zero o :: zero o :: zero o :: zero o :: replicate (P.C - 1) (zero o)) 0 0
def setS (rw : Nat → Rows W) (st : List (Stp W)) : List (Stp W) := st.map fun | .own (.s x) (.s w) => .own (.s x) (.s { w with auth := rw x.k.toNat }) | e => e
theorem proveW_eq {X} (a : Arch W X) (nk p0 p Q s bs fee n) : proveW o P Hs r d a nk p0 p Q s bs fee n = (prove o P Hs a nk p [] fee n).map fun y => (y.1, setS (p0.rowsAt o P r d Q s bs) y.2) := rfl
def TrueS (Sg : W × W → Prop) (st : List (Stp W)) : Prop := ∀ s ∈ st, ∃ g x l, s = .own g x ∧ RS o P Hs r d 1 g x = some l ∧ ∀ y ∈ l, Sg y
/-- the rows pass the file's checks in every cell of p -/
def FitS (p : Plan W) (rw : Nat → Rows W) (Ky : W → Prop) : Prop := ∀ k c, p.q.cells[k]? = some c → ∀ w : SWit W U Bool, w.au = p.au → w.al = alOf o P c.z w.lo w.hi → w.lo = .ofNat p.q.lo → w.hi = .ofNat p.q.hi →
  w.auth = rw k → w.auth.map Row.shape = (spreadBare P.C r d 1).shape ∧ P.ok (spreadMet (val o) P r d 1 (p.q.hd.spub o P k) w) = true ∧ ∀ m, ∀ y ∈ ports (val o) m w.auth, Ky y.1 ∧ y.2 = m
variable {o P Hs r d} {p : Plan W} {nk : Nat → W} {all : List (Item W)} {f : W × W × U × U} {x1 : U} {bs : Nat → U}
theorem Built.forS {Au ks x q ck rg} (b : Built o P Au ks nk x q ck p all f rg) (t) : Built o P Au ks nk x q ck (p.forS o P r t bs) all f rg := by
  unfold Plan.forS; split; exacts [{ b with ok := b.ok.spread }, b]
theorem cells_lt (hP : P.Ok) (h : PlanOk o P p nk all f x1) : p.q.cells.length < 2 ^ 16 := by have := h.len; have := (cells_le hP.C.1 all.length).1; have := h.n; have := hP.sum.2; omega
/-- members at the places s (rising below t; bounds tight) fill the rows, with any memo -/
theorem fitS (h : PlanOk o P p nk all f x1) (hP : P.Ok) (rl : r < 2 ^ 32) (r0 : 0 < r) (dl : d ≤ 64) {Q : Quo W} (n : Q.ks.length ≤ 2 ^ d) {s : Nat → Nat}
    (a : ∀ i, s i < Q.ks.length) (up : ∀ i, i + 1 < Q.t.toNat → s i < s (i + 1)) (au : p.au = Q.au o d) (cap : Q.t.toNat ≤ p.q.cells.length * r) (m) :
    FitS o P r d ((p.forS o P r Q.t.toNat (tight r s)).withMemo m) (p.rowsS o P r d Q s (tight r s)) fun y => ∃ i, y = (Q.ks.getD (s i) (zero o, zero o)).1 := by
  unfold Plan.forS Plan.rowsS; generalize e1 : (if r < Q.t.toNat then p.spread o P r (tight r s) else p) = p1
  intro k c e w w1 w2 w3 w4 w5
  suffices z : _ ∧ _ ∧ ∀ m, ∀ y ∈ ports (val o) m w.auth, ∃ i, y = ((Q.ks.getD (s i) (zero o, zero o)).1, m) from ⟨z.1, z.2.1, fun m y u => have ⟨i, u⟩ := z.2.2 m y u; u ▸ ⟨⟨i, rfl⟩, rfl⟩⟩
  by_cases wide : r < Q.t.toNat <;> simp only [wide, ite_true, ite_false] at e1 w5 <;> subst e1
  · obtain ⟨c0, a0, rfl⟩ := Option.map_eq_some_iff.1 ((spread_cell (P := P)).symm.trans e)
    have pw := Nat.pow_le_pow_right (by decide : 0 < 2) dl
    exact h.rows hP rl r0 dl n a up au wide cap (tight_ok r0 (fun i => by have := a i; omega) up) a0 rfl w1 w2 w3 (w4.trans (congrArg UInt64.ofNat (spread_hi (o := o) (P := P) (p := p) (bs := tight r s) (r := r)))) w5
  · have := hP.C.1; have := cells_lt hP h; have : k < p.q.cells.length := (List.getElem?_eq_some_iff.1 e).1
    exact spread_full hP.on rl r0 dl Q n a up (k := k) (hs := replicate (P.C - 1) (zero o)) rfl (by omega) (by rw [length_replicate]; omega) (w1.trans au) (by rw [if_neg wide]; exact w5) fun z => (wide z).elim
theorem setS_fact (rw : Nat → Rows W) (st) : (setS rw st).filterMap Stp.fact = st.filterMap Stp.fact := by
  rw [setS, filterMap_map]; congr 1; funext s; dsimp only [Function.comp]; split <;> rfl
theorem setS_true (hP : P.Ok) (h : PlanOk o P p nk all f x1) {rw Ky} (fit : FitS o P r d p rw Ky) {c a fee n k st ss} (e : proveC o P Hs c a nk p [] fee n = some (k, st))
    (t : ChainCircuits.AllTrue o P Hs box ss st) : TrueS o P Hs r d (fun z => Ky z.1 ∧ z.2 = p.q.msg o P) (setS rw st) := by
  obtain ⟨an, find, hist, live, e⟩ : ∃ an find hist live, proveWith o P Hs an find hist live nk p [] fee = some (k, st) := by
    obtain e | ⟨-, e⟩ := Option.or_eq_some_iff.1 e <;> (obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e; exact ⟨_, _, _, _, e⟩)
  rw [proveWith_eq] at e; obtain ⟨ws, hw, e⟩ := Option.map_eq_some_iff.1 e; cases e
  obtain ⟨hw, vo⟩ := Option.filter_eq_some_iff.1 hw
  refine forall_mem_map.2 (forall_mem_map.2 fun y my => ?_)
  obtain ⟨_, _, l, z, u, -⟩ := t _ (mem_map_of_mem my)
  obtain ⟨j, w, g, rfl | rfl⟩ := (mem_tabOf ..).1 my <;> cases z
  · exact ⟨_, _, [], rfl, (vOk_iff (Au := box) ..).1 (Bool.and_eq_true_iff.1 vo).2 j w g, nofun⟩
  obtain ⟨c, pv, ex, rows, hc, -, -, -, -, -, rfl⟩ := (h.wits_inv hw).2 j w g
  have jl : (UInt64.ofNat j).toNat = j := by have := cells_lt hP h; have := (List.getElem?_eq_some_iff.1 hc).1; rw [UInt64.toNat_ofNat']; omega
  obtain ⟨t1, t2, t3⟩ := fit j c hc { (witOf o P p an find [] rows j c pv (chunk P all j) ex).2 with auth := rw (UInt64.ofNat j).toNat } rfl rfl rfl rfl (by rw [jl])
  rw [R_s] at u; split at u; swap; cases u
  rename_i z; simp only [SIn.shape, Bool.and_eq_true] at z
  refine ⟨_, _, _, rfl, RS_s.2 ⟨(R_s P _).trans (if_pos ?_), t2⟩, ?_⟩
  · simp only [SIn.shape, Bool.and_eq_true]; exact ⟨⟨z.1.1, beq_iff_eq.2 t1⟩, z.2⟩
  · rw [hP.on]; exact t3 _
end
variable {net : UInt64} {chid pk : W4} {Kp : List U → W4} {P : Par} {ad : Nat} {v : Nat → Dial} (k : DialOk P v) {ch : List (Blk W4 × List (Mt W4))}
local notation "oK" => opsQuadK net chid pk Kp
local notation "H0" => Dial.h (v 0) P
local notation "FF" => famQ net chid pk Kp ad k
local notation "QQ" => Fam.at' FF (length ch)
local notation "GG" => upH H0 (Fam.h FF (length ch))
theorem live_pool_box {Sg D D2 Z} {s : St W4 (Win W4 × Ch W4)} (nc : NC (oK).H (zero oK) D)
    (nc2 : NC (oK).H (zero oK) D2) (one : ∀ a ∈ D, (oK).H a.1 a.2 ≠ oneQuad (val oK)) (h : ChainS oK P H0 (FF).sch (ch.map (mb oK)) s)
    (H : ((FF).boxed.split D2 nc2).Ok Sg D (leavesM (ch.map (mb oK))) (viewsM oK P (ch.map (mb oK))) Z (mkM oK P ch))
    (zb : Z.map (·.b) = Safe.bodies (ch.map (·.1))) {Q G Au} (eQ : Q = (FF).at' ch.length) (eG : G = upH H0 ((FF).h ch.length))
    (eA : Au = box) (hm : Q.C ≤ (v ch.length).m) (wd : ∀ t < ch.length, (v t).p.room ≤ wideQuad P false (v ch.length).d)
    (cD : ancsC oK P (now FF ch).ancs ⊆ D) {Au' ks nk x q ck p all f sig fee n}
    (b : (∀ y ∈ q.ins, y.2.v ≤ P.MAX) → Built oK Q Au' ks nk x q ck p all f)
    (vD : versC ((FF).N ch.length).sc.core ks nk q ck p (now FF ch) sig fee n ⊆ D)
    (vD2 : versS ((FF).N ch.length).sc nk p (now FF ch) sig fee n ⊆ D2) (le : n ≤ ch.length)
    (ins : ∀ y ∈ q.ins, y.2.pk = (ks y.1).pk oK P ∧ (∃ l ∈ (now FF ch).leaves.take n, y.2.cm oK ∈ l) ∧ (∀ z ∈ Z, y.2 ∉ ((FF).mv z).ins) ∧
      min Q.C q.ins.length * (P.x n - (now FF ch).born P (y.2.cm oK)) ≤ (v ch.length).R)
    (coin : q.ext.coin = 0 ∨ ∀ z ∈ Z, z.b.coin ≠ q.ext.coin) (till : q.ext.till = 0 ∨ ch.length ≤ q.ext.till)
    (age : ch.length < (P.x n + 2) * P.E) (win : Q.win = 0 ∨ P.x n ≤ x + Q.win.toNat) (hfee : fee ≤ q.cap)
    (room : ch.length + 1 < 2 ^ P.dH) (hs : sig.map Row.shape = Au.shape ∧ Q.ok (Au.met (val oK) p.au (p.q.msg oK Q) sig) = true) :
    ∃ (y : Ent W4) (s' : _), y.1.toHd = p.q.hd ∧ y.1.fee.toNat = fee ∧
      (toInt y.1.vbal = q.pub ∧ y.1.coin = q.ext.coin ∧ q.pub + fee ≤ pool oK P ch) ∧
      apply oK ((FF).at' ch.length) (upH H0 ((FF).h ch.length)) s [[y]] = .ok s' ∧
      ∀ c : Advice W4, ∃ st, proveC oK Q _ c (now FF ch) nk p sig fee n = some ([y], st) ∧ st.filterMap Stp.fact = Pack.facts oK Q [y] ∧
        ChainCircuits.AllTrue oK Q G Au (Au.ports (val oK) p.au (p.q.msg oK Q) sig) st := by
  subst eQ eG eA
  have hQ := (k.each ch.length).1
  have A : ArchOk oK ((FF).at' ch.length) (upH H0 ((FF).h ch.length)) (now FF ch) := archS_ok (FF).sch_ok _ ((FF).at' ch.length) (upH H0 ((FF).h ch.length))
  have ln : (now FF ch).views.length = ch.length := by rw [h.arch.2.1]; simp [viewsM]
  obtain ⟨an, e⟩ : ∃ an, (now FF ch).ancs[n]? = some an := ⟨_, getElem?_eq_getElem (by rw [A.spec.anc.len, ln]; omega)⟩
  refine live_pool (F := (FF).boxed.split D2 nc2) ⟨nc, opsQuad_num _ _ _ _, k.base.1⟩ h H zb rfl rfl rfl
    (lawQuad k _ hm) cD b (fun _ m => vD ((vers_split (nc2 := nc2) vD2).subst (motive := (_ ∈ ·)) m)) le (fun y m => ⟨(ins y m).1, (ins y m).2.1, (ins y m).2.2.1⟩) coin till
    (fun ps l j => lawQuad_cap k (capQuad_of _ (opsQuad_ends _ _ _ _) ?_ fun u m t i lt => ?_)) (Nat.le_sub_one_of_lt age) win hfee room hs wd
  · refine Nat.le_trans (nReads_age (A := (v ch.length).R / (ps.filter (·.1)).length) fun u m t => ?_) (Nat.mul_div_le _ _)
    obtain ⟨y, my, e'⟩ := j u m t
    obtain ⟨_, fl, _, g⟩ := ins y my
    obtain ⟨c, fc⟩ := Option.isSome_iff_exists.1 ((A.find hQ e _).2 fl)
    have e1 : u.2.2.toNat = (now FF ch).born P (y.2.cm oK) := (congrArg UInt64.toNat ((congrArg Prod.snd e').trans
      (congrArg (fun z : Option _ => ChainCircuits.birth oK P (z.getD [])) fc))).trans (A.born hQ (ln.symm ▸ le) fc).1
    exact (Nat.le_div_iff_mul_le (length_pos_of_mem (mem_filter.2 ⟨m, t⟩))).2 (by
      rw [e1, Nat.mul_comm]; exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_min.2 ⟨l.1 ▸ length_filter_le .., l.2⟩)) g)
  · obtain ⟨y, my, e'⟩ := j u m t
    have g := vD (mem_append_left _ (mem_append_right _ (mem_flatMap.2 ⟨y, my, mem_append_right _
      (mem_flatMap.2 ⟨i, mem_range.2 (Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt lt) (P.x_mono (ln.symm ▸ le)))), .head _⟩)⟩)))
    have e2 := nf_call (K := 0) oK false hQ ((ks y.1).mkk oK P y.2) (.ofNat i)
    rw [e']; exact ⟨fun z => nc.nz _ g (e2.symm.trans z), fun z => one _ g (e2.symm.trans z)⟩
variable (net chid pk Kp ad ch) in
/-- Lives under the spread file: the S witnesses take the rows rw, all facts hold under RS on signatures (key, the plan's message) with Ky key. The version y is proved under any disk, covered by the counter, and accepted as header and bytes once the
    back end gives evidence and the lane accepts its head. -/
def LivesS (Lb : LaneB W4) (s : St W4 (Win W4 × Ch W4) × Lb.S) (nk : Nat → W4) (p : Plan W4)
    (rw : Nat → Rows W4) (Ky : W4 → Prop) (fee n : Nat) : Prop := ∃ y : Ent W4, y.1.toHd = p.q.hd ∧ y.1.fee.toNat = fee ∧ toInt y.1.vbal + fee ≤ pool oK P ch ∧
  (∀ c : Advice W4, ∃ st, proveC oK QQ GG c (now FF ch) nk p [] fee n = some ([y], st) ∧ (setS rw st).filterMap Stp.fact = Pack.facts oK QQ [y] ∧
    TrueS oK QQ GG (v ch.length).r ad (fun z => Ky z.1 ∧ z.2 = p.q.msg oK QQ) (setS rw st)) ∧
  ∀ (L : Lim) (Check : List W4 → Bytes → Bool) lb ms l' ev, Lb.block s.2 s.1.n lb (Blk.heads oK P [[y]]) ms = .ok l' → (∀ m ∈ ms, m.2.2 ≤ P.MAX ∧ m.1 < 2 ^ 256) →
    y.1.leaves.length + ms.length ≤ (QQ).room → Check (Pack.stmt oK QQ L [y]) ev = true → ev.length < 2 ^ 32 →
    L.fits (printBlk QQ [([y], ev)] ms).length [([y], ev)] = true → ∃ s' : St W4 (Win W4 × Ch W4),
      checkNode QQ oK GG L Lb Check s (header QQ oK s' [([y], ev)] ms, Lb.word lb) lb (printBlk QQ [([y], ev)] ms) = .ok ((s', l'), [[y]], ms)
/-- from the witness of any end on the boxed family whose lists hold the version's calls -/
theorem lives_box {Sg D D2} {Lb : LaneB W4} {s : St W4 (Win W4 × Ch W4) × Lb.S} (w : WitClean (FF).boxed Sg ch D D2) (cs : ChainS oK P H0 (FF).sch (ch.map (mb oK)) s.1)
    (one : ∀ a ∈ D, (oK).H a.1 a.2 ≠ oneQuad (val oK)) (cD : ancsC oK P (now FF ch).ancs ⊆ D) (wi : (QQ).Wide) (hm : (QQ).C ≤ (v ch.length).m)
    (wd : ∀ t < ch.length, (v t).p.room ≤ wideQuad P false (v ch.length).d) {Au' ks nk x q ck p all f fee n}
    (b : Built oK QQ Au' ks nk x q ck p all f) (le : n ≤ ch.length)
    (ins : ∀ y ∈ q.ins, accept oK P H0 (now FF ch) (ks y.1) y.2 = true ∧ (∃ l ∈ (now FF ch).leaves.take n, y.2.cm oK ∈ l) ∧
      min (QQ).C q.ins.length * (P.x n - (now FF ch).born P (y.2.cm oK)) ≤ (v ch.length).R)
    (coin : q.ext.coin = 0 ∨ ∀ y ∈ Safe.bodies (ch.map (·.1)), y.coin ≠ q.ext.coin)
    (till : (q.ext.till = 0 ∨ ch.length ≤ q.ext.till) ∧ p.q.hd.till.toNat < 2 ^ 32) (age : ch.length < (P.x n + 2) * P.E)
    (win : (QQ).win = 0 ∨ P.x n ≤ x + (QQ).win.toNat) (hfee : fee ≤ q.cap) (room : ch.length + 1 < 2 ^ P.dH)
    (vD : versC ((FF).N ch.length).sc.core ks nk q ck p (now FF ch) [] fee n ⊆ D) (vD2 : versS ((FF).N ch.length).sc nk p (now FF ch) [] fee n ⊆ D2)
    {rw Ky} (fit : FitS oK QQ (v ch.length).r ad p rw Ky) : LivesS net chid pk Kp ad k ch Lb s nk p rw Ky fee n := by
  obtain ⟨nc2, c, Z, zb, H, _⟩ := w
  obtain ⟨a1, a2, a3⟩ := cs.arch
  have A : ArchOk oK QQ GG (now FF ch) := archS_ok (FF).sch_ok _ QQ GG
  have ln : (now FF ch).views.length = ch.length := by rw [a2]; simp [viewsM]
  have G := guard_fam c H
  rw [← show _ = viewsM oK P _ from a2, ← show _ = leavesM _ from a3] at G; rw [ln] at G
  obtain ⟨y, s', hd, fe, ⟨vb, _, cv⟩, ap, pr⟩ := live_pool_box k c.nc nc2 one cs H zb rfl rfl rfl hm wd
    cD (fun _ => b) vD vD2 le
    (fun y m => by
      obtain ⟨pk, _, u⟩ := (A.accept_iff ((FF).ok _) G fun _ g =>
        vD (mem_append_left _ (mem_append_right _ (mem_flatMap.2 ⟨y, m, g⟩)))).1 (ins y m).1
      exact ⟨pk, (ins y m).2.1, fun z mz g => u ⟨z, mz, g⟩, (ins y m).2.2⟩)
    (coin.imp_right fun g z mz => g _ (zb ▸ mem_map_of_mem mz)) till.1 age win hfee room ⟨rfl, rfl⟩
  refine ⟨y, hd, fe, vb ▸ cv, fun d => have ⟨_, u, w, z⟩ := pr d; ⟨_, u, (setS_fact ..).trans w, setS_true ((FF).ok _) b.ok fit u z⟩, fun L Check lb ms l' ev la rg rm ck e z => ?_⟩
  have sp : Spec oK QQ GG _ _ s.1 := a1 ▸ A.spec
  obtain ⟨s2, ap⟩ := sp.mints (ms := ms.map (mintCm oK)) ((FF).ok _) ((FF).N _).toSound
    (hQuad_blind (two := false) (cv := true) (d := 0) (m := 0) (R := 0) ((FF).ok _)) ap
    (by simpa [Blk.leaves] using rm)
  exact ⟨s2, node_live (l := [([y], ev)]) (s' := (s2, l')) ((FF).ok _) wi ((FF).N _).toSound sp ((applyN_iff ((FF).ok _)).2 ⟨rg, ap, la⟩) (by simp)
    (fun p q => by cases mem_singleton.1 q; exact ⟨nofun, e, fun z r => by cases mem_singleton.1 r; exact hd ▸ till.2⟩)
    (by simpa using ck) z (sorted_one ..)⟩
end LedgerRules.ChainCircuits
#print axioms LedgerRules.ChainCircuits.fitS
#print axioms LedgerRules.ChainCircuits.lives_box
