import LedgerRules.PoolAcceptance
import LedgerRules.TwoCallLists
/-! End to end for the built family, two call lists. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.ChainCircuits
open Safe List
open Safe.Fam
variable {net : UInt64} {chid pk : W4} {Kp : List U → W4} {P : Par} {ad : Nat} {v : Nat → Dial} (k : DialOk P v) {ch : List (Blk W4 × List (Mt W4))}
local notation "oK" => opsQuadK net chid pk Kp
local notation "H0" => Dial.h (v 0) P
local notation "FF" => famQ net chid pk Kp ad k
theorem versS_wf {t nk p a sig fee n} : ∀ c ∈ versS ((FF).N t).sc nk p a sig fee n, WfQuad c.1 c.2 := fun c m =>
  let ⟨_, _, _, _, ok, q⟩ := versS_ok ((FF).ok t) m; rows_wf (k.each t).1 ok c q
def lawQuad (t) (hm : ((FF).at' t).C ≤ (v t).m) : Law oK ((FF).at' t) (upH H0 ((FF).h t)) :=
  (hQuad_law (two := false) (cv := true) oK (k.each t).1 nofun (v t).d (v t).m (v t).R (opsQuad_ord net chid pk Kp) (opsQuad_num net chid pk Kp)
    (opsQuad_split net chid pk Kp (k.each t).1) hm k.base.2).start (H0).start
theorem lawQuad_cap {t hm x ps} (c : capQuad oK ((FF).at' t) false (v t).R x ps) : (lawQuad (net := net) (chid := chid) (pk := pk) (Kp := Kp)
    (ad := ad) k t hm).cap x ps := c
/-- End to end for the built family: inputs at most R / min(C, inputs) epochs old. nc, nc2, H, zb are WitClean, which node_break gives
    with the version as one more unit (its lists: versC_tg, versS_wf). -/
theorem live_pool_built {Sg D D2 Z} {s : St W4 (Win W4 × Ch W4)} (nc : NC (oK).H (zero oK) D)
    (nc2 : NC (oK).H (zero oK) D2) (one : ∀ a ∈ D, (oK).H a.1 a.2 ≠ oneQuad (val oK)) (h : ChainS oK P H0 (FF).sch (ch.map (mb oK)) s)
    (H : ((FF).split D2 nc2).Ok Sg D (leavesM (ch.map (mb oK))) (viewsM oK P (ch.map (mb oK))) Z (mkM oK P ch))
    (zb : Z.map (·.b) = Safe.bodies (ch.map (·.1))) {Q G Au} (eQ : Q = (FF).at' ch.length) (eG : G = upH H0 ((FF).h ch.length))
    (eA : Au = quorum (v ch.length).r ad) (hm : Q.C ≤ (v ch.length).m) (wd : ∀ t < ch.length, (v t).p.room ≤ wideQuad P false (v ch.length).d)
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
  refine live_pool (F := (FF).split D2 nc2) ⟨nc, opsQuad_num _ _ _ _, k.base.1⟩ h H zb rfl rfl rfl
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
/-- the light host's history calls are well formed: files of a chain that can exist, rows that pass -/
theorem light_wf {t vs s ks m q rows} (l : List.length vs < 2 ^ P.dH) (h : acceptL oK ((FF).at' t) (upH H0 ((FF).h t)) s ks m q rows = true)
    {hr x ps} : ∀ c ∈ ((FF).N t).fileC vs ++ ((FF).N t).chkC hr x ps rows, WfQuad c.1 c.2 := by
  simp only [acceptL, Bool.and_eq_true] at h
  exact calls_wf net chid pk Kp (k.each t).1
    (Nat.le_trans (Nat.le_of_lt (PrunedWindows.x_lt k.base.1 l)) (Nat.pow_le_pow_right (by omega) k.base.2))
    (Bool.and_eq_true_iff.1 ((ok_appQ ..).symm.trans h.1.2)).2
-- the standard dials m = 8, d = 13 meet hm and wd; 4,096 rows carry 1,365 epochs
example : Par.stdLag.C ≤ 8 ∧ Par.stdLag.room ≤ wideQuad .stdLag false 13 ∧ Par.stdLag.C * 1365 ≤ 4096 := by decide
end LedgerRules.ChainCircuits
#print axioms LedgerRules.ChainCircuits.live_pool_built
