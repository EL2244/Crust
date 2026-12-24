import LedgerRules.PoolAcceptance
import LedgerRules.ReorgReplay
import LedgerRules.LiveBytes
/-! End to end: the node with upgrades, mints, the lane and bytes accepts the versions of a built plan. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.ChainCircuits
open Safe Safe.Fam List
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {F : Fam o P Hs} {Sg : W × W → Prop} {D : List (Call W)}
  {ch : List (Blk W × List (Mt W))} {s : St W (Hs.S W) × List Nat × Int} {Z : List (WB W)}
theorem node_inv {sch} {Ln : Lane W} {b ms s'} (h : NodeL o P Hs sch Ln ((b, ms) :: ch) s') :
    ∃ s, NodeL o P Hs sch Ln ch s ∧ applyL o (P.re (sch s.1.n).1) (Hs.re (sch s.1.n).2) Ln s b ms = .ok s' := by
  cases h; exact ⟨_, ‹_›, ‹_›⟩
theorem node_nil {sch} {Ln : Lane W} {s'} (h : NodeL o P Hs sch Ln [] s') : s' = (genesis o P Hs, Ln.init) := by cases h; rfl
/-- the lane lane0 holds the ids used and the value in the pool -/
theorem lane_state (h : NodeL o P Hs F.sch (lane0 P) ch s) : 0 ∉ s.2.1 ∧ (∀ b ∈ Safe.bodies (ch.map (·.1)), b.coin ≠ 0 → b.coin ∈ s.2.1) ∧
    s.2.2 + ((Safe.bodies (ch.map (·.1))).map fun b => toInt b.vbal + b.fee.toNat).sum = ((mkM o P ch).map fun m => (m.2.v.toNat : Int)).sum := by
  induction ch generalizing s with
  | nil => cases node_nil h; exact ⟨nofun, nofun, rfl⟩
  | cons l ch ih =>
    obtain ⟨b, ms⟩ := l
    obtain ⟨s, h, a⟩ := node_inv h
    have ih := ih h
    obtain ⟨_, _, m, e⟩ := (applyL_iff (F.sch_ok s.1.n).1).1 a
    have q : Safe.bodies (((b, ms) :: ch).map (·.1)) = Safe.bodies (ch.map (·.1)) ++ b.flatten.map (·.1) := by simp [Safe.bodies]
    rw [e, q]
    refine ⟨?_, fun y my z => ?_, ?_⟩
    · simp only [mem_append, mem_reverse, mem_map, coinsOf, mem_filter, not_or]
      exact ⟨fun ⟨x, mx, e⟩ => (m.2 x mx).2.1 e, fun g => by simp at g, ih.1⟩
    · refine mem_append_right _ (mem_append.2 ((mem_append.1 my).symm.imp (fun g => ?_) (ih.2.1 y · z)))
      obtain ⟨x, mx, rfl⟩ := mem_map.1 g
      exact mem_reverse.2 (mem_filter.2 ⟨mem_map_of_mem mx, by simpa using z⟩)
    · have := ih.2.2
      have k : (b.flatten.map Out).sum = (b.flatten.map fun x => toInt x.1.vbal + x.1.fee.toNat).sum := rfl
      simp only [mkM, map_append, sum_append, map_map, Function.comp_def] at this ⊢
      exact (show ∀ a b c d e f : Int, a + b = c → d = e → a - d + f + (b + e) = c + f by omega) _ _ _ _ _ _ this k
/-- Liveness, end to end. On a witnessed chain with upgrades and mints, a plan built under the parameters Q in force, its inputs
    filed under anchor n and unspent, is proved from keys and public data, whatever the disk says, and the node accepts it. -/
theorem live_end (c : Cx o P D) (h : NodeL o P Hs F.sch (lane0 P) ch s)
    (H : F.Ok Sg D (leavesM (ch.map (mb o))) (viewsM o P (ch.map (mb o))) Z (mkM o P ch)) (zb : Z.map (·.b) = Safe.bodies (ch.map (·.1)))
    {Q G Au} (eQ : Q = F.at' ch.length) (eG : G = upH Hs (F.h ch.length)) (eA : Au = F.Au ch.length)
    (law : Law o (F.at' ch.length) (upH Hs (F.h ch.length))) (cD : ancsC o P (now F ch).ancs ⊆ D)
    {Au' ks nk x q ck p all f sig fee n} (b : (∀ y ∈ q.ins, y.2.v ≤ P.MAX) → Built o Q Au' ks nk x q ck p all f)
    (vD : versC (F.N ch.length).sc ks nk q ck p (now F ch) sig fee n ⊆ D) (le : n ≤ ch.length)
    (ins : ∀ y ∈ q.ins, y.2.pk = (ks y.1).pk o P ∧ (∃ l ∈ (now F ch).leaves.take n, y.2.cm o ∈ l) ∧ ∀ z ∈ Z, y.2 ∉ (F.mv z).ins)
    (coin : q.ext.coin = 0 ∧ 0 ≤ q.pub ∨ q.ext.coin ≠ 0 ∧ q.ext.coin ∉ s.2.1) (till : q.ext.till = 0 ∨ ch.length ≤ q.ext.till)
    (cap : ∀ ps : Ps W, ps.length = Q.C ∧ (ps.filter (·.1)).length ≤ q.ins.length → (∀ u ∈ ps, u.1 = true → ∃ y ∈ q.ins,
      u.2 = ((ks y.1).mkk o P y.2, birth o P (((now F ch).find o P n (y.2.cm o)).getD []))) → law.cap (P.x n) ps)
    (age : ch.length ≤ Hs.exp (P.x n)) (win : Q.win = 0 ∨ P.x n ≤ x + Q.win.toNat) (hfee : fee ≤ q.cap)
    (room : ch.length + 1 < 2 ^ P.dH) (hs : sig.map Row.shape = Au.shape ∧ Q.ok (Au.met (val o) p.au (p.q.msg o Q) sig) = true)
    (wd : ∀ t < ch.length, (F.p t).room ≤ law.wide) :
    ∃ (y : Ent W) (s' : _), y.1.toHd = p.q.hd ∧ y.1.fee.toNat = fee ∧
      applyL o (F.at' ch.length) (upH Hs (F.h ch.length)) (lane0 P) s [[y]] [] = .ok s' ∧
      ∀ d : Advice W, ∃ st, proveC o Q _ d (now F ch) nk p sig fee n = some ([y], st) ∧ st.filterMap Stp.fact = Pack.facts o Q [y] ∧
        AllTrue o Q G Au (Au.ports (val o) p.au (p.q.msg o Q) sig) st := by
  obtain ⟨l0, l1, l2⟩ := lane_state h
  obtain ⟨y, s', hd, fe, ⟨v, cn, cv⟩, ap, pr⟩ := live_pool c h.split.1 H zb eQ eG eA law cD b vD le ins
    (coin.imp (·.1) fun g z mz q => g.2 (q ▸ l1 z.b (zb ▸ mem_map_of_mem mz) (q ▸ g.1))) till cap age win hfee room hs wd
  refine ⟨y, (s', _), hd, fe, (applyL_iff (F.ok _)).2 ⟨ap, ⟨⟨(nodup_singleton _).sublist filter_sublist, fun y m => ?_⟩,
    fun y m => ?_, fun k l => ?_⟩, ⟨.nil, nofun⟩, rfl⟩, pr⟩
  · cases mem_singleton.1 m; exact cn ▸ coin.elim (fun g => g.1 ▸ l0) (·.2)
  · cases mem_singleton.1 m; exact coin.imp (fun g => v ▸ g.2) fun g => cn ▸ g.1
  · obtain rfl : k = 0 := by simpa using l
    show toInt y.1.vbal + y.1.fee.toNat + 0 ≤ _
    unfold pool at cv; omega
/-- and on bytes: with evidence that the back end accepts, header and block pass -/
theorem live_bytes {o : Ops W4} {F : Fam o P Hs} {Ln : Lane W4} {ch} {s s' : St W4 (Hs.S W4) × Ln.S}
    (h : NodeL o P Hs F.sch Ln ch s) {y : Ent W4} {Q G}
    (eQ : Q = F.at' ch.length) (eG : G = F.h ch.length) (ap : applyL o Q (upH Hs G) Ln s [[y]] [] = .ok s') (wd : Q.Wide)
    (till : y.1.till.toNat < 2 ^ 32) (n : Q.maxN < 4096) (m : y.1.memo.length ≤ 32768) {L : Lim} {Check ev}
    (c : Check (Pack.stmt o Q L [y]) ev = true) (b : 2 ^ 21 ≤ L.body) (e : ev.length ≤ L.ev) (e' : ev.length < 2 ^ 32) :
    checkBlock Q o (upH Hs G) L Ln Check s (header Q o s'.1 [([y], ev)] []) (printBlk Q [([y], ev)] []) = .ok (s', [[y]], []) := by
  subst eQ eG
  have sp : Spec o (F.at' ch.length) (upH Hs (F.h ch.length)) _ _ s.1 := h.split.1.spec F.sch_ok (F.at' ch.length) (upH Hs (F.h ch.length))
  obtain ⟨_, _, a⟩ := applyL_inv (Hs := upH Hs (F.h ch.length)) (F.ok _) ap
  have k := ((sp.apply_inv (F.ok _) (F.N _).toSound a).1 y (.head _)).count
  exact bytes_live (l := [([y], ev)]) (F.ok _) wd (F.N _).toSound sp ap (by simp)
    (fun p q => by cases mem_singleton.1 q; exact ⟨nofun, e', fun z r => by cases mem_singleton.1 r; exact till⟩) (by simpa using c)
    (lone_fits (F.ok _).C.1 k.2.2.2 k.2.2.1 (Nat.lt_of_le_of_lt k.2.1 n) m (F.ok _).d.2 b e) (sorted_one ..)
end LedgerRules.ChainCircuits
#print axioms LedgerRules.ChainCircuits.live_end
