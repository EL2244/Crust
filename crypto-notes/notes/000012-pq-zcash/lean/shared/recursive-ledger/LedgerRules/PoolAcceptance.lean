import LedgerRules.LiveCache
import LedgerRules.SafeNode
import LedgerRules.SafeAuth
/-! End to end, the pool's half: acceptance under upgrades and mints, and the value in the pool. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.ChainCircuits
open Safe Safe.Fam List
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {F : Fam o P Hs} {Sg : W × W → Prop} {D : List (Safe.Call W)}
  {ch : List (Blk W × List (Mt W))} {s : St W (Hs.S W)} {Z : List (WB W)}
theorem cast_sum' {α} (f : α → Nat) (l : List α) : (l.map fun a => (f a : Int)).sum = ((l.map f).sum : Nat) := by
  induction l <;> simp_all
theorem sumO_nat' (l : List (W × Nat × W)) : 0 ≤ sumO l := by
  unfold sumO; rw [cast_sum' fun y : W × Nat × W => y.2.1]; omega
variable (o P ch) in
/-- minted less what left: the pool counter -/
def pool : Int := ((mkM o P ch).map fun m => (m.2.v.toNat : Int)).sum - ((Safe.bodies (ch.map (·.1))).map fun b => toInt b.vbal + b.fee.toNat).sum
/-- Pool counter. The counter covers any set of filed, unspent notes. -/
theorem pool_covers (c : Cx o P D) {lv vs} (H : F.Ok Sg D lv vs Z (mkM o P ch))
    (zb : Z.map (·.b) = Safe.bodies (ch.map (·.1))) {ks : Acct → PK W} {ins : List (Acct × Note W)} (nd : (ins.map (·.2.cm o)).Nodup)
    (i : ∀ y ∈ ins, openC o (ks y.1) y.2 ⊆ D ∧ y.2.pk = (ks y.1).pk o P ∧ (∃ l ∈ lv, y.2.cm o ∈ l) ∧
      ∀ g ∈ acts vs, g.2.1 ≠ Hs.Nf (val o) ((ks y.1).mkk o P y.2) (.ofNat g.1)) : sumV (ins.map (·.2)) ≤ pool o P ch := by
  have L := H.ledger c
  have sp := L.supply
  have := sum_split (g := (⟨fun _ => [], fun _ => [], fun _ => [], (·.2.cm o), fun _ => 0, (·.2.v.toNat), (·.cm o), fun _ => 0,
      (·.v.toNat)⟩ : Sig Unit (Acct × Note W) (Mk W) W)) _ ins (L.oneBirth.sublist ((filter_sublist (p := fun n : Mk W =>
      n.cm o ∉ (Z.flatMap F.sps).map (·.cm o P))).map _)) nd fun y m => by
    obtain ⟨oc, pk, ⟨l, ml, g⟩, lv⟩ := i y m
    obtain ⟨t, x, md, e1, _, e2, _⟩ := H.leaf_made c oc ml g
    refine ⟨x, mem_filter.2 ⟨?_, decide_eq_true fun q => ?_⟩, e1, congrArg UInt64.toNat e2⟩
    · exact mem_append.2 (md.imp (fun ⟨z, mz, _, q⟩ => mem_flatMap.2 ⟨z, mz, q⟩) fun q => mem_map_of_mem (f := (·.2)) q)
    · obtain ⟨a, ma, e3⟩ := mem_map.1 q
      obtain ⟨z, mz, ma⟩ := mem_flatMap.1 ma
      obtain ⟨g, mg, _, e4⟩ := H.spent_shows c oc pk mz ma (e3.trans e1)
      exact lv g mg e4
  rw [pool, ← zb, map_map, cast_sum' (fun m : Nat × Mk W => m.2.v.toNat), sumV, map_map]
  simp only [Function.comp_def] at this ⊢
  rw [cast_sum' fun y : Acct × Note W => y.2.v.toNat]
  omega
theorem Apart.symm {z z' : WB W} (h : Apart o P z z') : Apart o P z' z :=
  ⟨fun m a b => h.1 m b a, Decidable.or_iff_not_imp_left.2 fun q e => h.2.elim (fun g => q (e ▸ g)) (· e.symm)⟩
theorem Apart.ne {Au} {N : Slot o P Hs} (c : Cx o P D) {z z' : WB W} (b : BOk Au N Sg D z) (b' : BOk Au N Sg D z') (h : Apart o P z z') :
    z.b.m o P ≠ z'.b.m o P := fun e => by
  obtain ⟨hd, i, _⟩ := c.same_id c b b' e
  obtain ⟨r, q, _⟩ := b.m_share c b' e
  rcases mem_append.1 q with q | q
  · exact let ⟨a, m, _⟩ := mem_map.1 q; h.1 _ (mem_map_of_mem m) (i ▸ mem_map_of_mem m)
  · exact h.2.elim (fun g => by simp [WB.us, g] at q) (· (congrArg Hd.coin hd).symm)
theorem sps_nodup {Au} {N : Slot o P Hs} (c : Cx o P D) {z : WB W} (b : BOk Au N Sg D z) : ((z.sps o P).map (·.cm o P)).Nodup := by
  have := (pairwise_flatMap.1 (nodup_cons.1 b.nodup).2).2
  rw [← b.aps_pairs c, pairwise_map] at this
  refine pairwise_map.2 (pairwise_filter.2 (this.imp_of_mem fun {a a'} m m' r s s' e => r _ (.head _) _ (.head _) ?_))
  obtain ⟨_, _, p⟩ := b.ap m; obtain ⟨_, _, p'⟩ := b.ap m'
  obtain ⟨e1, e2, e3, e4, _⟩ := c.scm p.pos p'.pos s s' e
  have k : a.mkk o P = a'.mkk o P := by simp only [AP.mkk, Pos.mkk, e1, e2, e3, e4]
  exact (p.shows c s).1.trans (k ▸ (p'.shows c s').1.symm)
/-- the counter covers the outflow of any witnessed bodies whose inputs are unspent and apart -/
theorem pool_block (c : Cx o P D) {lv vs} (H : F.Ok (fun _ => True) D lv vs Z (mkM o P ch))
    (zb : Z.map (·.b) = Safe.bodies (ch.map (·.1))) {zs : List (WB W)}
    (r : ∀ z ∈ zs, F.B (fun _ => True) D z ∧ Anch o P Hs lv vs z ∧ ∀ m ∈ (F.mv z).ins, ∀ y ∈ Z, m ∉ (F.mv y).ins)
    (ap : zs.Pairwise fun z z' => ∀ m ∈ (F.mv z).ins, m ∉ (F.mv z').ins) :
    (zs.map fun z => toInt z.b.vbal + z.b.fee.toNat).sum ≤ pool o P ch := by
  have L := H.ledger c
  have sp := L.supply
  have := sum_split (g := F.sig) _ (zs.flatMap F.sps) (L.oneBirth.sublist ((filter_sublist (p := fun n : Mk W =>
      n.cm o ∉ (Z.flatMap F.sps).map (·.cm o P))).map _)) (by
    rw [map_flatMap]
    refine nodup_flatMap.2 ⟨fun z m => sps_nodup (cx c _) (r z m).1, ap.imp_of_mem fun {z z'} m m' q u g g' => ?_⟩
    obtain ⟨a, ma, rfl⟩ := mem_map.1 g; obtain ⟨a', ma', e⟩ := mem_map.1 g'
    exact q _ (mem_map_of_mem ma) (mem_map.2 ⟨a', ma', H.same_note c (r z' m').1 (r z' m').2.1 (r z m).1 (r z m).2.1 ma' ma (.inl e)⟩))
    fun a m => by
      obtain ⟨z, mz, ma⟩ := mem_flatMap.1 m
      obtain ⟨b, an, u⟩ := r z mz
      obtain ⟨_, _, x, md, e1, _, e2, _⟩ := H.birth c b an ma
      refine ⟨x, mem_filter.2 ⟨?_, decide_eq_true fun q => ?_⟩, e1, congrArg UInt64.toNat e2⟩
      · exact mem_append.2 (md.imp (fun ⟨z, mz, _, q⟩ => mem_flatMap.2 ⟨z, mz, q⟩) fun q => mem_map_of_mem (f := (·.2)) q)
      · obtain ⟨a', ma', e3⟩ := mem_map.1 q
        obtain ⟨y, my, ma'⟩ := mem_flatMap.1 ma'
        exact u _ (mem_map_of_mem ma) y my (mem_map.2 ⟨a', ma', H.same_note c (H.body y my).1 (H.body y my).2 b an ma' ma (.inl (e3.trans e1))⟩)
  have k : (zs.map fun z => toInt z.b.vbal + z.b.fee.toNat).sum ≤ (((zs.flatMap F.sps).map (·.p.v.toNat)).sum : Nat) := by
    clear this ap
    induction zs with
    | nil => simp
    | cons z t ih =>
      have := (r z (.head _)).1.bal (cx c _); have := ih fun y m => r y (.tail _ m)
      simp only [map_cons, sum_cons, flatMap_cons, map_append, sum_append, Fam.sps, Fam.at'] at *
      omega
  rw [pool, ← zb, map_map, cast_sum' (fun m : Nat × Mk W => m.2.v.toNat)]
  simp only [Function.comp_def, Fam.sig, Safe.sig] at this ⊢
  omega
variable (F ch) in
/-- the archive, read under the parameters in force -/
abbrev now : Arch W ((upH Hs (F.h ch.length)).S W) := archS o P Hs F.sch (ch.map (mb o))
/-- LIVENESS. On a witnessed chain with upgrades and mints, a plan built under the parameters Q in force, its inputs
    filed under anchor n and unspent, is proved from keys and public data, whatever the disk says, the pool's rules accept it,
    and the counter covers it. -/
theorem live_pool (c : Cx o P D) (h : ChainS o P Hs F.sch (ch.map (mb o)) s)
    (H : F.Ok Sg D (leavesM (ch.map (mb o))) (viewsM o P (ch.map (mb o))) Z (mkM o P ch)) (zb : Z.map (·.b) = Safe.bodies (ch.map (·.1)))
    {Q G Au} (eQ : Q = F.at' ch.length) (eG : G = upH Hs (F.h ch.length)) (eA : Au = F.Au ch.length)
    (law : Law o (F.at' ch.length) (upH Hs (F.h ch.length))) (cD : ancsC o P (now F ch).ancs ⊆ D)
    {Au' ks nk x q ck p all f sig fee n} (b : (∀ y ∈ q.ins, y.2.v ≤ P.MAX) → Built o Q Au' ks nk x q ck p all f)
    (vD : versC (F.N ch.length).sc ks nk q ck p (now F ch) sig fee n ⊆ D) (le : n ≤ ch.length)
    (ins : ∀ y ∈ q.ins, y.2.pk = (ks y.1).pk o P ∧ (∃ l ∈ (now F ch).leaves.take n, y.2.cm o ∈ l) ∧ ∀ z ∈ Z, y.2 ∉ (F.mv z).ins)
    (coin : q.ext.coin = 0 ∨ ∀ z ∈ Z, z.b.coin ≠ q.ext.coin) (till : q.ext.till = 0 ∨ ch.length ≤ q.ext.till)
    (cap : ∀ ps : Ps W, ps.length = Q.C ∧ (ps.filter (·.1)).length ≤ q.ins.length → (∀ u ∈ ps, u.1 = true → ∃ y ∈ q.ins,
      u.2 = ((ks y.1).mkk o P y.2, birth o P (((now F ch).find o P n (y.2.cm o)).getD []))) → law.cap (P.x n) ps)
    (age : ch.length ≤ Hs.exp (P.x n)) (win : Q.win = 0 ∨ P.x n ≤ x + Q.win.toNat) (hfee : fee ≤ q.cap)
    (room : ch.length + 1 < 2 ^ P.dH) (hs : sig.map Row.shape = Au.shape ∧ Q.ok (Au.met (val o) p.au (p.q.msg o Q) sig) = true)
    (wd : ∀ t < ch.length, (F.p t).room ≤ law.wide) :
    ∃ (y : Ent W) (s' : _), y.1.toHd = p.q.hd ∧ y.1.fee.toNat = fee ∧
      (toInt y.1.vbal = q.pub ∧ y.1.coin = q.ext.coin ∧ q.pub + fee ≤ pool o P ch) ∧
      apply o (F.at' ch.length) (upH Hs (F.h ch.length)) s [[y]] = .ok s' ∧
      ∀ d : Advice W, ∃ st, proveC o Q _ d (now F ch) nk p sig fee n = some ([y], st) ∧ st.filterMap Stp.fact = Pack.facts o Q [y] ∧
        AllTrue o Q G Au (Au.ports (val o) p.au (p.q.msg o Q) sig) st := by
  subst eQ eG eA
  obtain ⟨a1, a2, a3⟩ := h.arch
  have A : ArchOk o (F.at' ch.length) (upH Hs (F.h ch.length)) (now F ch) := archS_ok F.sch_ok _ (F.at' ch.length) (upH Hs (F.h ch.length))
  have ln : (now F ch).views.length = ch.length := by rw [a2]; simp [viewsM]
  have G := guard_fam c H
  rw [← a2, ← a3] at G H; rw [ln] at G
  obtain ⟨an, e⟩ : ∃ an, (now F ch).ancs[n]? = some an := ⟨_, getElem?_eq_getElem (by rw [A.spec.anc.len, ln]; omega)⟩
  have ins' := fun y m => (ins y m).imp_right (And.imp_right fun g => show ¬ ∃ z ∈ Z, y.2 ∈ (F.mv z).ins from fun ⟨z, mz, q⟩ => g z mz q)
  obtain ⟨ws, s', B, hw, pv, hR, _, ap⟩ := A.version law (cx c _) G cD b vD e ins'
    (coin.imp_right fun g ⟨z, mz, q⟩ => g z mz q) (ln.symm ▸ till) cap (ln.symm ▸ age) win hfee
    (ln.symm ▸ room) hs (a2 ▸ h.wide F.sch_ok fun t l => wd t (by simpa using l))
  have fe : (UInt64.ofNat fee).toNat = fee := Nat.mod_eq_of_lt (by have := B.fee.2.1; have := f.2.2.2.toNat_lt; omega)
  have cv := pool_covers c H zb B.nodup fun y m => by
    have d : heldC (F.N ch.length).sc (ks y.1) y.2 _ ⊆ D := fun _ g =>
      vD (mem_append_left _ (mem_append_right _ (mem_flatMap.2 ⟨y, m, g⟩)))
    obtain ⟨pk, ⟨l, ml, g⟩, u⟩ := ins' y m
    exact ⟨(append_subset.1 d).1, pk, ⟨l, mem_of_mem_take ml, g⟩, A.live.1 (A.unspent G d pk (mem_of_mem_take ml) g u).2⟩
  refine ⟨_, s', rfl, fe, ⟨B.hd.1, B.hd.2.2.1, by have := B.bal; have := sumO_nat' q.outs; omega⟩, a1 ▸ ap, fun d => ?_⟩
  · obtain ⟨st, r1, r2, r3⟩ := B.ok.cached (Au := F.Au ch.length)
      (ss := (F.Au ch.length).ports (val o) p.au (p.q.msg o (F.at' ch.length)) sig) (F.ok _) pv (fun s m => by
      obtain ⟨y, my, rfl⟩ := mem_map.1 m
      obtain ⟨k, w, mw, rfl | rfl⟩ := (mem_tabOf ..).1 my
      · exact ⟨_, _, _, rfl, (hR k w mw).1, nil_subset _⟩
      · exact ⟨_, _, _, rfl, (hR k w mw).2, Subset.refl _⟩) d
    refine ⟨st, r1, r2.trans ?_, r3⟩
    rw [B.ok.facts (F.ok _) hw, filterMap_map]; exact congrFun filterMap_eq_map' _
/-- BLOCKS. Witnessed entries inside their life, with free inputs and coins, pairwise apart, within the room, are accepted in any
    order and grouping, with any mints; their ids differ; the counter covers every part of them. -/
theorem block_pool (c : Cx o P D) (h : ChainS o P Hs F.sch (ch.map (mb o)) s)
    (H : F.Ok (fun _ => True) D (leavesM (ch.map (mb o))) (viewsM o P (ch.map (mb o))) Z (mkM o P ch))
    (zb : Z.map (·.b) = Safe.bodies (ch.map (·.1))) (law : Law o (F.at' ch.length) (upH Hs (F.h ch.length))) {b : Blk W} {ms} (z : Ent W → WB W)
    (r : ∀ y ∈ b.flatten, Ready (F.Au ch.length) (now F ch) (F.N ch.length) D (fun n => ∃ z ∈ Z, n ∈ (F.mv z).ins)
      (fun u => ∃ z ∈ Z, z.b.coin = u) y (z y))
    (ap : b.flatten.Pairwise fun y y' => Apart o (F.at' ch.length) (z y) (z y')) (room : ch.length + 1 < 2 ^ P.dH)
    (fit : (b.leaves ++ ms).length ≤ (F.p ch.length).room) (one : b.all Pack.one = true) :
    (∃ s', apply o (F.at' ch.length) (upH Hs (F.h ch.length)) s b ms = .ok s') ∧ (b.flatten.map (·.1.m o P)).Nodup ∧
    ∀ l, l <+ b.flatten → (l.map fun y => toInt y.1.vbal + y.1.fee.toNat).sum ≤ pool o P ch := by
  obtain ⟨a1, a2, a3⟩ := h.arch
  have A : ArchOk o (F.at' ch.length) (upH Hs (F.h ch.length)) (now F ch) := archS_ok F.sch_ok _ (F.at' ch.length) (upH Hs (F.h ch.length))
  have ln : (now F ch).views.length = ch.length := by rw [a2]; simp [viewsM]
  have G := guard_fam c H
  rw [← a2, ← a3] at G H; rw [ln] at G
  refine ⟨a1 ▸ A.accepts (F.ok _) law G z r ap (ln.symm ▸ room) fit (Bool.or_eq_true_iff.2 (.inr one)),
    pairwise_map.2 (ap.imp_of_mem fun m m' a => (r _ m).body ▸ (r _ m').body ▸ a.ne (cx c _) (r _ m).ok (r _ m').ok), fun l sl => ?_⟩
  have r := fun y (m : y ∈ l) => r y (sl.subset m)
  have mv : ∀ y ∈ l, F.mv (z y) = (z y).mv o (F.at' ch.length) := fun y m => by rw [Fam.mv, (r y m).t, ln]
  have := pool_block c H zb (zs := l.map z) (forall_mem_map.2 fun y m =>
    ⟨by rw [Fam.B, (r y m).t, ln]; exact (r y m).ok, fun k l => let ⟨n, a, b, c, d, sn, u, e⟩ := (r y m).an k l; ⟨n, a, b, c, d, sn, run_down u, e⟩,
      fun u g x mx t => (r y m).free u (mv y m ▸ g) ⟨x, mx, t⟩⟩)
    (pairwise_map.2 ((ap.sublist sl).imp_of_mem fun m m' a => by rw [mv _ m, mv _ m']; exact a.1))
  rw [map_map] at this
  exact Int.le_trans (Int.le_of_eq (congrArg List.sum (map_congr_left fun y m => by simp only [Function.comp, (r y m).body]))) this
end LedgerRules.ChainCircuits
#print axioms LedgerRules.ChainCircuits.live_pool
#print axioms LedgerRules.ChainCircuits.block_pool
