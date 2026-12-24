import HostLayer.NonUnitDiskGames
import LedgerRules.NodeAnyHash
/-! The PRIVATE disk, stolen. The proofs of 28 games read the run only through Inv, Then and Clean, which a theft keeps;
    this file proves receive, liveness and key on these premises. -/
set_option linter.unusedSectionVars false
namespace LedgerRules
structure Rch {W} [DecidableEq W] {c : Core W} (E : Env W) (w : World c) (G : Ghost c) : Prop where
  inv : Inv E w G
  past : ∀ {i n}, w.nodes[i]? = some n → Then E w G i n
  clean : ∀ Q, Duty c E Q → (∀ p ∈ w.bad, Q (E.seed p)) → Clean Q w
namespace HostCore
open List LedgerRules.Criterion LedgerRules.Criterion.TwoOrders
variable {W : Type} [DecidableEq W] {c : Core W} {Y : Cached c} {priv I} {E : Env W}
theorem given_cl {w : World Y.core} {X Q p x} (cl : Clean Q (put w X)) : Given priv w p x → Q x
  | .inl q => cl.K x q
  | .inr ⟨_, .inl ⟨y, a, _, q⟩⟩ => cl.inbox y a x q
  | .inr ⟨_, .inr (.inl ⟨r, y, a, _, _, q⟩)⟩ => (cl.plan (r := r) (x := reP y) (by rw [put_plan, a]; rfl)).plan x q
  | .inr ⟨_, .inr (.inr ⟨_, k, a, q⟩)⟩ => (cl.packs (reK k) (mem_map.2 ⟨_, mem_of_getElem? (Option.join_eq_some_iff.1 a), rfl⟩)).1 x q
theorem step_rch (L : Y.Law priv I) {w v : World Y.core} {X G m} (h : Ok priv I E w) (r : Rch E (put w X) G) (e : step E w m = some v) :
    ∃ X' G', Rch E (put v X') G' := by
  suffices ∃ X' G', LedgerRules.Ok E (put w X) (put v X') G' ∧ GLe G G' ∧ ∀ Q, Duty c E Q → Clean Q (put w X) → (∀ p ∈ v.bad, Q (E.seed p)) → Clean Q (put v X') from
    let ⟨X', G', o, g, k⟩ := this
    ⟨X', G', o.inv, fun a => (o.past _ _ a).elim (fun a => (r.past a).mono o.le g) id,
      fun Q D b => k Q D (r.clean Q D fun p m => b p (o.le.bad.subset m)) b⟩
  cases t : theft m with
  | false =>
    obtain ⟨_, s, _, _, rfl, -⟩ := (step_sim (X := X) L h m fun _ => t).left e
    exact ⟨_, _, LedgerRules.step_ok r.inv s, step_gle .., fun _ D i b => step_clean D i s b⟩
  | true =>
    match m, t with
    | .reveal (.disk p d), _ =>
      cases (ite_none e).2
      have g := r.inv.goods (diskOf_wits (p := p) (d := d)); rw [put_disk] at g
      refine ⟨_ :: X, G, ((r.inv.ok.kf g).pak _).emit (.reveal (.disk p d)) _, .refl _, fun Q D i _ => ?_⟩
      have z := (i.disk D p d).2; rw [put_disk] at z
      exact Clean.emit (c := c) (w := { put w X with KF := _, paks := _ }) (by exact { i with }) _
        (cl_cons.2 ⟨fun x m => given_cl i ((h.load L p d).2 x m), cl_map.2 fun y hy => z _ (List.mem_map_of_mem hy)⟩)
theorem run_rch (L : Y.Law priv I) {v} : ∀ {ms} {w : World Y.core} {X G}, Ok priv I E w → Rch E (put w X) G → run E w ms = some v →
    Ok priv I E v ∧ ∃ X' G', Rch E (put v X') G'
  | [], _, _, _, h, r, e => by cases e; exact ⟨h, _, _, r⟩
  | _ :: _, _, _, _, h, r, e => let ⟨_, a, b⟩ := run_cons e; let ⟨_, _, r⟩ := step_rch L h r a; run_rch L (step_ok L h a) r b
theorem rch_start : Rch E (World.start c) (ghost E []) := ⟨run_inv (ms := []) rfl, run_then (ms := []) rfl, fun _ D => run_clean (ms := []) D rfl⟩
end HostCore
end LedgerRules
namespace LedgerRules.ChainCircuits.Variants
open Safe List
open Safe.X (Ext coreX)
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {X : Safe.X.Ext o P Hs} {N : Slot o P Hs} {D : List (Safe.Call W)}
  {mde : Mode} {E : Env W} {w : World (coreX X)} {G : Ghost (coreX X)} {n : Node (coreX X)} {t : Nat} {law : Law o P Hs}
variable (L : Lv X)
include L
theorem no_receiveT (c : Cx o P D) (r : Rch E w G)
    (k : Safe.X.runB N.sc E w G ++ (wits w).flatMap (X.wit N.sc) ⊆ D) (hn : w.nodes[t]? = some n) (k2 : recvC E w N.sc n ⊆ D) :
    winAt E w t n .receive = false := by
  have i := r.inv
  have k1 : baseC N.sc w ⊆ D := fun _ m => k ((mem_append.1 m).elim
    (fun m => mem_append_left _ (mem_append_left _ (mem_append_left _ m))) (mem_append_right _))
  have A := at_node L (N := N) c i k1 hn
  obtain ⟨ls, wc⟩ := i.node t n hn
  refine Bool.eq_false_iff.2 fun h => ?_
  simp only [winAt, any_eq_true, Bool.and_eq_true, Option.any_eq_true, all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    contains_iff_mem] at h
  obtain ⟨x, mx, y, my, _, m, mm, ⟨⟨⟨md, af⟩, _⟩, _⟩, a, ha, h⟩ := h
  obtain ⟨ac, pk, _⟩ := honestAcct_some ha
  have d : heldC N.sc (kOfA o E a) m (P.x n.chain.length) ⊆ D := fun _ q => k2 (mem_flatMap.2 ⟨x, mx, mem_append_left _
    (mem_flatMap.2 ⟨y, my, mem_flatMap.2 ⟨m, mm, mem_flatMap.2 ⟨a, ac, q⟩⟩⟩)⟩)
  rcases h with ⟨pl, h⟩ | h
  · obtain ⟨l, ml, xl⟩ := wc.mem_exec.1 mx
    have pa : x.node ∈ n.path := by rw [wc.path_eq, (Link.mem_exec xl).1]; exact mem_append_left _ (mem_map_of_mem ml)
    obtain ⟨_, b, _, wb, _, eb, _⟩ := wc.anc pa
    obtain ⟨u, _, iu, le, _, _, _, mail⟩ := r.past wb.node
    obtain ⟨e, mail⟩ := mail x (eb ▸ mem_filter.2 ⟨mx, by simp⟩) rfl
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 (e ▸ pl)
    obtain ⟨z, hz, id⟩ := planOf_some hj
    obtain ⟨_, _, hz'⟩ := le.closed j z hz (iu.closed hz id)
    obtain ⟨_, p1, p2⟩ := Safe.X.planMatch c (fun _ q => k (mem_append_left _ (mem_append_left _ (mem_append_right _ (mem_append_left _ q))))) L.like i
      (Safe.X.linked L.like c k i) n wc.mem x mx j _ hz' id
    obtain ⟨m', q, e⟩ := mem_map.1 (map_append ▸ (p1.append p2).subset md)
    have oc := (append_subset.1 d).1
    cases note_inj c.nc c.num (fun _ g => k2 (mem_flatMap.2 ⟨x, mx, mem_append_right _
        (mem_flatMap.2 ⟨m', mem_madeBy.2 ⟨j, _, hz', id, q⟩, g⟩)⟩))
      (n := m') (m := m) (fun _ g => oc ((sublist_append_left _ _).subset g)) (congrArg Prod.fst e)
    have := le.inbox.subset (mail m (mem_madeBy.2 ⟨j, z, hz, id, q⟩) a (Option.filter_eq_some_iff.1 ha).1)
    exact absurd (contains_iff_mem.2 (mem_inboxAt.2 ⟨rfl, _, pa, this⟩)) (Bool.eq_false_iff.1 h)
  · refine absurd (((archOk c.ok N.toSound _).accept_iff c.ok A.guard (A.len.symm ▸ d)).2
      ⟨pk.symm, A.made _ (mem_flatMap.2 ⟨x, mx, md⟩), fun ⟨z, mz, q⟩ => ?_⟩) (Bool.eq_false_iff.1 ((L.acc ..).symm.trans h))
    obtain ⟨x', mx', lt, md'⟩ := born_below L c i k1 wc z mz m q
    cases flat_inj (Nodup.of_map _ A.led.mN) mx mx' md md'
    exact Bool.eq_false_iff.1 (af z (mem_filter.2 ⟨mz, by simpa using lt⟩)) ((contains_iff_mem (α := (coreX X).Note)).2 q)
theorem live_XT [Flo P Hs] (law : Law o P Hs) (d : Decl law (nfIn N D)) (hN : 0 < P.maxN) (hw : P.win.toNat < 2 ^ 63)
    (ek : EnvOk o E) (c : Cx o P D) (r : Rch E w G) {g} (hg : g ∈ lively)
    (tmp : g ∈ [Game.reprove, .refork, .bump] → Tmp E w L) (k : liveC E w G L N.sc g ⊆ D) : win mde E w g = false := by
  have i := r.inv
  obtain ⟨k0, k2⟩ := append_subset.1 k
  have k1 : baseC N.sc w ⊆ D := fun _ m => k0 ((mem_append.1 m).elim
    (fun m => mem_append_left _ (mem_append_left _ (mem_append_left _ m))) (mem_append_right _))
  have k2 : ∀ {t : Nat} {n}, w.nodes[t]? = some n → gameC E w G L N.sc n g ⊆ D :=
    fun hn _ m => k2 (mem_flatMap.2 ⟨_, mem_of_getElem? hn, m⟩)
  refine Bool.eq_false_iff.2 fun h => ?_
  obtain ⟨fr, t, n, hn, h⟩ := win_at h
  have lost : fair mde w = true → gameC E w G L N.sc n .spend ⊆ D → ∀ y, y ∉ lost E w t n := fun fr k y m =>
    let ⟨a, b, _⟩ := lost_read.1 m
    Bool.eq_false_iff.1 b (swept L law d ek hN hw c i fr k1 hn a fun _ q => k (mem_flatMap.2 ⟨y, (held_read.1 a).1, q⟩))
  have void : fair mde w = true → (∀ {t : Nat} {n}, w.nodes[t]? = some n → gameC E w G L N.sc n .survive ⊆ D) →
      ∀ y, y ∉ voided E w t n := fun fr k y m => by
    obtain ⟨n0, tb, st, v⟩ := voided_read i hn m
    obtain ⟨j, e⟩ := getElem?_of_mem v.mem
    exact not_voided L d c i k1 hn (by have := (fair_room c.ok fr hn).1; omega) v
      fun _ q => k v.tip (mem_flatMap.2 ⟨(y, j), mem_packL.2 (pack?_iff.2 e), q⟩)
  have stall : fair mde w = true → Tmp E w L → gameC E w G L N.sc n .bump ⊆ D → ∀ rb fs, (∀ c, ∀ f ∈ fs c, f ≤ c) →
      stalled E w rb fs t n ≠ true := fun fr tm k rb fs le m => by
    obtain ⟨j, x, an, dp, a, f, dk, s⟩ := stalled_read i hn m
    exact not_stalled L law d ek tm c i fr k1 hn s (le _ _ s.fee) fun _ q => k (mem_flatMap.2 ⟨(x, j), mem_planL.2 s.get,
      mem_flatMap.2 ⟨f, mem_range.2 (Nat.lt_succ_of_le (le _ _ s.fee)), mem_flatMap.2
        ⟨dp, mem_range.2 (List.getElem?_eq_some_iff.1 s.path).1, q⟩⟩⟩)
  simp only [lively, mem_cons, not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact let ⟨y, m, _⟩ := any_eq_true.1 h; lost fr (k2 hn) y m
  · exact let ⟨y, m, _⟩ := any_eq_true.1 h; lost fr (k2 hn) y m
  · exact Bool.eq_false_iff.1 (no_receiveT L c r k0 hn (k2 hn)) h
  · rcases Bool.or_eq_true_iff.1 h with h | h
    · have := empty_ok L law c.ok i hn (by have := (fair_room c.ok fr hn).1; omega)
      rw [Option.isNone_iff_eq_none.1 h] at this; cases this
    · exact let ⟨y, m, _⟩ := any_eq_true.1 h; void fr k2 y m
  · exact let ⟨y, m, _⟩ := any_eq_true.1 h; void fr k2 y m
  · exact stall fr (tmp (by simp)) (k2 hn) false ([·]) (by simp) h
  · exact stall fr (tmp (by simp)) (k2 hn) true ([·]) (by simp) h
  · exact stall fr (tmp (by simp)) (k2 hn) _ _ (fun _ _ m => Nat.le_of_lt (mem_range.1 m)) h
theorem live_likeT [Flo P Hs] (law : Law o P Hs) (d : Decl law (nfIn N D)) (hN : 0 < P.maxN) (hw : P.win.toNat < 2 ^ 63) (ek : EnvOk o E)
    (ix : IdxInj o E) (c : Cx o P D) (r : Rch E w G) {g} (hg : g ∈ eleven)
    (tmp : g ∈ [Game.reprove, .refork, .bump] → Tmp E w L) (k : allC E w G L N.sc g ⊆ D) : win mde E w g = false := by
  rcases mem_append.1 hg with h | h
  · refine live_XT L law d hN hw ek c r h tmp ?_
    simp only [lively, mem_cons, not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact k
  simp only [mem_cons, not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · exact no_faithful L c.ok law.toSound (r.inv)
  · exact no_pay L c.ok hw ek.num (pkInj (Hs := Hs) (low := X.low) c.ok ek.seed ix c.nc (append_subset.1 k).1) (r.inv) c.nc (append_subset.1 k).2
  · exact no_stateless
end LedgerRules.ChainCircuits.Variants
namespace LedgerRules.ChainCircuits.Variants.PrivateDiskNode
open Safe List
open Safe.X (Ext coreX extV)
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {em : Bool} {Hs : Hist} {low : W → U} {cap : Option Nat} {N : Slot o P Hs} {D : List (Safe.Call W)}
  {mde : Mode} {E : Env W} {w : World (cQ o P em Hs low cap)}
variable {G : Ghost (cQ o P em Hs low cap)}
theorem dutyN {Q} (k : Knows o E Q) (pl : PubLaw o P Hs) (vp : VirtPub o P) (hP : P.Ok) (law : Sound o P Hs) : Duty (cQ o P em Hs low cap) E Q :=
  PoolPackProfiles.duty_prof (c := coreV o P em Hs low _) (Safe.X.dutyV (k.good.num _) (dutyS k pl vp hP law)) fun _ h => forall_mem_map.2 fun y m =>
    k.good.m (dq_body.1 (dq_pack.1 (packS_K h) y m).1).1
theorem live_profT [Flo P Hs] (law : Law o P Hs) (d : Duties law (nfIn N D)) (pv : P.LiveV) (ek : EnvOk o E) {Q} (kn : Knows o E Q) (ix : IdxInj o E)
    (c : Cx o P D) (r : Rch E w G) {g} (hg : g ∈ fifteen)
    (tmp : g ∈ [Game.reprove, .refork, .bump] → Tmp E w (lvV.prof cap)) (k : profC E w G N.sc g ⊆ D) : win mde E w g = false := by
  have i := r.inv
  have vp : VirtPub o P := virtPub_nat pv.vt
  have cl := r.clean _ (dutyN kn d.pub vp c.ok law.toSound) fun p _ => kn.atom.1 p
  rcases mem_append.1 hg with h | h
  · refine live_likeT (lvV.prof cap) law d.decl pv.n pv.win ek ix c r h tmp ?_
    simp only [eleven, lively, mem_append, mem_cons, not_mem_nil, or_false, or_assoc] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact k
  simp only [mem_cons, not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact no_prune (lvV.prof cap) c.ok law d.prune i fun y m x mx K mk => kn.mem K x mk ((cl.packs y m).1 x (mem_append_left _ mx))
  · exact no_canon ek i
  · exact no_deleg kn d.pub vp c.ok law.toSound i cl
  · exact no_sync (lvV.prof cap) kn d.pub d.sync ek law d.decl vp pv.dI pv.n pv.win c i cl k
end LedgerRules.ChainCircuits.Variants.PrivateDiskNode
namespace LedgerRules.Safe.X
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.Key List
variable {P : Par} {Hs : Hist}
theorem key_XT {Y : Kind P Hs} (op : ∀ lt p, Open (symOps lt) P Hs (Pub p)) (d : ∀ lt E p, Open (symOps lt) P Hs (Pub p) →
    Duty (coreAt (symOps lt) P Hs (Y _ (symOps lt)).low (Y _ (symOps lt)).ar) E (Pub p) → Duty (Y.design _ (symOps lt)) E (Pub p)) (mde) {lt accts roles} {w : World (Y.design _ (symOps lt))} {G}
    (r : Rch (symEnv accts roles lt) w G) : win mde (symEnv accts roles lt) w .key = false := win_false fun t n _ => by
  have k := key_K (mde := mde) (accts := accts) (roles := roles) (low := (Y _ (symOps lt)).low) (ar := (Y _ (symOps lt)).ar) (op lt) (ms := []) rfl
  rw [Bool.eq_false_iff] at k ⊢
  simp only [winAt, ne_eq, Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]
  rintro ⟨_, a, m, ⟨nb, q⟩ | q⟩
  · have c := r.clean _ (d lt _ a.1 (op ..) ((op lt a.1).duty (E := symEnv accts roles lt) (fun _ _ => pub_known) (fun _ _ => ⟨nofun, nofun⟩) (fun _ _ => ⟨nofun, nofun⟩)
      (fun _ => ⟨nofun, nofun⟩) (fun _ _ _ => ⟨nofun, nofun⟩) fun _ => ⟨pub_h (by decide), pub_h (by decide)⟩))
      fun p hp => ⟨fun e => nb (by injection e with e; exact e ▸ hp), nofun⟩
    exact (pub_known c.K q).2 rfl
  · exact k (Bool.or_eq_true_iff.2 (.inl (any_eq_true.2 ⟨a, m, Bool.or_eq_true_iff.2 (.inr (any_eq_true.2 (q.imp fun _ u =>
      ⟨u.1, Bool.or_eq_true_iff.2 (u.2.imp Bool.and_eq_true_iff.2 Bool.and_eq_true_iff.2)⟩)))⟩)))
end LedgerRules.Safe.X
