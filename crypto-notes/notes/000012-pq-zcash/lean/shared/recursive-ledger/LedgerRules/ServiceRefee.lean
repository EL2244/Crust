import LedgerRules.ProfileRefee
import LedgerRules.ServiceCoreKind
/-! Game refee for the node with a service: coreL and the pool form (prof) together. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace LedgerRules.Safe.X.ServiceNode
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.Key
section
open List
variable [SvOrd] {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {em : Bool} {Hs : Hist} {low : W → U} {ar : List (Blk W) → Arch W (Hs.S W)}
def embPS (cap) : Emb ((extL o P em Hs low ar).prof cap) where
  f := .v
  w := .v
  need a m q := (applyK (low := low) (ar := ar) (appV a).2).2 ▸ mem_blk m q
  rel {_ y _} r := by cases y; exact ⟨_, _, rfl, r⟩; cases r; cases r
  doc := id
  prove e m := by obtain ⟨_, e1, rfl⟩ := Option.map_eq_some_iff.1 e; obtain ⟨y, e', rfl⟩ := Option.map_eq_some_iff.1 e1; exact ⟨_, _, _, y, e', m⟩
  serve m := by obtain ⟨_, _, e, _⟩ := mem_store.1 (serve_sub (low := low) (co := fun _ => zero o) m); cases e
  store m := by obtain ⟨_, _, e, _⟩ := mem_store.1 m; cases e
  agg e m := by obtain ⟨_, e1, rfl⟩ := Option.map_eq_some_iff.1 e; obtain ⟨y, e', rfl⟩ := Option.map_eq_some_iff.1 e1; exact agg_via e' m
  post e := by obtain ⟨a, l, rfl⟩ := post_v e; exact ⟨a, l, .head _⟩
end
variable [SvOrd] {lt : Term → Term → Bool} {P : Par} {em : Bool} {Hs : Hist} {low : Term → U} {ar : List (Blk Term) → Arch Term (Hs.S Term)} {cap : Option Nat}
abbrev XS (lt P em Hs low ar cap) := (extL (symOps lt) P em Hs low ar).prof cap
variable {accts : List Acct} {roles : List Role} {w : World (coreX (XS lt P em Hs low ar cap))}
theorem refee_PS {mde} (fa : Faithful (symOps lt) P Hs ar) (hc : mde = .fresh ∨ cap = none) (hP : P.Ok) (hv : P.vt.on = false)
    (nf : ∀ mk j, ∃ t xs, (t = DomainTagNumber.nf ∨ 64 ≤ t) ∧ Hs.Nf (val (symOps lt)) mk j = .h t xs)
    (st : ∀ Q, Closed (symOps lt) Q → ∀ ch, (∀ b ∈ ch, (dl dPack b).Cl Q) → ∀ s ∈ (ar ch).store (symOps lt) P Hs,
      ∃ i l, s = .own (.d i l) .d ∧ ∀ x ∈ l, Q x)
    {ms} (r : run (symEnv accts roles lt) (World.start _) ms = some w) :
    win mde (symEnv accts roles lt) w .refee = false := Bool.eq_false_iff.2 fun g => by
  obtain ⟨fr, t, n, hn, g⟩ := win_at g
  have lx := (likeL (em := em) (low := low) fa).prof cap; have M := embPS (em := em) (o := symOps lt) (P := P) (low := low) (ar := ar) cap
  have i := run_inv r
  simp only [winAt, List.any_eq_true, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at g
  obtain ⟨x, mx, pl, all⟩ := g
  obtain ⟨ls, wc⟩ := i.node t n hn
  -- the block, the body, a plan on its id
  obtain ⟨b, anc, sh, ⟨hd, ft⟩, r0, x0, a0, c0, id0⟩ : ∃ (b : Body Term) (anc : Term), b.short = true ∧
      (x.head = (coreX (XS lt P em Hs low ar cap)).head b ∧ ∀ f, .v f ∈ b.facts (symOps lt) P anc →
        ∃ y, (M.f f, y) ∈ wits w) ∧ ∃ r x0, w.plan? r = some x0 ∧ x0.closed = true ∧ x0.id = some x.head.txid := by
    cases ls with
    | nil => cases wc; cases mx
    | cons l ls =>
      rw [wc.tail.2.2.1] at mx
      obtain ⟨b, mb, rfl⟩ := List.mem_map.1 mx
      obtain ⟨y, my, rfl⟩ := List.mem_map.1 mb
      cases wc with
      | cons _ _ _ ap cv tb _ _ cl _ =>
        have := ((apply_iff hP).1 (lx.apply ap)).2.1 y my _ (.head _)
        refine ⟨y.1, y.2.2, (Bool.and_eq_true_iff.1 this).2, ⟨rfl, fun f mf => ?_⟩, cl.2 _ pl⟩
        obtain ⟨u, _, mu⟩ := cv.look (M.need ap my mf)
        exact ⟨u, (tb _ mu).1⟩
  obtain ⟨b0, _, _, po⟩ := i.plan r0 x0 a0
  obtain ⟨_, D, ss, sg, tx⟩ := po.of_id id0
  obtain ⟨_, _, sg, _⟩ := lx.sign sg
  obtain ⟨ck, q⟩ := LedgerRules.ite_some sg
  cases q
  have eh : x0.plan.q.hd = b.toHd := Cx.hd ⟨nc_sym lt _, numInj_sym lt, hP⟩ (List.subset_append_left _ _)
    (List.subset_append_right _ _) (by have := List.all_eq_true.1 ck _ (.tail _ (.head _)); rwa [hP.on] at this) sh (by rw [hd] at tx; exact tx)
  obtain ⟨b1, mb1, _, m⟩ := i.made a0
  obtain ⟨_, _, d, _, od, p, e1, _, e2, eq, s, _⟩ := made_X m
  obtain ⟨_, _, tm, ne, cz, as⟩ := Key.close_dr e2
  rw [← eq, eh] at as
  have lt1 : b.As.length - 1 < b.As.length := by
    have := List.length_pos_iff.2 ne
    rw [as, List.length_map, eq]; omega
  -- its last cell, and the secret coin z
  obtain ⟨c, mc, ec⟩ := List.mem_map.1 (getD_mem (zero (symOps lt)) as lt1)
  obtain ⟨j, ez⟩ := cz c (eq ▸ mc)
  have hz := ez.trans (show co3 _ d od _ = _ by unfold co3; rw [(Key.draft_ck e1).2.1])
  have same : ∀ {d' od' k}, co3 (symOps lt) d' od' k = c.z → co3 (symOps lt) d' od' 2 = x0.plan.tmp := fun e => by
    have := H_inj lt (e.trans ez)
    simp only [List.cons.injEq] at this
    rw [s c0]; refine Eq.trans ?_ tm.symm
    unfold co3; rw [this.2.1, this.1]
  have op : Open (symOps lt) P Hs (PoolProfiles.Fee b1.τ c.z) :=
    ⟨fun _ _ t => PoolProfiles.fee_tag hz t.2, fun _ _ => PoolProfiles.fee_co fun e => (by cases e.trans hz), fun _ _ q => ⟨nofun, nofun,
      fun e => (by cases e.trans hz), fun _ e => by cases e; exact q.2.2.1 rfl⟩, (PoolProfiles.fee_closed (lt := lt) hz).num,
      fun mk j => (by obtain ⟨t, _, u, e⟩ := nf mk j; exact e ▸ PoolProfiles.fee_tag hz (by simp only [DomainTagNumber.nf, DomainTagNumber.ck, DomainTagNumber.co, DomainTagNumber.al] at *; omega)),
      fun on => nomatch hv.symm.trans on⟩
  have kn := fun K x (h : ∀ k ∈ K, PoolProfiles.Fee b1.τ c.z k) => (PoolProfiles.fee_known hz h x).1
  have sl := SealTimes.run_sealed (c := coreX (XS lt P em Hs low ar cap)) (PoolProfiles.sealP (E := symEnv accts roles lt) (c := coreL _ P em Hs low ar) (fun _ => op.hash) (fun t => PoolProfiles.fee_atom (x := .coin (3 * t) 63) hz (fun e => by injection e; omega) nofun) cap <| sealL op hv <| op.seal (E := symEnv accts roles lt) (low := low) (t0 := x0.plan.tmp) hv kn
    (fun _ _ => PoolProfiles.fee_atom hz (fun e => by injection e; omega) nofun) (fun _ => PoolProfiles.fee_atom hz (fun e => by injection e; omega) nofun)
    (fun _ _ _ => PoolProfiles.fee_tag hz (by decide)) (fun _ _ => PoolProfiles.fee_co fun e => by
      have := H_inj lt (e.trans ez)
      simp only [List.cons.injEq] at this
      have := congrArg UInt64.toNat ((numInj_sym lt).n this.2.2.1)
      simp only [UInt64.toNat_ofNat'] at this; omega)
    (fun _ _ _ t => PoolProfiles.fee_co fun e => t (same e)) (st _ (PoolProfiles.fee_closed hz))) r (fun t k cs => PoolProfiles.fee_atom hz (fun e => by
      obtain ⟨y, my, q⟩ := (i.born b1 mb1).tape.2
      have tp := List.any_eq_false.1 ((fair_read (show fair0 mde w = true from fr)).2 (hc.resolve_right cs)).1 y my
      have z : b1.tape = 0 := by rw [← q]; cases y <;> first | rfl | simpa [Ev.tape] using tp
      have := k b1 mb1
      injection e with e; simp only [Birth.τ, z, ite_true] at e; omega) nofun) (fun _ _ => PoolProfiles.fee_atom hz nofun nofun)
    fun y _ u a c o e => nomatch o.symm.trans (all (u, y.r) (mem_plansOf.2 ⟨a, (tmp_X hP i a a0 c c0 e).trans id0⟩)).1.2
  -- the proof of the last cell
  obtain ⟨y, my⟩ := ft (b.vpub (symOps lt) P anc (b.As.length - 1)) (List.mem_flatMap.2 ⟨_, List.mem_range.2 lt1, by simp [hP.on]⟩)
  obtain ⟨_, rr, _⟩ := i.good _ my
  obtain ⟨ls, v, rfl, rq⟩ := M.rel rr
  · obtain ⟨a, _, rr⟩ := Option.bind_eq_some_iff.1 rq
    have vo := (V_ok hP.on (Bool.and_eq_true_iff.1 (LedgerRules.ite_some rr).1).2).2.cell
    rcases from_X M sl.K kn (i.orig _ my) _ _ _ rfl with q | ⟨r', u, fee, e, b', a', k, p1, p2, p3, p4, p5, p6, p7, p8⟩
    · exact q.2.2.2 _ (List.head_eq_of_cons_eq (H_inj lt (List.head_eq_of_cons_eq (H_inj lt (vo.symm.trans ec.symm)))))
    obtain ⟨_, p2⟩ := Option.isSome_iff_exists.1 p2
    have cu := i.closed p1 (i.id_of p1 p2)
    obtain ⟨_, _, _, m'⟩ := i.made p1
    obtain ⟨_, _, d', _, od', p', _, _, e2', eq', s', _⟩ := made_X m'
    obtain ⟨_, _, tm', _, cz', as'⟩ := Key.close_dr e2'
    rw [← eq', ← p6] at as'
    have l1 : (b.As.length - 1 + 1 == b.As.length) = true := by simp only [beq_iff_eq]; omega
    have l2 : (k + 1 == b'.As.length) = true := (congrArg VPub.last p8).symm.trans l1
    have fe := congrArg VPub.fee p8
    simp only [Body.vpub, l1, l2, ite_true, p7] at fe
    obtain ⟨c', mc', ec'⟩ := List.mem_map.1 (getD_mem (k := k) (zero (symOps lt)) as' (by simp only [beq_iff_eq] at l2; omega))
    obtain ⟨_, ez'⟩ := cz' c' (eq' ▸ mc')
    have : u.plan.tmp = x0.plan.tmp := by
      rw [s' cu]; exact tm'.trans (same (ez'.symm.trans (cell_z (ec'.trans ((congrArg VPub.A p8).symm.trans ec.symm)))))
    have := (all (u, r') (mem_plansOf.2 ⟨p1, (tmp_X hP i p1 a0 cu c0 this).trans id0⟩)).2 e p3
    have f : fee = x.head.fee := by
      rw [hd]; show fee = b.fee.toNat
      rw [fe, UInt64.toNat_ofNat', Nat.mod_eq_of_lt p5]
    cases e <;> cases p4
    simp [f] at this

end LedgerRules.Safe.X.ServiceNode
