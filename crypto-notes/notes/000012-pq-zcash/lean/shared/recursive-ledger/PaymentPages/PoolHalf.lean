import PaymentPages.PressLines
import PaymentPages.PoolChainRead
import Mathlib.Tactic.Choose
/-! LawL.page, the pool's half. -/
namespace LedgerRules.HushGames.OnceLinks
open List LedgerRules.ChainCircuits LedgerRules.ChainCircuits.TransparentLane LedgerRules.Safe LedgerRules.ChainCircuits.DevicePress LedgerRules.ChainCircuits.DefaultFormat
variable {S : Setup} {k : Key}
theorem perm_inj {α β} [DecidableEq α] [DecidableEq β] {f : α → β} {l m : List α} (s : ∀ a ∈ l, a ∈ m) (i : ∀ a ∈ m, ∀ b ∈ m, f a = f b → a = b) (p : l.map f ~ m.map f) : l ~ m :=
  perm_iff_count.2 fun a => by
    by_cases h : a ∈ m
    · have t {u : List α} (s : ∀ a ∈ u, a ∈ m) : u.count a = (u.map f).count (f a) := by
        rw [count, count, countP_map]; exact countP_congr fun x q => by simp only [Function.comp, beq_iff_eq]; exact ⟨congrArg f, i _ (s x q) _ h⟩
      rw [t s, t fun _ => id, p.count_eq]
    · rw [count_eq_zero.2 h, count_eq_zero.2 fun q => h (s a q)]
theorem subperm_fm' {α β} (f : α → β) {l m : List α} (h : l <+~ m) : l.map f <+~ m.map f := let ⟨_, p, s⟩ := h; ⟨_, p.map f, s.map f⟩
theorem sum_le {l m : List (Note W4)} (h : l <+~ m) : ChainCircuits.sumV l ≤ ChainCircuits.sumV m := by
  have := sum_le_of (subperm_fm' (fun n => (n.pk, n.v.toNat)) h); simp only [sumV_nat, map_map, Function.comp_def] at this ⊢; omega
theorem sum_nz : ∀ l : List (Note W4), ChainCircuits.sumV (l.filter (·.v != 0)) = ChainCircuits.sumV l
  | [] => rfl
  | n :: l => by have := sum_nz l; by_cases h : n.v = 0 <;> simp_all [ChainCircuits.sumV]
/-- no bundle: nothing of the pool moves -/
theorem pool_none {c b own strs} {y : Tx × Box (net S)} (e : y.1.body = none) : Half S k own strs (y.2.map (·.1)) (goneP S k c b y) (madeP S k c b y.1) [] 0 0 := by
  have a : madeP S k c b y.1 = [] := by simp [madeP, made, notes, Tx.rows, ded, e]
  have g : goneP S k c b y = [] := filter_eq_nil_iff.2 fun i m z => by have := (mem_filter.1 m).2; simp [hit, e, beq_iff_eq.1 z] at this
  rw [a, g]; exact ⟨rfl, fun _ => ⟨Int.le_refl 0, Nat.le_refl 0⟩⟩
theorem pool_half {Sg D D2 BL Sh b c R strs bd} {ρ : Rel R} {y : Tx × Box (net S)} (G : Ground S Sg D D2 BL Sh (b :: c)) (la : Lawful S.o S.T) (mi : Mints S k (b :: c))
    (my : y ∈ walk (N := net S) k 0 c b) (eb : y.1.body = some bd) (ok : ρ.Ok G.F S.T S.b0.d) (tx : ρ.F.q.hd.m S.o S.b0.par = bd.m S.o S.b0.par)
    (kc : chainC S k G.F (b :: c) ++ relC1 S G.F ρ bd ⊆ D) (vw : ρ.M.src = k.au → ρ.c.view S.o ρ.sd = k.vr)
    (few : ρ.r.2.countP (fun | .pg (.own ..) => true | _ => false) ≤ 2)
    (hw : ∀ s ∈ strs, owns S k s = true → ∀ t ∈ ρ.M.pay, fpOf S s = t.1 → ∃ m ∈ ρ.who, m.au = k.au ∧ m.vr = k.vr ∧ (m.pg S.o S.b0.par).1 = t.1)
    (cov : ∀ i ∈ madeP S k c b y.1, i.to ∈ ρ.M.pay.map toP → strs.any fun s => fpOf S s == i.to.1 && owns S k s)
    (nb : ∀ m ∈ ρ.who, ∀ (p : Nat), ∀ g ∈ bd.pairs[p]?, ¬ ρ.Y.Bad S.o (ρ.Y.s.key S.o m.vr 0 0) m.j (ρ.Y.s.key S.o (ρ.c.view S.o ρ.sd) 1 0) (m.pg S.o S.b0.par).1 g.1 p bd.toHd)
    (hx : ∀ e ∈ y.2, e.1.kind ≠ 0 → ∀ i ∈ madeP S k c b y.1, e.1.id ≠ i.id) :
    Half S k (ρ.M.src = k.au) strs (y.2.map (·.1)) (goneP S k c b y) (madeP S k c b y.1) (ρ.M.pay.map toP) (ρ.M.cap + ρ.M.out) 2 ∧ ρ.F.q.hd = bd.toHd ∧ toInt bd.vbal = ρ.M.out ∧
      (bd.till = 0 ∨ c.length ≤ bd.till.toNat) ∧ (∀ x ∈ ρ.F.q.cells, c.length ≤ S.Hs.exp x.x1.toNat) ∧ HushGames.sumV (N := net S) (goneP S k c b y) ≤ ChainCircuits.sumV (ρ.F.q.acts true) := by
  have kc := append_subset.1 kc; have k2 := kc.2; replace kc := kc.1
  simp only [relC1, append_subset] at k2
  have cx0 := G.cx; have on := cx0.ok.on; have c' := Fam.cx (F := G.F) cx0 ρ.t
  obtain ⟨mx, l, s1, s2⟩ := box_sub my
  have mb : bd ∈ bodies S b := (txs_bodies b).subset (mem_flatMap.2 ⟨_, mx, Option.mem_toList.2 eb⟩)
  obtain ⟨hb, nd⟩ := G.body (.head _) mb
  have rn : Ran S.o S.b0.par D (ρ.c.avk S.o S.b0.d ρ.sd, ρ.F.q) := by
    obtain ⟨⟨_, _, _, _, s, e⟩, -⟩ := press_run (Q := G.F.p ρ.t) on (pressL_inv _ _ _ _ _ (c'.ok.on _) (DefaultFormat.press_inv ok.facts.2).1).1
    have := cx0.ran (N := G.F.N ρ.t) c' s (e ▸ k2.1.1.1); rwa [e] at this
  have ag := ((G.w.words (Hn := []) nofun (forall_mem_singleton.2 rn) (Nat.lt_succ_self _)).tile _ hb _ (.head _) tx).1
  obtain ⟨fw, cd⟩ := few_of (N' := G.F.N ρ.t) c' la ok (append_subset.2 k2.1.1) (Nat.le_trans (Nat.le_of_eq (countP_congr fun x _ => by rcases x with (_ | _ | _ | _) | _ <;> rfl)) few)
  have did : ρ.Did S.o S.b0.par S.b0.d (fun au vr g => g ∈ ρ.Y.scan S.o S.b0.par au vr bd) bd := by
    obtain ⟨nc2, c0, Z, zb, H, _⟩ := G.w
    obtain ⟨z, mz, rfl⟩ := mem_map.1 (zb ▸ hb)
    refine did_of (N' := G.F.N ρ.t) c0 c' (Fam.cx (F := G.F) c0 z.t) la ok (H.body z mz).1 ag ?_ (append_subset.2 k2.1.1) k2.1.2 fun _ _ _ => id
    obtain ⟨B, mb, br, p, _⟩ := pressK_F ok.facts.1
    obtain ⟨_, _, dp, _⟩ := pressF_inv (Table.dev_on B mb) p; rw [dp, ok.dev B mb br]; exact tx
  have ap := outs_apart did nd
  obtain ⟨⟨-, hd, -, -, vb, cap, -, -, -, z0, -⟩, chg, pay, rest, ec, cc, po, -, hr, pm, hp, sm⟩ := did
  have an := (all_nodup G la mi kc).sublist (s2.map _); rw [map_append] at an
  obtain ⟨l', s3, e3⟩ := sublist_map_iff.1 ((filter_sublist.filter _).trans s1 : goneP S k c b y <+ _)
  replace e3 : goneP S k c b y = l'.map (item S) := e3
  have a2 := sum_le (subperm_of_subset (l₁ := l'.map (·.nt)) (l₂ := ρ.F.q.acts true) (.of_map (·.cm S.o) (by rw [map_map]; exact (nodup_append.1 an).1.sublist (s3.map _))) (forall_mem_map.2 fun g m => by
    have t := (mem_filter.1 (mem_filter.1 (show item S g ∈ goneP S k c b y from e3 ▸ mem_map_of_mem m)).1).2
    simp only [hit, item, bne_self_eq_false, Bool.false_eq_true, ite_false, eb, Option.any_some, any_eq_true, Bool.and_eq_true, beq_iff_eq] at t
    obtain ⟨a, ma, u, mu, g', m', e, t⟩ := t
    obtain ⟨r, sr⟩ := mem_suf ma
    have m0 := allN_suf sr (mem_append_right _ (mem_flatMap.2 ⟨u, mu, (G.blk a r sr).1 ▸ ded_sub_P.subset m'⟩))
    rw [← cx0.note (row_id kc m0).1 (row_id kc (s2.subset (mem_append_left _ (s3.subset m)))).1 e]
    exact (nf_spent G la mi kc m0 (.head _) mb t).2 _ rn tx z0))
  refine ⟨?_, hd, vb, and_assoc.1 ⟨?_, by rw [e3]; simpa only [HushGames.sumV, ChainCircuits.sumV, map_map, Function.comp_def, item] using a2⟩⟩; swap
  · obtain _ | ⟨c0, a⟩ := G.cs
    obtain ⟨u, mu, rfl⟩ := mem_map.1 ((G.blk b c (suffix_refl _)).2.2 _ rfl ▸ mb)
    have bo := c0.body G.F.sch_ok a u mu; rw [length_map, chOf_len_P] at bo
    exact ⟨bo.expiry, fun x m => Nat.le_trans bo.age ((G.F.N 0).toSound.mono (UInt64.le_iff_toNat_le.1 (ag.win x m)))⟩
  generalize eL : poolN S k c.length y.1 = L
  have sL : L <+ notes0 S k c.length y.1 := eL ▸ notes_split.1 ▸ sublist_append_left ..
  have fr := fun g (m : g ∈ L) => fresh G la mi kc my g (sL.subset m)
  have mL {g} : g ∈ L ↔ (∃ V ∈ DefaultFormat.all S.T.tab, g ∈ V.scan S.o S.b0.par k.au k.vr bd) ∧ g.nt.v ≠ 0 := by rw [← eL, mem_poolN G, eb]; simp only [Option.mem_some, exists_eq_left']
  have e1 : madeP S k c b y.1 = L.map (item S) := by
    rw [madeP, made, (notes_eq G la mi kc my).2.2, eL, filter_eq_self.2 fun g m => by rw [(fr g m).1]; rfl]; exact append_nil _
  rw [e1] at cov hx ⊢
  have nL := (nodup_append.1 an).2.1.sublist (sL.map _)
  have aL := fun g (m : g ∈ L) => s2.subset (mem_append_right _ (sL.subset m))
  haveI : Nonempty (Got W4) := ⟨chg⟩
  choose! f f1 f2 f3 f4 f5 f6 using hp
  have pg : (pay.map f).map (fun g => (g.fp, g.nt.v, g.text)) ~ ρ.M.pay := perm_inj (forall_mem_map.2 (forall_mem_map.2 f5)) (fun a ma a' ma' e => by
      simp only [DevicePress.hx, Prod.mk.injEq] at e
      exact Prod.ext e.1 (Prod.ext e.2.1 (cx0.nc.args (k2.1.2 (mem_flatMap.2 ⟨_, mem_append_left _ (mem_map_of_mem ma), .head _⟩)) (k2.1.2 (mem_flatMap.2 ⟨_, mem_append_left _ (mem_map_of_mem ma'), .head _⟩)) e.2.2).2))
    (.trans (.of_eq (by rw [map_map, map_map]; exact map_congr_left fun u m => by simp [DevicePress.hx, f2 u m, f3 u m, f4 u m])) pm)
  have en : (pay.map f).map (·.nt) = pay.map (·.1) := by rw [map_map]; exact map_congr_left f2
  rw [← en] at po
  have hs : ∀ g ∈ pay.map f, g ∈ ρ.Y.s.sent S.o S.b0.par (ρ.c.view S.o ρ.sd) bd ∧ ∀ m ∈ ρ.who, (m.pg S.o S.b0.par).1 = g.fp → g ∈ ρ.Y.scan S.o S.b0.par m.au m.vr bd :=
    forall_mem_map.2 fun u m => ⟨f1 u m, fun w mw e => (f6 u m w mw e).2.resolve_right fun ⟨p, a, t⟩ => nb w mw p _ a (by rw [e, f3 u m]; exact t)⟩
  generalize pay.map f = Gs at pg po hs
  have it : ∀ g ∈ Gs, (item S g).to = toP (g.fp, g.nt.v, g.text) := fun g m => by
    rw [item, if_pos (pay_pub (N' := G.F.N ρ.t) cx0 c' la ok (append_subset.2 k2.1.1) k2.2 (hs g m).1 (pg.subset (mem_map_of_mem m)))]; rfl
  unfold Half; dsimp only
  rw [(filter_eq_self (l := L.map (item S)) (p := fun i => (y.2.map (·.1)).all (·.id != i.id))).2 fun i m => all_eq_true.2 (forall_mem_map.2 fun e me => bne_iff_ne.2 (if z : e.1.kind = 0 then
    (by obtain ⟨g, q, rfl⟩ := mem_map.1 m; exact (fr g q).2 e me z) else hx e me z i m))]
  generalize eq : (fun t : To W4 => t.2.1 != 0 && strs.any fun s => fpOf S s == t.1 && owns S k s) = q
  have pd : (ρ.M.pay.map toP).filter q ~ (Gs.filter fun g => q (item S g).to).map fun g => (item S g).to := by
    refine ((pg.symm.map toP).filter q).trans (.of_eq ?_); rw [map_map, show Gs.map (toP ∘ _) = Gs.map fun g => (item S g).to from (map_congr_left it).symm, filter_map]; rfl
  have v0 {v : U} : v.toNat ≠ 0 ↔ v ≠ 0 := not_congr ⟨fun h => UInt64.toNat_inj.1 h, fun h => h ▸ rfl⟩
  have dL : (Gs.filter fun g => q (item S g).to) ⊆ L := fun g m => by
    subst eq; obtain ⟨m, t⟩ := mem_filter.1 m
    simp only [Bool.and_eq_true, any_eq_true, beq_iff_eq, bne_iff_ne] at t
    obtain ⟨t, s, ms, e, w⟩ := t
    obtain ⟨u, mu, a1, a2, a3⟩ := hw s ms w _ (pg.subset (mem_map_of_mem m)) e
    exact mL.2 ⟨⟨_, ok.mem, a1 ▸ a2 ▸ (hs g m).2 u mu a3⟩, v0.1 t⟩
  have no : ((chg.nt :: (Gs.map (·.nt) ++ rest)).map (·.cm S.o)).Nodup := (((po.map _).cons _).nodup_iff).2 (by rw [ec] at ap; exact ap)
  have nn := no.of_map
  refine ⟨all_eq_true.2 fun x _ => decide_eq_true ?_, fun own => ⟨?_, ?_⟩⟩
  · rw [pd.count_eq, map_map]
    exact (subperm_fm' _ (subperm_of_subset (((nodup_append.1 (nodup_cons.1 nn).2).1.of_map).filter _) dL)).count_le x
  · rw [own, vw own] at cc hr
    have a1 := sum_le (subperm_of_subset (l₂ := L.map (·.nt)) ((nn.sublist ((((filter_sublist (p := fun g => q (item S g).to)).map _).append_right rest).cons_cons _)).filter (·.v != 0)) fun n m => by
      obtain ⟨m, t⟩ := mem_filter.1 m; have t := bne_iff_ne.1 t
      rcases mem_cons.1 m with rfl | u; · exact mem_map_of_mem (mL.2 ⟨⟨_, ok.mem, cc⟩, t⟩)
      refine (mem_append.1 u).elim (map_subset _ dL ·) fun u => ?_
      obtain ⟨g, rfl, w⟩ := (hr n u).resolve_right (t ·.1); exact mem_map_of_mem (mL.2 ⟨⟨_, ok.mem, w⟩, t⟩))
    rw [sum_nz] at a1
    rw [e3, psum (pd.map _)]
    simp only [HushGames.sumV, ChainCircuits.sumV, map_map, map_cons, map_append, sum_cons, sum_append, Function.comp_def, item, toP] at a1 a2 sm ⊢
    omega
  · have a1 := (subperm_of_subset (l₂ := bd.cmF :: ((Gs.filter fun g => q (item S g).to).map (·.nt) ++ rest.filter (·.v != 0)).map (·.cm S.o)) nL (forall_mem_map.2 fun g m => by
      obtain ⟨⟨V, mv, h⟩, t⟩ := mL.1 m; obtain ⟨_, w⟩ := G.w
      refine mem_cons.2 ((w.outs hb rn tx z0 cd (row_id kc (aL g m)).1 (Vs.scan_sound on h).2).symm.imp_right fun u => mem_map_of_mem (mem_append.2
        ((mem_append.1 (po.symm.subset u)).imp (fun u => ?_) (mem_filter.2 ⟨·, bne_iff_ne.2 t⟩))))
      obtain ⟨g', m', e⟩ := mem_map.1 u
      have kv := append_subset.1 fun _ z => kc (mem_append_right _ (mem_flatMap.2 ⟨bd, mem_flatMap.2 ⟨b, .head _, mb⟩, mem_flatMap.2 ⟨V, mv, z⟩⟩))
      rw [Vs.mem_scan, ← or_assoc] at h
      obtain rfl : g = g' := h.elim (fun h => (PD.once on cx0.nc cx0.num kv.1 k2.2 (h.imp_right (·.1)) (.inr (hs g' m').1) (by rw [e])).1)
        fun h => (change_apart cx0 nd kv.2 k2.2 h (.inr (hs g' m').1) (by rw [e])).elim
      exact mem_map_of_mem (mem_filter.2 ⟨m', eq ▸ Bool.and_eq_true_iff.2 ⟨bne_iff_ne.2 (v0.2 t), cov _ (mem_map_of_mem m) (it _ m' ▸ mem_map_of_mem (f := toP) (pg.subset (mem_map_of_mem m')))⟩⟩))).length_le
    rw [← po.countP_eq, ← pg.countP_eq, countP_append, countP_map, countP_map, countP_eq_length_filter (l := rest)] at fw
    have := countP_le_length (p := fun e : Item W4 => e.to.2.1 != 0 && e.kind == 0) (l := L.map (item S))
    simp only [pd.length_eq, length_map, length_cons, length_append, Function.comp_def] at a1 this fw ⊢
    omega
end LedgerRules.HushGames.OnceLinks
#print axioms LedgerRules.HushGames.OnceLinks.pool_none
#print axioms LedgerRules.HushGames.OnceLinks.pool_half
