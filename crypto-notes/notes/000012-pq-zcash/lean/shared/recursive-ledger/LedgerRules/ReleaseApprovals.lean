import LedgerRules.PublicStepMap
/-! One world: release words name packs; approvals stand on presses. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Criterion
open LedgerRules.ChainCircuits
section
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {low ar} {E : Env W} {w v : World (coreAt o P Hs low ar)} {m e d}
  (h : Cs E w v m e d)
include h
theorem Cs.blk (b : Big .blk d) : ∃ tip bk oks tab n s rs u, Acc w tip bk oks tab n s ∧ Grown w v bk n s ∧ d = .list [.n tip, rs, dBlk bk, .set u] ∧
    ((∃ st, m = .forge tip bk st) ∨ mtag m = 0 ∧ ∃ ks : List (PackRec _), (∀ k ∈ ks, some k ∈ w.packs) ∧ bk = Doc.sortOn o.lt (kP o P) (ks.map (·.pack)) ∧
      rs = .list (ks.map fun k => relW E k.rel)) := by
  cases h with
  | other _ _ _ _ _ n => exact absurd b n.1
  | mine k a g => exact ⟨_, _, _, _, _, _, _, _, a, g, rfl, .inr ⟨rfl, _, mapM_pack k, rfl, rfl⟩⟩
  | forge _ a g => exact ⟨_, _, _, _, _, _, _, _, a, g, rfl, .inl ⟨_, rfl⟩⟩
  | @send _ _ _ r => cases r <;> cases b
  | _ => cases b
theorem Cs.snd (b : Big .snd d) : ∃ k r u, some k ∈ w.packs ∧ v.KC = (ids (o := o) (P := P) k.pack).filter k.oks.contains ++ w.KC ∧
    d = .cons r (.list [.n (if coinsOk (c := coreAt o P Hs low ar) k.oks (List.map (·.1) k.pack) then 1 else 0), relW E k.rel, dPack k.pack, u]) := by
  have : ∀ t l (s : Doc W), ¬ Big .snd (.cons t (.cons (.list l) s)) := fun _ l _ => by cases l <;> exact nofun
  cases h with
  | other _ _ _ _ _ n => exact absurd b n.2
  | send k _ _ g => exact ⟨_, _, _, pack?_mem k, g, rfl⟩
  | offer => cases b
  | forge | fail => cases b
  | _ => exact absurd b (this _ _ _)
theorem Cs.small (b : ¬ Big .blk d) : v.nodes = w.nodes ∧ (¬ Big .snd d → Kc E w v m d) := by
  cases h with
  | other _ a k => exact ⟨a, fun _ => k⟩
  | send _ a => exact ⟨a, fun n => absurd .snd n⟩
  | fail _ _ a k | offer a k => exact ⟨a, fun _ => .same k nofun nofun⟩
  | _ => exact absurd .blk b
theorem Cs.off (t : mtag m = 4 ∨ ∃ i l, e = .offer i l) : ∃ y st l, m = .offer y.pack st ∧ e = .offer w.packs.length l ∧
    v.packs = w.packs ++ [some y] ∧ y.rel = w.t ∧ y.oks = oksIn (c := coreAt o P Hs low ar) y.pack w.KC ∧ d = .cons (relW E w.t) (dPack y.pack) := by
  cases h with
  | other _ _ _ _ _ _ _ n q => rcases t with t | ⟨_, _, rfl⟩; exact absurd t n; cases q
  | offer _ _ a b c => exact ⟨_, _, _, rfl, rfl, a, b, c, rfl⟩
  | _ => rcases t with t | ⟨_, _, t⟩ <;> cases t
theorem Cs.packs : ∃ x, (∀ k, some k ∈ v.packs ↔ some k ∈ w.packs ∨ x = some k) ∧
    ∀ k, x = some k → Fresh w e k ∨ mtag m = 4 ∧ k.rel = w.t ∧ k.oks = oksIn (c := coreAt o P Hs low ar) k.pack w.KC := by
  have same : v.packs = w.packs → ∀ k, some k ∈ v.packs ↔ some k ∈ w.packs ∨ none = some k := fun e => by simp [e]
  have more : ∀ {x}, v.packs = w.packs ++ [x] → ∀ k, some k ∈ v.packs ↔ some k ∈ w.packs ∨ x = some k := fun e => by simp [e, eq_comm]
  cases h with
  | other k _ _ p f => exact p.elim (⟨_, same ·, nofun⟩) (⟨_, more ·, fun y e => .inl (f y e)⟩)
  | send _ _ p | fail _ _ _ _ p => exact ⟨_, same p, nofun⟩
  | mine _ _ g | forge _ _ g => exact ⟨_, same g.2.2, nofun⟩
  | offer _ _ p a b => exact ⟨_, more p, fun _ e => by cases e; exact .inr ⟨rfl, a, b⟩⟩
theorem Cs.verdict {b par ep vs fs ok} (q : e = .block b par ep vs fs false ok) : ∃ tip bk st tab, m = .forge tip bk st ∧
    runSteps E w (some w.K) w.KS w.KF st = some tab ∧ (ok = true ↔ ∃ n s, Acc w tip bk w.KC tab n s) := by
  cases h with
  | other _ _ _ _ _ _ _ _ n => subst q; cases n
  | forge r a => cases q; exact ⟨_, _, _, _, rfl, r, iff_of_true rfl ⟨_, _, a⟩⟩
  | fail r a => cases q; exact ⟨_, _, _, _, rfl, r, iff_of_false nofun fun ⟨n, s, x⟩ => a n s x⟩
  | _ => cases q
theorem Cs.grew {b par ep vs fs hon} (q : e = .block b par ep vs fs hon true) : b < v.nodes.length := by
  cases h with
  | other _ _ _ _ _ _ _ _ n => subst q; cases hon <;> cases n
  | mine _ _ g | forge _ _ g => cases q; obtain ⟨⟨_, g, _⟩, _⟩ := g; simp [g]
  | _ => cases q
theorem Cs.kc_sub : w.KC ⊆ v.KC := by
  cases h with
  | other _ _ k => cases k with | same k => exact k ▸ .refl _ | press _ _ k | plan _ _ k => exact k ▸ List.subset_append_right ..
  | send _ _ _ k => exact k ▸ List.subset_append_right ..
  | mine _ _ g | forge _ _ g => exact g.2.1 ▸ List.subset_append_right ..
  | fail _ _ _ k | offer _ k => exact k ▸ .refl _
theorem Cs.pub {i} (q : pubE E.roles i e = true) : i < v.packs.length ∧ ∀ k, v.pack? i = some k →
    (some k ∈ w.packs ∧ ∀ id ∈ ids (o := o) (P := P) k.pack, id ∈ k.oks → id ∈ v.KC) ∨ k.oks = oksIn (c := coreAt o P Hs low ar) k.pack w.KC ∨ Fresh w e k := by
  have at_ : ∀ {x}, v.packs[i]? = some x → ∀ {Q : _ → Prop}, (∀ k, x = some k → Q k) → i < v.packs.length ∧ ∀ k, v.pack? i = some k → Q k :=
    fun a _ f => ⟨(List.getElem?_eq_some_iff.1 a).1, fun k b => f k (Option.some.inj (a.symm.trans (pack?_iff.1 b)))⟩
  cases h with
  | other _ _ _ _ f _ _ _ _ u => exact at_ (u i q) fun k e => .inr (.inr (f k e))
  | send a _ p k =>
    cases beq_iff_eq.1 (Bool.and_eq_true_iff.1 q).1
    exact at_ (p ▸ pack?_iff.1 a) fun _ e => by
      cases e; exact .inl ⟨pack?_mem a, fun id x y => k ▸ List.mem_append_left _ (List.mem_filter.2 ⟨x, List.contains_iff_mem.2 y⟩)⟩
  | mine a _ g =>
    obtain ⟨k, e⟩ := Option.isSome_iff_exists.1 (mapM_all.2 (congrArg Option.isSome a) i (List.contains_iff_mem.1 q))
    have mk := fm_mapM PackRec.pack a ▸ List.mem_filterMap.2 ⟨i, List.contains_iff_mem.1 q, congrArg (Option.map _) e⟩
    exact at_ (g.2.2 ▸ pack?_iff.1 e) fun _ e' => by
      cases e'; exact .inl ⟨pack?_mem e, fun id x _ => g.2.1 ▸ List.mem_append_left _ (List.map_subset _ (fun _ z => List.mem_flatten.2 ⟨_, List.mem_mergeSort.2 mk, z⟩) x)⟩
  | offer _ _ p _ k => cases beq_iff_eq.1 q; exact at_ (p ▸ List.getElem?_concat_length) fun _ e => by cases e; exact .inr (.inl k)
  | _ => cases q
omit h
theorem plan_coin {G r x} (i : Inv E w G) (a : w.plan? r = some x) (c : x.closed = true) : x.plan.q.hd.coin = x.req.ext.coin ∧
    (x.req.ext.coin % 2 = 0 ∨ coinOwner x.req.ext.coin = x.p) := by
  obtain ⟨b, hb, -, po⟩ := i.plan r x a
  obtain ⟨_, _, _, _, _, p⟩ := (i.born b hb).made
  obtain ⟨_, _, _, j, _⟩ := po.join c
  have cl : ∀ {d : Draft W} {od pl}, d.close o P box low od = some pl → pl.q.hd.coin = d.hd.coin ∧ pl.dr.hd.coin = d.hd.coin := fun e => by
    replace e := bind_some e; obtain ⟨_, -, e⟩ := e
    replace e := bind_some e; obtain ⟨_, -, e⟩ := e
    cases e; exact ⟨rfl, rfl⟩
  rw [po.same.1, po.same.2.2.1]
  refine ⟨?_, (i.born b hb).coin.resolve_left nofun⟩
  obtain ⟨pl, e1, e2⟩ := Option.map_eq_some_iff.1 (ite_some j).2
  obtain ⟨pl0, e0, e3⟩ := Option.map_eq_some_iff.1 p
  obtain ⟨d, e, e4⟩ := Option.bind_eq_some_iff.1 e0
  rw [← e2]; refine (cl e1).1.trans ?_
  rw [← (Prod.mk.inj e3).1]; refine (cl e4).2.trans ?_
  replace e := bind_some e; obtain ⟨_, -, e⟩ := e
  simp only [Option.isSome_none, Bool.false_eq_true, ite_false] at e
  split at e <;> (obtain ⟨_, -, e⟩ := bind_some e; cases e; rfl)
theorem run_nx {I : World (coreAt o P Hs low ar) → Prop} (hs : ∀ w G v m, Inv E w G → I w → (∃ G, Inv E v G) → Le w v → Nx E w v m → I v) :
    ∀ {ms w G}, Inv E w G → I w → run E w ms = some v → I v
  | [], _, _, _, i, h => by cases h; exact i
  | m :: _, w, G, k, i, h => let ⟨u, a, b⟩ := run_cons h; run_nx hs (step_ok k a).inv (hs w G u m k i ⟨_, (step_ok k a).inv⟩ (step_ok k a).le (step_nx k a)) b
theorem coins_iff {oks} {k : Pack W} : coinsOk (c := coreAt o P Hs low ar) oks (k.map (·.1)) = true ↔ ∀ y ∈ k, y.1.coin % 2 = 0 ∨ y.1.m o P ∈ oks := by
  refine List.all_eq_true.trans (List.forall_mem_map.trans ?_)
  simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem]; rfl
theorem coins_in {l} {k : Pack W} : coinsOk (c := coreAt o P Hs low ar) (oksIn (c := coreAt o P Hs low ar) k l) (k.map (·.1)) = coinsOk (c := coreAt o P Hs low ar) l (k.map (·.1)) :=
  Bool.eq_iff_iff.2 (coins_iff.trans (Iff.trans (forall_congr' fun y => imp_congr_right fun m => or_congr_right (mem_oksIn.trans (and_iff_left (List.mem_map_of_mem m)))) coins_iff.symm))
end
variable {P : Par} {two : Bool} {R : Nat} {accts : List Acct} {roles : List Role} {lt : Term → Term → Bool} {w : World (KC P two R lt)}
theorem m_inj (on : ∀ c, P.off c = false) {a b : Hd Term} (e : a.m (symOps lt) P = b.m (symOps lt) P) : a.coin = b.coin ∧ a.till = b.till := by
  simp only [Hd.m, u, uN, on, symOps, val, Term.ofList, Term.h.injEq, Term.cons.injEq, Term.num.injEq, Int.natCast_inj, Bool.false_eq_true, ite_false, limbs] at e
  refine ⟨e.2.2.2.1, UInt64.toNat_inj.1 ?_⟩
  have := e.2.1; have := a.n.toNat_lt; have := b.n.toNat_lt; have := a.vbal.toNat_lt; have := b.vbal.toNat_lt
  have := a.branch.toNat_lt; have := b.branch.toNat_lt; omega
variable (w) in
def Ap (id : Term) : Prop := ∃ b : Hd Term, b.m (symOps lt) P = id ∧
  (b.coin % 2 = 0 ∨ ∃ y ∈ w.presses, (y.1 = coinOwner b.coin ∧ y.2.txid = id) ∧ y.2.ext = ⟨b.coin, b.till.toNat⟩)
theorem plan_appr {G r x id} (i : Inv (symEnv accts roles lt) w G) (a : w.plan? r = some x) (b : x.txid = some id) :
    x.plan.q.hd.m (symOps lt) P = id ∧ Ap w id ∧ (x.plan.q.hd.coin % 2 = 0 ∨ id ∈ approval x) := by
  obtain ⟨_, _, _, po⟩ := i.plan r x a
  obtain ⟨cl, D, pr, e4⟩ := po.press id b
  obtain ⟨_, s, -⟩ := device_some pr.sign
  have s := (Prod.mk.inj (Option.some.inj (ite_some s).2)).1
  obtain ⟨c1, c2⟩ := plan_coin i a cl
  have e5 : x.plan.q.hd.m (symOps lt) P = id := e4 ▸ s ▸ rfl
  exact ⟨e5, ⟨_, e5, c2.imp (c1 ▸ ·) fun o => ⟨_, pr.press, ⟨c1 ▸ o.symm, e4⟩, s ▸ rfl⟩⟩, c2.imp (c1 ▸ ·) fun o => by simp [approval, o, b]⟩
theorem appr_mem {W} {c : Core W} {x : PlanRec c} {id} (q : id ∈ approval x) : x.txid = some id := by
  unfold approval at q; split at q; exact Option.mem_toList.1 q; cases q
theorem dev_id {p s D ss} (e : device (KC P two R lt) (symEnv accts roles lt) p s = some (D, ss)) :
    D.txid = s.hd.m (symOps lt) P ∧ D.ext = ⟨s.hd.coin, s.hd.till.toNat⟩ := by
  obtain ⟨_, s, -⟩ := device_some e; cases (ite_some s).2; exact ⟨rfl, rfl⟩
variable (accts roles w) in
structure One : Prop where
  inv : ∃ G, Inv (symEnv accts roles lt) w G
  len : w.ev.length = w.view.length ∧ w.t = w.view.length + 1
  rel : ∀ k, some k ∈ w.packs → k.rel < w.t ∧ ∀ y, some y ∈ w.packs → y.rel = k.rel → y.pack = k.pack
  blk : 0 < w.nodes.length ∧ ∀ b par ep vs fs hon, .block b par ep vs fs hon true ∈ w.ev → b < w.nodes.length
  kc : ∀ id ∈ w.KC, Ap w id
  ap : ∀ k, some k ∈ w.packs → ∀ id ∈ k.oks, Ap w id
  oks : rigid roles w.ev = true → ∀ k, some k ∈ w.packs → k.oks ⊆ w.KC ∨ coinsOk (c := KC P two R lt) k.oks (List.map (·.1) k.pack) = true ∧
    ∀ id ∈ k.oks, id ∈ ids (o := symOps lt) (P := P) k.pack ∨ id ∈ w.KC
  pub : ∀ i, w.ev.any (pubE roles i) = true → i < w.packs.length ∧ ∀ k, w.pack? i = some k → rigid roles w.ev = true → k.oks ⊆ w.KC
theorem one {ms} (r : run (symEnv accts roles lt) (World.start _) ms = some w) : One accts roles w := by
  refine run_nx (I := One accts roles) ?_ inv_start ⟨⟨_, inv_start⟩, ⟨rfl, rfl⟩, nofun, ⟨Nat.one_pos, nofun⟩, nofun, nofun, fun _ => nofun, nofun⟩ r
  rintro w G v m i h iv le ⟨⟨e, d, e1, e2, cs⟩, t, -, -, -⟩
  have ap : ∀ {id}, Ap w id → Ap v id := fun ⟨b, x, y⟩ => ⟨b, x, y.imp_right fun ⟨z, p, q⟩ => ⟨z, le.presses.subset p, q⟩⟩
  have cm : rigid roles v.ev = true → (∀ hs, (argsE e).mapM w.pack? = some hs → hs.flatMap (·.oks) ⊆ w.KC) ∧ rigid roles w.ev = true := fun c => by
    erw [e1] at c; have c := Bool.and_eq_true_iff.1 c
    refine ⟨fun hs a id q => ?_, c.2⟩
    obtain ⟨k, mk, q⟩ := List.mem_flatMap.1 q; obtain ⟨j, mj, b⟩ := mapM_mem a k mk
    exact (h.pub j (List.all_eq_true.1 c.1 j mj)).2 k b c.2 q
  have sub := cs.kc_sub
  obtain ⟨x, pk, fr⟩ := cs.packs
  have nw : ∀ k, x = some k → k.rel = w.t ∨ ∃ y, some y ∈ w.packs ∧ y.rel = k.rel ∧ y.pack = k.pack := fun k q => (fr k q).elim (·.rel) (.inl ·.2.1)
  have mix : ∀ k y, x = some k → some y ∈ w.packs → y.rel = k.rel → y.pack = k.pack := fun k y a b c =>
    (nw k a).elim (fun q => absurd (c.trans q) (Nat.ne_of_lt (h.rel y b).1)) fun ⟨z, p, q, s⟩ => ((h.rel z p).2 y b (c.trans q.symm)).trans s
  refine ⟨iv, by simp [e1, e2, t, h.len], fun k a => ⟨?_, fun y b c => ?_⟩, ⟨Nat.lt_of_lt_of_le h.blk.1 le.nodes.length_le, fun _ _ _ _ _ _ q => ?_⟩,
    fun id q => ?_, fun k a id q => ap (((pk k).1 a).elim (h.ap k · id q) fun a => ?_), fun c k a => ?_, fun j q => ?_⟩
  · rw [t]; exact Nat.lt_succ_of_le (((pk k).1 a).elim (fun a => Nat.le_of_lt (h.rel k a).1) fun a =>
      (nw k a).elim Nat.le_of_eq fun ⟨y, p, q, _⟩ => q ▸ Nat.le_of_lt (h.rel y p).1)
  · rcases (pk k).1 a with a | a <;> rcases (pk y).1 b with b | b
    · exact (h.rel k a).2 y b c
    · exact (mix y k b a c.symm).symm
    · exact mix k y a b c
    · cases a.symm.trans b; rfl
  · exact (List.mem_cons.1 (e1 ▸ q)).elim (fun q => cs.grew q.symm) fun q => Nat.lt_of_lt_of_le (h.blk.2 _ _ _ _ _ _ q) le.nodes.length_le
  · have old := fun q => ap (h.kc id q)
    by_cases b : Big .blk d
    · obtain ⟨_, _, _, _, _, _, _, _, a, g, _⟩ := cs.blk b
      refine (List.mem_append.1 (g.2.1 ▸ q)).elim (fun q => ap ?_) old
      obtain ⟨y, q', rfl⟩ := List.mem_map.1 q
      have := (Bool.and_eq_true_iff.1 (List.all_eq_true.1 a.2.2.2.2 _ (List.mem_map_of_mem (List.mem_map_of_mem q')))).2
      refine ⟨y.1.toHd, rfl, ?_⟩
      split at this
      · next z => exact .inl (by rw [show y.1.coin = 0 from beq_iff_eq.1 z])
      · simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at this; exact this.2
    by_cases s : Big .snd d
    · obtain ⟨k, _, _, a, g, _⟩ := cs.snd s
      exact (List.mem_append.1 (g ▸ q)).elim (fun q => ap (h.ap k a id (List.contains_iff_mem.1 (List.mem_filter.1 q).2))) old
    cases (cs.small b).2 s with
    | same k => exact old (k ▸ q)
    | plan a _ k => exact (List.mem_append.1 (k ▸ q)).elim (fun q => ap (plan_appr i a (appr_mem q)).2.1) old
    | press a p k =>
      refine (List.mem_append.1 (k ▸ q)).elim (fun q => ?_) old
      split at q
      · next z =>
        cases List.mem_singleton.1 q
        rw [(dev_id a).2] at z; exact ⟨_, (dev_id a).1.symm, .inr ⟨_, p, ⟨(beq_iff_eq.1 z).symm, rfl⟩, (dev_id a).2⟩⟩
      · cases q
  · rcases fr k a with f | ⟨_, _, z⟩
    · obtain ⟨hs, a, f⟩ := f.oks
      have : id ∈ hs.flatMap (·.oks) → Ap w id := fun q => let ⟨y, p, q⟩ := List.mem_flatMap.1 q; h.ap y (mapM_pack a y p) id q
      rcases f with f | ⟨_, _, _, _, p, _, f, _⟩ <;> rw [f] at q
      · exact this (src_sub q)
      · exact (List.mem_append.1 q).elim (fun q => (plan_appr i p (appr_mem q)).2.1) this
    · exact h.kc id (oksIn_sub (z ▸ q :))
  · refine Or.imp (List.Subset.trans · sub) (And.imp_right fun q id z => (q id z).imp_right (sub ·)) (((pk k).1 a).elim (h.oks (cm c).2 k) fun a => ?_)
    rcases fr k a with f | ⟨_, _, z⟩
    · obtain ⟨hs, a, f⟩ := f.oks
      refine f.imp (fun e => by rw [e]; exact src_sub.trans ((cm c).1 hs a)) fun ⟨_, _, x, y, p, b, f1, f2, f3⟩ => ?_
      obtain ⟨id, b⟩ := Option.isSome_iff_exists.1 b
      have := plan_appr i p b
      rw [← f3] at this; rw [f1, f2]
      exact ⟨coins_iff.2 (all_one (this.2.2.imp_right fun o => List.mem_append_left _ (this.1 ▸ o))), fun z q => (List.mem_append.1 q).imp
        (fun q => List.mem_singleton.2 ((Option.some.inj ((appr_mem q).symm.trans b)).trans this.1.symm)) ((cm c).1 hs a ·)⟩
    · exact .inl (by rw [z]; exact oksIn_sub)
  · erw [e1, List.any_cons, Bool.or_eq_true] at q
    rcases q with q | q
    · refine (cs.pub q).imp_right fun f k a c => ?_
      rcases f k a with ⟨a, f⟩ | f | f
      · exact (h.oks (cm c).2 k a).elim (·.trans sub) fun z id q => (z.2 id q).elim (f id · q) (sub ·)
      · rw [f]; exact oksIn_sub.trans sub
      · obtain ⟨hs, a, f | f⟩ := f.oks
        · rw [f]; exact src_sub.trans (((cm c).1 hs a).trans sub)
        · exact nomatch (f.1 _ _).symm.trans q
    · have l := (h.pub j q).1
      refine ⟨Nat.lt_of_lt_of_le l le.packs.length_le, fun k a c => ((h.pub j q).2 k (pack?_iff.2 ?_) (cm c).2).trans sub⟩
      have := List.getElem?_eq_getElem l
      exact this.trans ((pre_get le.packs this).symm.trans (pack?_iff.1 a))
end LedgerRules.Criterion
