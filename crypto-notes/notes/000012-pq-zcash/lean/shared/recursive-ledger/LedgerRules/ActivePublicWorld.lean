import LedgerRules.ReleaseApprovals
import LedgerRules.ActiveSlotNames
import LedgerRules.ActiveWorldTransfer
import LedgerRules.ActiveAdmissibility
/-! One world: release words name packs; approvals stand on presses. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Criterion.ActiveSlot
open LedgerRules.BuiltQuadSlot _root_.QuadSlotNames _root_.QuadSlotNames.LedgerRules.Criterion
variable [Dm]
open LedgerRules.ChainCircuits
variable {P : Par} {two : Bool} {R : Nat} {accts : List Acct} {roles : List Role} {lt : Term → Term → Bool} {w : World (KC P two R lt)}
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
end LedgerRules.Criterion.ActiveSlot
