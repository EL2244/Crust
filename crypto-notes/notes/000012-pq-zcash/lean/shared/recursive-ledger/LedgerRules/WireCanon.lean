import LedgerRules.WireDelegOrder
import LedgerRules.LivePack
import LedgerRules.BlockSorting
/-! The recursive design in wire order: game canon; its blocks are sorted as the wire asks. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace LedgerRules.ChainCircuits.Variants
open Safe List
open Safe.X (Ext coreX extS)
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {low : W → U} {E : Env W} {mde : Mode}
  {w : World (cS o P Hs low)} {Gh : Ghost (cS o P Hs low)}
variable (o P) in
abbrev dE (y : Ent W) : Doc W := .cons (.w (y.1.m o P)) (dEnt y)
theorem so_pack {lt} {k : Pack W} (h : (Doc.list (k.map (dE o P))).rising lt = true) : (dPackS o P k).sorted lt = true :=
  Bool.and_eq_true_iff.2 ⟨h, so_dl.2 fun _ _ => by simp [dEnt, dBody, dn, Doc.sorted]⟩
theorem so_blk (t : StrictTotal o.lt) {ch} {ks : List (Pack W)} (h : ∀ k ∈ ks, (dPackS o P k).sorted o.lt = true) :
    ((cS o P Hs low).docBlk ((cS o P Hs low).mkBlk ch ks)).sorted o.lt = true :=
  Bool.and_eq_true_iff.2 ⟨rising_sortOn t _ _, so_dl.2 fun k m => h k (mem_sortOn.1 m)⟩
theorem hon_sorted (ev : EnvOk o E) (i : Inv E w Gh) {k} (m : some k ∈ w.packs) (h : k.hon = true) : (dPackS o P k.pack).sorted E.lt = true := by
  cases (i.pack k m).hon h with
  | plan a =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, e, _⟩ := (i.pack k m).made _ a
    obtain ⟨y, e, q⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨_, _, _, _, ek, _⟩ := prove_mem (k := y.1) (st := y.2) e
    rw [← (Prod.mk.inj q).1, ek]; exact so_pack rfl
  | agg _ _ _ e =>
    obtain ⟨y, _, q⟩ := Option.map_eq_some_iff.1 e
    rw [← (Prod.mk.inj q).1, ev.lt]; exact so_pack (rising_sortOn ev.ord _ _)
theorem no_canon (ev : EnvOk o E) (i : Inv E w Gh) : win mde E w .canon = false := win_false fun t n hn => by
  simp only [winAt, Bool.or_eq_false_iff, any_eq_false]
  refine ⟨⟨⟨⟨fun ⟨r, _⟩ _ => ?_, fun a _ => ?_⟩, fun ⟨k, v⟩ m => ?_⟩, fun q _ => ?_⟩, fun e m => ?_⟩
  · have a : ((cS o P Hs low).docPlan r.plan).sorted E.lt = true := so_plan
    have b : ((cS o P Hs low).docSReq ((cS o P Hs low).sreq r.plan r.p)).sorted E.lt = true := so_req
    have c : (Doc.list ((madeAll _ r.plan 0).map (cS o P Hs low).docNote)).sorted E.lt = true := so_dl.2 fun _ _ => so_note
    have d : ((cS o P Hs low).docPart r.part).sorted E.lt = true := rfl
    have e : ∀ f dp, ((cS o P Hs low).job (keys _ E r.p) n.chain r.plan r.sigs f dp).1.sorted E.lt = true := fun _ _ =>
      so_dl.2 fun s _ => by split; exact so_job; rfl
    simp only [a, b, c, d, e, any_cons, any_nil]; simp
  · have a : ∀ k, ((cS o P Hs low).docPK k).sorted E.lt = true := fun _ => so_ws
    have b : ∀ k, ((cS o P Hs low).docPak k).sorted E.lt = true := fun _ => so_ws
    simp [a, b]
  · simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', not_and, Bool.not_eq_false]
    rintro (h | h)
    · have := hon_sorted ev i (pack?_mem (mem_packL.1 m)) h
      exact ⟨this, ev.lt ▸ so_blk ev.ord (forall_mem_singleton.2 (ev.lt ▸ this))⟩
    · obtain ⟨e, me, h⟩ := any_eq_true.1 h
      split at h
      · obtain ⟨_, _, _, q⟩ := (i.evs _ me rfl).2 k (beq_iff_eq.1 h ▸ mem_packL.1 m); cases q
      · cases h
  · have a : ∀ k, ((cS o P Hs low).docAsk k).sorted E.lt = true := fun _ => so_dl.2 fun _ _ => rfl
    simp [a]
  · split
    · obtain ⟨n', ks, a, b, c⟩ := i.evs _ m rfl rfl
      simp only [Bool.and_eq_true, beq_iff_eq, not_and, all_eq_true]
      rintro ⟨rfl, h⟩
      cases hn.symm.trans a
      rw [c, Option.any_some, Bool.not_eq_true', Bool.not_eq_false]
      refine ev.lt ▸ so_blk ev.ord (forall_mem_map.2 fun k mk => ev.lt ▸ ?_)
      obtain ⟨v, mv, e⟩ := ChainCircuits.mapM_mem b k mk
      exact hon_sorted ev i (pack?_mem e) (by simpa [e] using h v mv)
    · exact Bool.false_ne_true
theorem rises_lt (t : StrictTotal o.lt) {α} {k : α → W} {f : α → Doc W} {l : List α} (r : (Doc.list (l.map f)).rising o.lt = true)
    (h : ∀ a ∈ l, ∀ b ∈ l, o.lt (k b) (k a) = true → Doc.cmp o.lt (f a) (f b) = .gt) (n : (l.map k).Nodup) : rises o (l.map k) = true := by
  induction l with
  | nil => rfl
  | cons a s ih => cases s with
    | nil => rfl
    | cons b s =>
      obtain ⟨r1, r2⟩ := Bool.and_eq_true_iff.1 r
      refine Bool.and_eq_true_iff.2 ⟨?_, ih r2 (fun x m y u => h x (.tail _ m) y (.tail _ u)) (nodup_cons.1 n).2⟩
      refine ((t.2.2 (k a) (k b)).resolve_left fun e => (nodup_cons.1 n).1 (e ▸ .head _)).resolve_right fun g => ?_
      rw [h a (.head _) b (.tail _ (.head _)) g] at r1; cases r1
theorem cmp_gt (t : StrictTotal o.lt) {a b : Ent W} (h : o.lt (b.1.m o P) (a.1.m o P) = true) : Doc.cmp o.lt (dE o P a) (dE o P b) = .gt := by
  have : o.lt (a.1.m o P) (b.1.m o P) = false := Bool.eq_false_iff.2 fun g => by have := t.2.1 _ _ _ g h; rw [t.1] at this; cases this
  simp [Doc.cmp, this, h]
/-- canonical documents, distinct ids, no empty stamp: the node's test `sorted` passes -/
theorem sorted_of (t : StrictTotal o.lt) {b : Blk W} (h : ((cS o P Hs low).docBlk b).sorted o.lt = true)
    (n : (b.flatMap (·.ids o P)).Nodup) (e : ∀ k ∈ b, k ≠ []) : b.sorted o P = true := by
  obtain ⟨r, s⟩ := Bool.and_eq_true_iff.1 h
  refine Bool.or_eq_true_iff.2 (.inr (Bool.and_eq_true_iff.2 ⟨all_eq_true.2 fun k m => rises_lt t
    (Bool.and_eq_true_iff.1 (so_dl.1 s k m)).1 (fun _ _ _ _ => cmp_gt t) ((nodup_flatMap.1 n).1 k m), ?_⟩))
  have ne : ∀ k ∈ b, Pack.ids o P k ≠ [] := fun k m g => e k m (map_eq_nil_iff.1 g)
  rw [heads_eq _ (zero o) ne]
  refine rises_lt t r (fun x m y u g => ?_) (by simpa [Function.comp_def] using heads_nodup (l := b.map (Pack.ids o P)) (zero o) n (forall_mem_map.2 ne))
  obtain ⟨x1, x2, rfl⟩ := exists_cons_of_ne_nil (e x m); obtain ⟨y1, y2, rfl⟩ := exists_cons_of_ne_nil (e y u)
  exact congrArg (Ordering.then · _) (cmp_gt t g)
/-- so an honest miner's block of canonical packs passes it -/
theorem mk_sorted (t : StrictTotal o.lt) {ch} {ks : List (Pack W)} (h : ∀ k ∈ ks, (dPackS o P k).sorted o.lt = true)
    (n : (ks.flatMap (·.ids o P)).Nodup) (e : ∀ k ∈ ks, k ≠ []) : Blk.sorted o P ((cS o P Hs low).mkBlk ch ks) = true :=
  sorted_of (Hs := Hs) (low := low) t (so_blk t h) (((mergeSort_perm _ _).flatMap_right _).nodup_iff.2 n) fun k m => e k (mem_sortOn.1 m)
end LedgerRules.ChainCircuits.Variants
