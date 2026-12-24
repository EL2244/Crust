import LedgerRules.WireOrderAgg
import LedgerRules.ProfileGamesLemmas
/-! Game agg for the tower profile and the merging profile: every clause but the size of a merged pack, which shows its parts. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.ChainCircuits.Variants
open Safe List PoolPackProfiles
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {low : W → U} {cap : Option Nat}
def laK : La (lvK (o := o) (P := P) (Hs := Hs) (low := low)) :=
  { embF := id, embO := id, ex := some 0, app := (laS (Hs := Hs) (low := low)).app, claims := (laS (Hs := Hs) (low := low)).claims, via := (laS (Hs := Hs) (low := low)).via
    blks _ _ := (mergeSort_perm _ _).trans (.of_eq (map_id _).symm)
    agg := fun {_ _ ks y} _ h => ⟨_, (congrArg (Option.map _) ((congrArg _ (map_id ks).symm).trans h)).trans (congrArg (fun l => some (_, l))
        ((map_id _).symm.trans (map_congr_left fun s _ => by cases s; rfl; exact congrArg (Step.via _) (map_id _).symm))),
      mergeSort_perm _ _, fun _ m => mem_append_left _ ((map_id _).symm ▸ m), fun _ _ => (by omega : ∀ a b, a ≤ 1 + a + b) _ _, fun _ _ _ => id⟩
    words := ⟨fun _ => Subset.refl _, fun _ => Subset.refl _, fun _ => Subset.refl _, fun _ => Subset.refl _⟩ }
def La.prof {X : Safe.X.Ext o P Hs} {L : Lv X} (M : La L) (cap) : La (L.prof cap) :=
  { embF := M.embF, embO := M.embO, ex := none, app := M.app, via := M.via
    blks l ks := (M.blks l _).trans (.of_eq (map_map ..))
    claims k := M.claims k.1
    words := ⟨fun k => (M.words.1 k.1).trans (subset_append_left _ _), M.words.2⟩
    agg := fun {_ _ ks _} co h => by
      obtain ⟨k, a, b, c, _, d⟩ := M.agg (ks := ks.map Prod.fst) co ((congrArg _ (map_map ..)).trans h)
      refine ⟨_, congrArg (Option.map _) a, b, fun _ m => (mem_append.1 (c m)).elim (mem_append_left _) fun m =>
        let ⟨_, u, v⟩ := mem_flatMap.1 m; let ⟨k, q, e⟩ := mem_map.1 u; mem_append_right _ (mem_flatMap.2 ⟨k, q, show _ ∈ (X.claims k.1).1 from e ▸ v⟩), nofun, fun q z g h => ?_⟩
      refine (dq_prof (o := o) (cap := cap)).2 ⟨d q z (forall_mem_map.2 fun k m => ((dq_prof (o := o) (cap := cap)).1 (g k m)).1) h, fun u m => ?_⟩
      rcases mem_ite_or m with m | m
      · cases mem_singleton.1 m
        refine dq_piece.2 ⟨z, fun x m => ?_, nofun⟩
        obtain ⟨_, m1, rfl⟩ := mem_map.1 (mem_sortOn.1 m)
        obtain ⟨y, m2, rfl⟩ := mem_map.1 ((Perm.of_eq (L.txs k)).subset m1)
        exact q.m (dq_body.1 (dq_pack.1 h y m2).1).1
      · obtain ⟨u, m1, rfl⟩ := mem_map.1 (mem_sortOn.1 m)
        obtain ⟨k, u1, m⟩ := mem_flatMap.1 (mem_filter.1 m1).1
        obtain ⟨q1, q2, q3⟩ := dq_piece.1 (((dq_prof (o := o) (cap := cap)).1 (g k ((mem_ite_or u1).elim (·) mem_of_mem_take))).2 u m)
        exact dq_piece.2 ⟨q1, fun x g => q2 x (mem_filter.1 g).1, fun x g => (mem_append.1 (mem_sortOn.1 g)).elim (q3 x) fun g => q2 x (mem_filter.1 g).1⟩ }
variable {N : Slot o P Hs} {mde : Mode} {E : Env W} {w : World (cP o P Hs low cap)} {Q : W → Prop}
/-- with kept leaves (the games' tables) the tower and merging profiles lose agg on size only -/
theorem no_aggP [Flo P Hs] (law : Law o P Hs) (vp : VirtPub o P) (pl : PubLaw o P Hs) (kp : 2 ≤ Hs.kept) (kn : Knows o E Q) {ms}
    (r : run E (World.start _) ms = some w) (sm : Sized E w) (c : Cx o P (aggAll w (lvK.prof cap) N.sc)) : win mde E w .agg = false :=
  no_agg (laK.prof cap) law pl kp kn (PoolPackProfiles.run_wf kn pl vp c.ok N.toSound r) (run_inv r) (.inl sm) c
end LedgerRules.ChainCircuits.Variants
#print axioms LedgerRules.ChainCircuits.Variants.no_aggP
