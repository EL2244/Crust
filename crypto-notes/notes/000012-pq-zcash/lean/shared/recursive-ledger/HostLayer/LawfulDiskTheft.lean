import HostLayer.NodeWithoutParts
import LedgerRules.ViewAggGame
import LedgerRules.NodeOrderWithEnds
/-! Any lawful disk, stolen disks too, any slot with its laws, free terms: the node with parts and without. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.ChainCircuits.Variants.PartlessAgg
open Safe List
open PoolPackProfiles (Up up_sortOn)
open Safe.X (extV appV appV')
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {N : Slot o P Hs} {mde : Mode} {E : Env W} {Q : W → Prop} {em : Bool} {low : W → U}
theorem no_aggTheft [Flo P Hs] {w : World (RecursiveViewGames.cV o P em Hs low)} (ev : EnvOk o E) (law : Law o P Hs) (pl : PubLaw o P Hs) (kp : 2 ≤ Hs.kept)
    (kn : Knows o E Q) {G} (i : Inv E w G) (cl : Clean Q w) (c : Cx o P (aggAll w lvV N.sc)) :
    win mde E w .agg = false :=
  (agg_eq mde E w).trans <| no_agg (laV ev.ord) law pl kp kn cl i (fun k _ _ m h a => ⟨by
    cases (i.pack k m).hon h with
    | plan a =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, e, _⟩ := (i.pack _ m).made _ a
      obtain ⟨y, e, q⟩ := Option.map_eq_some_iff.1 e
      obtain ⟨_, _, _, _, ek, _⟩ := prove_mem (k := y.1) (st := y.2) e
      show Up _ _ k.pack
      rw [← (Prod.mk.inj q).1]; exact ek ▸ pairwise_singleton ..
    | agg _ _ _ e =>
      obtain ⟨y, _, q⟩ := Option.map_eq_some_iff.1 e
      show Up _ _ k.pack
      rw [← (Prod.mk.inj q).1]; exact up_sortOn ev.ord _ _, fun e z => by
    have p := (congrArg (Blk.pass o P em) ((RecursiveViewGames.mk_one (low := low) (em := em) (Hs := Hs) [] k.pack).trans (congrArg ([·]) z))).symm.trans (appV (low := low) (ar := arch o P Hs) a).1
    subst e; cases (Bool.and_eq_true_iff.1 p).2⟩) (fun _ => Meet.thin kn fun _ => ⟨rfl, Nat.le_add_left _ _⟩) c
end LedgerRules.ChainCircuits.Variants.PartlessAgg
namespace LedgerRules.HostCore
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.Criterion List
variable {P : Par} {Hs : Hist} [Flo P Hs] {em : Bool} {cap : Option Nat} {mde : Mode} {lt a r} (t : StrictTotal lt) (hP : P.Ok) (pv : P.Live)
  (op : ∀ lt p, Key.Open (symOps lt) P Hs (Key.Pub p)) (kp : 2 ≤ Hs.kept)
  (ow : ∃ law : Law (symOps lt) P Hs, (∀ ok, Decl law ok) ∧ DeclP law ∧ PubLaw (symOps lt) P Hs)
include t hP pv op ow
theorem theft_parts {Y : Cached (node P Hs em cap Term (symOps lt))} {priv I} (L : Y.Law priv I) {g} (h : g ∉ [Game.delegAll, .order, .syncList, .refee, .agg])
    (sy : g = .sync → SyncLaw (symOps lt) P Hs) {ms w} (e : run (symEnv a r lt) (World.start Y.core) ms = some w) : win mde (symEnv a r lt) w g = false := by
  obtain ⟨law, dl, dp, pl⟩ := ow
  have ev := envOk_sym (accts := a) (roles := r) t; have vp : VirtPub (symOps lt) P := virtPub_empty pv.vt
  by_cases s : g = .stateless
  · exact s ▸ stateless_N L e knows_sym pl vp hP law.toSound
  obtain ⟨k, Z, G, q⟩ := run_rch (X := []) L Ok.start rch_start e
  refine Bool.eq_false_iff.2 fun z => Bool.eq_false_iff.1 ?_ (win_to L (sim L) k (cover_N em cap) q.inv g s z)
  let N : Slot (symOps lt) P Hs := .plain law.toSound (by rw [pv.vt]; rfl)
  have cl := q.clean _ (Variants.PrivateDiskNode.dutyN knows_sym pl vp hP law.toSound) fun p _ => knows_sym.atom.1 p
  have : g ∈ .graft :: integrity ∨ g ∈ Variants.eleven ∨ g = .key ∨ g = .prune ∨ g = .canon ∨ g = .deleg ∨ g = .sync ∨ g = .agg := by revert h; cases g <;> decide
  rcases this with u | u | rfl | rfl | rfl | rfl | rfl | rfl
  · exact X.no_win (X := Nd.kind P Hs em cap _ _) (N := N) Nd.like ⟨nc_sym lt _, ev.num, hP⟩ (Subset.refl _) q.inv ev mde g u
  · exact Variants.live_likeT (N := N) (Variants.lvV.prof cap) law (dl _) pv.n pv.win ev idxInj_sym ⟨nc_sym lt _, ev.num, hP⟩ q u (fun _ => Variants.tmp_sym _ hP q.inv) (Subset.refl _)
  · exact X.key_XT (Y := Nd.kind P Hs em cap) op (fun _ _ _ h D => X.dutyP (X.dutyV h.z (X.dutyS h D)) (fun _ => h.hash) _) mde q
  · exact Variants.PrivateDiskNode.no_prune (Variants.lvV.prof cap) hP law dp q.inv fun y m x mx K mk => knows_sym.mem K x mk ((cl.packs y m).1 x (mem_append_left _ mx))
  · exact Variants.PrivateDiskNode.no_canon ev q.inv
  · exact Variants.PrivateDiskNode.no_deleg knows_sym pl vp hP law.toSound q.inv cl
  · exact Variants.PrivateDiskNode.no_sync (N := N) (Variants.lvV.prof cap) knows_sym pl (sy rfl) ev law (dl _) vp pv.dI pv.n pv.win ⟨nc_sym lt _, ev.num, hP⟩ q.inv cl (Subset.refl _)
  · exact absurd (by decide) h
include kp
theorem theft_bare {Y : Cached (DV P Hs em Term (symOps lt))} {priv I} (L : Y.Law priv I) {g} (h : g ∉ [Game.delegAll, .order, .syncList, .refee])
    (sy : g = .sync → SyncLaw (symOps lt) P Hs) {ms w} (e : run (symEnv a r lt) (World.start Y.core) ms = some w) : win mde (symEnv a r lt) w g = false := by
  obtain ⟨law, dl, dp, pl⟩ := ow
  have ev := envOk_sym (accts := a) (roles := r) t; have vp : VirtPub (symOps lt) P := virtPub_empty pv.vt
  by_cases s : g = .stateless
  · exact s ▸ stateless_V L e knows_sym pl vp hP law.toSound
  obtain ⟨k, Z, G, q⟩ := run_rch (X := []) L Ok.start rch_start e
  refine Bool.eq_false_iff.2 fun z => Bool.eq_false_iff.1 ?_ (win_to L (sim L) k (cover_V em) q.inv g s z)
  let N : Slot (symOps lt) P Hs := .plain law.toSound (by rw [pv.vt]; rfl)
  have cl := q.clean _ (dutyDV knows_sym pl vp hP law.toSound) fun p _ => knows_sym.atom.1 p
  have : g ∈ .graft :: integrity ∨ g ∈ Variants.eleven ∨ g = .key ∨ g = .prune ∨ g = .canon ∨ g = .deleg ∨ g = .sync ∨ g = .agg := by revert h; cases g <;> decide
  rcases this with u | u | rfl | rfl | rfl | rfl | rfl | rfl
  · exact X.no_win (X := Vw.kind P Hs em _ _) (N := N) Vw.like ⟨nc_sym lt _, ev.num, hP⟩ (Subset.refl _) q.inv ev mde g u
  · exact Variants.live_likeT (N := N) Variants.lvV law (dl _) pv.n pv.win ev idxInj_sym ⟨nc_sym lt _, ev.num, hP⟩ q u (fun _ => Variants.tmp_sym _ hP q.inv) (Subset.refl _)
  · exact X.key_XT (Y := Vw.kind P Hs em) op (fun _ _ _ h D => X.dutyV h.z (X.dutyS h D)) mde q
  · exact Variants.RecursiveViewGames.no_prune Variants.lvV hP law dp q.inv fun y m x mx K mk => knows_sym.mem K x mk ((cl.packs y m).1 x mx)
  · exact Variants.RecursiveViewGames.no_canon ev q.inv
  · exact Variants.RecursiveViewGames.no_deleg knows_sym pl vp hP law.toSound q.inv cl
  · exact Variants.RecursiveViewGames.no_sync (N := N) Variants.lvV knows_sym pl (sy rfl) ev law (dl _) vp pv.dI pv.n pv.win ⟨nc_sym lt _, ev.num, hP⟩ q.inv cl (Subset.refl _)
  · exact Variants.PartlessAgg.no_aggTheft (N := N) ev law pl kp knows_sym q.inv cl ⟨nc_sym lt _, ev.num, hP⟩
end LedgerRules.HostCore
#print axioms LedgerRules.HostCore.theft_parts
#print axioms LedgerRules.HostCore.theft_bare
