import HostLayer.SyncServiceNode
import HostLayer.LossesCarryUp
import LedgerRules.ServiceStandardSettings
/-! One design: the node without parts (em = true), a sync service and a host disk, at the 16 settings, on hGap and on hQuad (16,384 rows, read with ends).
    Disk 2 (public words, pointers): 28 games met. Disk 1 (notes, flags, plan files): 27; refee on plays without theft. Stolen disks are in every play. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.ChainCircuits.Variants.PartlessAgg
open Safe List
open PoolPackProfiles (Up up_sortOn)
open Safe.X (extV appV appV')
variable [SvOrd] {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {N : Slot o P Hs} {mde : Mode} {E : Env W} {Q : W → Prop} {em : Bool} {low : W → U}
theorem no_aggSvcTheft [Flo P Hs] {w : World (ServiceViewGames.cV o P em Hs low)} (ev : EnvOk o E) (law : Law o P Hs) (pl : PubLaw o P Hs) (kp : 2 ≤ Hs.kept)
    (kn : Knows o E Q) {G} (i : Inv E w G) (cl : Clean Q w) (c : Cx o P (aggAll w lvL N.sc)) :
    win mde E w .agg = false :=
  (agg_eq mde E w).trans <| no_agg (laL ev.ord) law pl kp kn cl i (fun k _ _ m h a => ⟨by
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
    have p := (congrArg (Blk.pass o P em) ((ServiceViewGames.mk_one (low := low) (em := em) (Hs := Hs) [] k.pack).trans (congrArg ([·]) z))).symm.trans (appV (low := low) (ar := arch o P Hs) a).1
    subst e; cases (Bool.and_eq_true_iff.1 p).2⟩) (fun _ => Meet.thin kn fun _ => ⟨rfl, Nat.le_add_left _ _⟩) c
end LedgerRules.ChainCircuits.Variants.PartlessAgg
namespace LedgerRules.HostCore
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.Criterion List
variable [SvOrd] {P : Par} {Hs : Hist} [Flo P Hs] {em : Bool} {mde : Mode} {lt a r} (t : StrictTotal lt) (hP : P.Ok) (pv : P.Live)
  (op : ∀ lt p, Key.Open (symOps lt) P Hs (Key.Pub p)) (kp : 2 ≤ Hs.kept)
  (ow : ∃ law : Law (symOps lt) P Hs, (∀ ok, Decl law ok) ∧ DeclP law ∧ PubLaw (symOps lt) P Hs)
include t hP pv op ow kp
theorem theft_serve {Y : Cached (nodeS P Hs em Term (symOps lt))} {priv I} (L : Y.Law priv I) {g} (h : g ∉ [Game.delegAll, .order, .refee])
    (sy : SyncLawS (symOps lt) P Hs) {ms w} (e : run (symEnv a r lt) (World.start Y.core) ms = some w) : win mde (symEnv a r lt) w g = false := by
  obtain ⟨law, dl, dp, pl⟩ := ow
  have ev := envOk_sym (accts := a) (roles := r) t; have vp : VirtPub (symOps lt) P := virtPub_empty pv.vt
  by_cases s : g = .stateless
  · exact s ▸ stateless_L L e knows_sym pl vp hP law.toSound
  obtain ⟨k, Z, G, q⟩ := run_rch (X := []) L Ok.start rch_start e
  refine Bool.eq_false_iff.2 fun z => Bool.eq_false_iff.1 ?_ (win_to L (sim L) k (cover_L em) q.inv g s z)
  let N : Slot (symOps lt) P Hs := .plain law.toSound (by rw [pv.vt]; rfl)
  have cl := q.clean _ (dutyDL knows_sym pl vp hP law.toSound) fun p _ => knows_sym.atom.1 p
  have : g ∈ .graft :: integrity ∨ g ∈ Variants.eleven ∨ g = .key ∨ g = .prune ∨ g = .canon ∨ g = .deleg ∨ (g = .sync ∨ g = .syncList) ∨ g = .agg := by revert h; cases g <;> decide
  rcases this with u | u | rfl | rfl | rfl | rfl | u | rfl
  · exact X.no_win (X := BuiltSlotGames.kind P Hs em _ _) (N := N) BuiltSlotGames.like ⟨nc_sym lt _, ev.num, hP⟩ (Subset.refl _) q.inv ev mde g u
  · exact Variants.live_likeT (N := N) Variants.lvL law (dl _) pv.n pv.win ev idxInj_sym ⟨nc_sym lt _, ev.num, hP⟩ q u (fun _ => Variants.tmp_sym _ hP q.inv) (Subset.refl _)
  · exact X.key_XT (Y := BuiltSlotGames.kind P Hs em) op (fun _ _ _ h D => X.dutyL (fun _ _ _ _ m j _ _ => h.nf m j) (X.dutyV h.z (X.dutyS h D))) mde q
  · exact Variants.ServiceViewGames.no_prune Variants.lvL hP law dp q.inv fun y m x mx K mk => knows_sym.mem K x mk ((cl.packs y m).1 x mx)
  · exact Variants.ServiceViewGames.no_canon ev q.inv
  · exact Variants.ServiceViewGames.no_deleg knows_sym pl vp hP law.toSound q.inv cl
  · exact Variants.ServiceViewGames.no_sync (N := N) Variants.lvL knows_sym pl sy ev law (dl _) vp pv.dI pv.n pv.win ⟨nc_sym lt _, ev.num, hP⟩ q.inv cl (Subset.refl _) u
  · exact Variants.PartlessAgg.no_aggSvcTheft (N := N) ev law pl kp knows_sym q.inv cl ⟨nc_sym lt _, ev.num, hP⟩
end LedgerRules.HostCore
namespace LedgerRules.HostCore
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.Criterion LedgerRules.SortingForm List
variable (s : Sw) (mde : Mode)
abbrev A1 := (L1 s.par (S1 s) true).design
abbrev B1 := (L2 s.par (S1 s) true).design
abbrev Ae := (@L1 endOrd s.par (Sb s).ended true).design
abbrev Bb := (@L2 endOrd s.par (Sb s).ended true).design
theorem onGap (X : Fam (ServiceSetupsGrid.S1 s)) {priv} (L : X.Law priv) (g) (h : g ∉ [Game.delegAll, .order]) : MeetsOn priv X.design mde g :=
  serve_on X L s.ok.ok s.ok.vt (fun _ => hGap_pub ..) (fun lt t => hGap_sound _ _ s.ok.ok _ (ord_of t) (numInj_sym lt) s.ok.lag) ((solo_iff).2 (ServiceSetupsGrid.rec_view s mde g h).1)
theorem onQuad (X : Fam (ServiceSetupsGrid.Sb s)) {priv} (L : X.Law priv) (g) (h : g ∉ [Game.delegAll, .order]) : MeetsOn priv X.design mde g := letI := endOrd
  serve_on X L s.ok.ok s.ok.vt (fun _ => (hQuad_pub ..).ended) (fun _ t => (Nd.duties_end (s.quadOk false _) t).choose.toSound) ((solo_iff).2 (ServiceSetupsGrid.rec_view s mde g h).2)
theorem all1 (X : Fam (ServiceSetupsGrid.S1 s)) {priv} (L : X.Law priv) (g) (h : g ∉ [Game.delegAll, .order, .refee]) : Meets X.design mde g :=
  LedgerRules.Solo.meets fun lt _ _ _ _ t => let ⟨_, L⟩ := L Term (symOps lt)
    have d := fun ok => duties_hGap (R := s.rows) (ok := ok) s.ok.ok s.ok.toLive s.ok.lag (ord_of t) (numInj_sym lt); have e := d fun _ _ => True
    theft_serve t s.ok.ok s.ok.toLive (fun lt p => Key.open_hGap lt p (nv s.ok) _ _) e.sync.kept.1 ⟨_, fun ok => (d ok).decl, e.prune, e.pub⟩ L h e.sync.plain
theorem allQuad (X : Fam (ServiceSetupsGrid.Sb s)) {priv} (L : X.Law priv) (g) (h : g ∉ [Game.delegAll, .order, .refee]) : Meets X.design mde g := letI := endOrd
  LedgerRules.Solo.meets fun lt _ _ _ _ t => let ⟨_, L⟩ := L Term (symOps lt); have x := s.quadOk false 16384
    have y := hQuad_sync (o := oE (symOps lt)) (R := 16384) (d := 13) (m := 8) x.ok (ord_of (Nd.sym_ends t).1) (hQuad_start x.start).1 (split_plain _ _) x.wid.2
    theft_serve (Hs := (Sb s).ended) t s.ok.ok s.ok.toLive (fun lt p => have k := Key.open_hGap lt p (nv s.ok) s.two 0; ⟨k.H, k.co, k.al, k.num, k.nf, k.vt⟩) y.kept.1 (Nd.duties_end x t) L h y.ended
theorem parGap : ∀ D ∈ [A1 s, B1 s], Params (D Term symOps) = true := fun D m => (serve_laws _ _ BuiltSlotGames.wire D m).2.2.trans (BuiltSlotGames.params.symm.trans (ServiceSetupsGrid.params s _ (.head _)))
theorem parQuad : ∀ D ∈ [Ae s, Bb s], Params (D Term symOps) = true := fun D m => letI := endOrd
  (serve_laws _ _ BuiltSlotGames.wire_end D m).2.2.trans (BuiltSlotGames.params.symm.trans (ServiceSetupsGrid.params s _ (.tail _ (.head _))))
theorem diskGap : ∀ D ∈ [A1 s, B1 s], HasDisk D := fun D m => serve_disk s true D (mem_flatMap.2 ⟨_, .head _, m⟩)
theorem diskQuad : ∀ D ∈ [Ae s, Bb s], HasDisk D := fun D m => @serve_disk endOrd s true D (mem_flatMap.2 ⟨_, .tail _ (.tail _ (.head _)), m⟩)
/-- MET, both modes, every order: all 26 hard games, refork and syncList -/
theorem one (g) (h : g ∉ [Game.delegAll, .order]) : Met (B1 s) mde g ∧ Met (Bb s) mde g :=
  have a := fun g h => (onGap s mde _ (l2_law s.ok.ok) g h).all.meets; have b := fun g h => (onQuad s mde _ (@l2_law endOrd _ _ _ s.ok.ok) g h).all.meets
  ⟨met_of (parGap s _ (.tail _ (.head _))) (a g h) (diskGap s _ (.tail _ (.head _))) fun _ => a _ (by decide),
   met_of (parQuad s _ (.tail _ (.head _))) (b g h) (diskQuad s _ (.tail _ (.head _))) fun _ => b _ (by decide)⟩
/-- the private disk: 27 met; refee while no disk is stolen -/
theorem one_private : (∀ g, g ∉ [Game.delegAll, .order, .refee] → Met (A1 s) mde g ∧ Met (Ae s) mde g) ∧ MeetsOn true (A1 s) mde .refee ∧ MeetsOn true (Ae s) mde .refee :=
  have a := all1 s mde _ (l1_law s.ok.ok); have b := allQuad s mde _ (@l1_law endOrd _ _ _ s.ok.ok)
  ⟨fun g h => ⟨met_of (parGap s _ (.head _)) (a g h) (diskGap s _ (.head _)) fun _ => a _ (by decide),
    met_of (parQuad s _ (.head _)) (b g h) (diskQuad s _ (.head _)) fun _ => b _ (by decide)⟩,
   onGap s mde _ (l1_law s.ok.ok) _ (by decide), onQuad s mde _ (@l1_law endOrd _ _ _ s.ok.ok) _ (by decide)⟩
/-- class I in the MeetsAll form (hGap), any lawful disk -/
theorem one_any (X : Fam (ServiceSetupsGrid.S1 s)) {priv} (L : X.Law priv) (g : Game) (h : g.classI = true) :
    MeetsAll X.design mde g 0 (2 ^ 256) 1 fun W _ o E ms => (BuiltSlotGames.calls s.par s.two true s.rows g W o E (ms.map reM)).map fun a => .h a.1 a.2 :=
  meets_theft X L (fun _ _ _ => rfl) h (BuiltSlotGames.class_one s.ok.ok s.ok.toLive s.ok.lag mde g h)
theorem one_laws (W) [DecidableEq W] (o) : ∀ D ∈ [A1 s, B1 s] ++ [Ae s, Bb s], Wire (D W o) ∧ PostLaw (D W o) := fun D m =>
  (mem_append.1 m).elim (fun q => have k := serve_laws W o BuiltSlotGames.wire D q; ⟨k.1, k.2.1⟩) fun q => have k := @serve_laws endOrd _ _ _ W _ o BuiltSlotGames.wire_end D q; ⟨k.1, k.2.1⟩
end LedgerRules.HostCore
#print axioms LedgerRules.HostCore.one
#print axioms LedgerRules.HostCore.one_private
#print axioms LedgerRules.HostCore.one_any
#print axioms LedgerRules.HostCore.one_laws
