import LedgerRules.NodeAggregation
import LedgerRules.ServiceGames
/-! The node with a service: game agg, all clauses but size. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.ChainCircuits.Variants.PartlessAgg
open Safe List
open PoolPackProfiles (Up up_sortOn)
open Safe.X (extL appV appV')
variable [SvOrd] {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {N : Slot o P Hs} {mde : Mode} {E : Env W} {Q : W → Prop} {em : Bool} {low : W → U} {cap : Option Nat}
def laNL (tt : StrictTotal o.lt) : La ((lvL (o := o) (P := P) (em := em) (Hs := Hs) (low := low)).prof cap) :=
  let M := (laS (o := o) (P := P) (Hs := Hs) (low := low)).prof cap
  { embF := id, embO := id, ex := none, dr k := Up o.lt (dE o P) k ∧ (em = true → k ≠ []), em := em = true, ne h := h.2
    blks := M.blks, words := M.words, via := @M.via
    app e d n h := by
      subst e
      exact (appV' (low := low) (ar := arch o P Hs) (pass_mk tt (up_sortOn tt _ _) (fun _ m =>
        let ⟨k, u, q⟩ := mem_map.1 (mem_sortOn.1 m); q ▸ d k u) n)).trans (M.app h)
    claims k d := (Perm.of_eq ((map_id _).trans (if_pos (door_of d)).symm)).subset
    agg := fun {_ _ _ y} co h n => by
      obtain ⟨k, a, b, _, d⟩ := M.agg co h
      have u : Up o.lt (dE o P) k.1 ∧ (em = true → k.1 ≠ []) := ⟨by
        obtain ⟨_, e1, q⟩ := Option.map_eq_some_iff.1 a
        obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 e1
        rw [← (Prod.mk.inj q).1]; exact up_sortOn tt _ _, fun e z => n e ((show k.1 ~ y.1 from b).symm.trans (.of_eq z)).eq_nil⟩
      exact ⟨k, u, a.trans (congrArg (fun l => some (k, l)) (map_congr_left fun s _ => by cases s <;> rfl)), b,
        fun _ m => mem_append_left _ ((Perm.of_eq ((if_pos (door_of u)).trans (map_id _).symm)).subset m), d⟩ }
/-- the node loses agg on size only -/
theorem no_aggNL [Flo P Hs] {w : World (ServiceNodeGames.cQ o P em Hs low cap)} (ev : EnvOk o E) (law : Law o P Hs) (vp : VirtPub o P) (pl : PubLaw o P Hs) (kp : 2 ≤ Hs.kept)
    (kn : Knows o E Q) {ms} (r : run E (World.start _) ms = some w) {sl} (sm : fair mde w = true → Meet E w Q (lvL.prof cap) sl) (c : Cx o P (aggAll w (lvL.prof cap) N.sc)) :
    wonAgg (c := ServiceNodeGames.cQ o P em Hs low cap) sl mde E w = false := have i := run_inv r
  no_agg (laNL ev.ord) law pl kp kn (ServiceNodeGames.run_wf kn pl vp c.ok N.toSound r) i (fun k _ _ m h a => ⟨by
    cases (i.pack k m).hon h with
    | plan a =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, e, _⟩ := (i.pack _ m).made _ a
      obtain ⟨_, e1, q⟩ := Option.map_eq_some_iff.1 e
      obtain ⟨y, e, rfl⟩ := Option.map_eq_some_iff.1 e1
      obtain ⟨_, _, _, _, ek, _⟩ := prove_mem (k := y.1) (st := y.2) e
      show Up _ _ k.pack.1
      rw [← (Prod.mk.inj q).1]; exact ek ▸ pairwise_singleton ..
    | agg _ _ _ e =>
      obtain ⟨_, e1, q⟩ := Option.map_eq_some_iff.1 e
      obtain ⟨y, _, rfl⟩ := Option.map_eq_some_iff.1 e1
      show Up _ _ k.pack.1
      rw [← (Prod.mk.inj q).1]; exact up_sortOn ev.ord _ _, fun e z => by
    have p := (congrArg (Blk.pass o P em) ((ServiceNodeGames.mk_one [] k.pack).trans (congrArg ([·]) z))).symm.trans (appV (low := low) (ar := arch o P Hs) a).1
    subst e; cases (Bool.and_eq_true_iff.1 p).2⟩) sm c
end LedgerRules.ChainCircuits.Variants.PartlessAgg
namespace LedgerRules.ChainCircuits.ServiceGameFiles
open Safe
variable {P : Par} {two em : Bool} {d m R : Nat} {cap : Option Nat}
/-- agg on free terms: every clause but size, for hGap; hQuad is agg_butQuad -/
theorem agg_but (hP : P.Ok) (nv : P.vt = .empty) (hl : two = true → P.lag = 0) (mde) {lt a b ms w} (t : StrictTotal lt)
    (r : run (symEnv a b lt) (World.start (nodeL P (hGap P two R) em cap Term (symOps lt))) ms = some w) [Flo P (hGap P two R)] :
    wonAgg (fun _ _ => true) mde (symEnv a b lt) w = false := have ev := envOk_sym t
  Variants.PartlessAgg.no_aggNL (N := .plain (hGap_sound _ two hP R (ord_of ev.ord) ev.num hl) (by rw [nv]; rfl)) ev (hGap_law _ two hP R (ord_of ev.ord) ev.num hl)
    (virtPub_empty nv) (hGap_pub two R) (Nat.le_add_right _ _) knows_sym r (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl) ⟨nc_sym lt _, ev.num, hP⟩
theorem agg_butQuad (h : P.QuadOk two false d m R) (mde) {lt a b ms w} (t : StrictTotal lt)
    (r : run (symEnv a b lt) (World.start (nodeL P (hQuad P two false d m R) em cap Term (symOps lt))) ms = some w) [Flo P (hQuad P two false d m R)] :
    wonAgg (fun _ _ => true) mde (symEnv a b lt) w = false :=
  have ev := envOk_sym t; have ho := ord_of ev.ord; have sp := split_plain (symOps lt) P; have ⟨hl, hm, hw, _⟩ := hQuad_start h.start
  Variants.PartlessAgg.no_aggNL (N := slotQuad h ev sp (nc_sym lt [])) ev (hQuad_law _ h.ok hl d m R ho ev.num sp hm hw) (virtPub_empty h.live.vt) (hQuad_pub ..)
    (hQuad_sync (R := R) (d := d) (m := m) h.ok ho hl sp h.wid.2).kept.1 knows_sym r (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl) ⟨nc_sym lt _, ev.num, h.ok⟩
end LedgerRules.ChainCircuits.ServiceGameFiles
#print axioms LedgerRules.ChainCircuits.ServiceGameFiles.agg_but
#print axioms LedgerRules.ChainCircuits.ServiceGameFiles.agg_butQuad
