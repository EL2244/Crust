import LedgerRules.NodeAggregation
import LedgerRules.ServiceAnyHashLemmas
/-! Game agg is met by the recursive view with a service: a merged pack adds the txids, which its bodies give, and one anchor word. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.ChainCircuits.Variants.PartlessAgg
open Safe List
open PoolPackProfiles (Up up_sortOn)
open Safe.X (extL appV appV')
variable [SvOrd] {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {N : Slot o P Hs} {mde : Mode} {E : Env W} {Q : W → Prop} {em : Bool} {low : W → U}
def laL (tt : StrictTotal o.lt) : La (lvL (o := o) (P := P) (em := em) (Hs := Hs) (low := low)) :=
  let M := laS (o := o) (P := P) (Hs := Hs) (low := low)
  { embF := id, embO := id, ex := some 1, dr k := Up o.lt (dE o P) k ∧ (em = true → k ≠ []), em := em = true, ne h := h.2
    blks := M.blks, words := M.words, via := @M.via
    app e d n h := by
      subst e
      exact (appV' (low := low) (ar := arch o P Hs) (pass_mk tt (up_sortOn tt _ _) (fun k m => d k (mem_sortOn.1 m)) n)).trans (M.app h)
    claims k d := (Perm.of_eq ((map_id _).trans (if_pos (door_of d)).symm)).subset
    agg := fun {_ _ _ y} co h n => by
      obtain ⟨k, a, b, _, d⟩ := M.agg co h
      have u : Up o.lt (dE o P) k ∧ (em = true → k ≠ []) := ⟨by
        obtain ⟨_, _, q⟩ := Option.map_eq_some_iff.1 a
        rw [← (Prod.mk.inj q).1]; exact up_sortOn tt _ _, fun e z => n e ((show (k : Pack W) ~ y.1 from b).symm.trans (.of_eq z)).eq_nil⟩
      exact ⟨k, u, a.trans (congrArg (fun l => some (k, l)) (map_congr_left fun s _ => by cases s <;> rfl)), b,
        fun _ m => mem_append_left _ ((Perm.of_eq ((if_pos (door_of u)).trans (map_id _).symm)).subset m), d⟩ }
theorem no_aggL [Flo P Hs] {w : World (ServiceViewGames.cV o P em Hs low)} (ev : EnvOk o E) (law : Law o P Hs) (vp : VirtPub o P) (pl : PubLaw o P Hs) (kp : 2 ≤ Hs.kept)
    (kn : Knows o E Q) {ms} (r : run E (World.start _) ms = some w) (c : Cx o P (aggAll w lvL N.sc)) :
    win mde E w .agg = false := have i := run_inv r
  (agg_eq mde E w).trans <| no_agg (laL ev.ord) law pl kp kn (ServiceViewGames.run_wf kn pl vp c.ok N.toSound r) i (fun k _ _ m h a => ⟨by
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
namespace LedgerRules.ChainCircuits.BuiltSlotGames
open Safe List
variable {P : Par} {two cv em : Bool} {d m R : Nat}
variable (P two R em) in
def aggCalls (W : Type) [DecidableEq W] (o : Ops W) (E : Env W) (ms : List (Move (nodeS P (hGap P two R) em W o))) : List (Safe.Call W) :=
  match run E (World.start (nodeS P (hGap P two R) em W o)) ms with
  | none => []
  | some w => Variants.aggAll (X := kind P _ em W o) w Variants.lvL (hGapsc o P two R)
/-- hGap, any words and hash, up to the finder -/
theorem agg_any [Flo P (hGap P two R)] (hP : P.Ok) (nv : P.vt = .empty) (hl : two = true → P.lag = 0) (mde) :
    MeetsK (nodeS P (hGap P two R) em) mde .agg (aggCalls P two em R) := fun _ _ o _ _ ev kn _ _ r nc => by
  simp only [aggCalls, r] at nc
  exact Variants.PartlessAgg.no_aggL (N := .plain (hGap_sound o two hP R (ord_of ev.ord) ev.num hl) (by rw [nv]; rfl)) ev (hGap_law _ two hP R (ord_of ev.ord) ev.num hl)
    (virtPub_empty nv) (hGap_pub two R) (Nat.le_add_right _ _) kn r ⟨nc, ev.num, hP⟩
/-- hQuad, any words and hash -/
theorem aggQuad [Flo P (hQuad P two cv d m R)] {W : Type} [DecidableEq W] {o : Ops W} (h : P.QuadOk two cv d m R) {E : Env W} (ev : EnvOk o E) (sp : Split o P cv) {D2}
    (nc2 : NC o.H (zero o) D2) {ms w} (r : run E (World.start (nodeS P (hQuad P two cv d m R) em W o)) ms = some w) {Q} (kn : Knows o E Q) (mde)
    (nc : NC o.H (zero o) (Variants.aggAll (X := kind P _ em W o) w Variants.lvL (hQuadCalls o P two cv d m R D2))) : win mde E w .agg = false :=
  have ho := ord_of ev.ord; have ⟨hl, hm, hw, _⟩ := hQuad_start h.start
  Variants.PartlessAgg.no_aggL (N := slotQuad h ev sp nc2) ev (hQuad_law _ h.ok hl d m R ho ev.num sp hm hw) (virtPub_empty h.live.vt) (hQuad_pub ..)
    (hQuad_sync (R := R) (d := d) (m := m) h.ok ho hl sp h.wid.2).kept.1 kn r ⟨nc, ev.num, h.ok⟩
/-- free terms, every order: hGap; agg_built gives hQuad -/
theorem agg [Flo P (hGap P two R)] (hP : P.Ok) (nv : P.vt = .empty) (hl : two = true → P.lag = 0) (mde) : Meets (nodeS P (hGap P two R) em) mde .agg :=
  (agg_any hP nv hl mde).sym.meets
theorem agg_built [Flo P (hQuad P two false d m R)] (h : P.QuadOk two false d m R) (mde) : Meets (nodeS P (hQuad P two false d m R) em) mde .agg :=
  LedgerRules.Solo.meets fun lt _ _ _ _ t r => aggQuad h (envOk_sym t) (split_plain _ _) (nc_sym lt []) r knows_sym mde (nc_sym lt _)
end LedgerRules.ChainCircuits.BuiltSlotGames
#print axioms LedgerRules.ChainCircuits.BuiltSlotGames.agg
#print axioms LedgerRules.ChainCircuits.BuiltSlotGames.agg_built
#print axioms LedgerRules.ChainCircuits.BuiltSlotGames.aggQuad
