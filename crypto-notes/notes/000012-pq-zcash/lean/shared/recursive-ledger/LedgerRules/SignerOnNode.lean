import LedgerRules.NodeAggregation
import LedgerRules.ProfileBoxSync
import LedgerRules.ProfileBoxDelegAll
import LedgerRules.ProfilePostLaw
/-! Signer W on the node: agg but for size, and the end theorem. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.ChainCircuits.Variants.WideSignerGames
open Safe List PartlessAgg
open PoolPackProfiles (Up up_sortOn)
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {low : W → U} {Q : W → Prop} {E : Env W} {mde : Mode} {full ride : Bool}
theorem ride_mem {ks : List (Pack W × List (SPub W U × W))} {l : List W} {y}
    (m : y ∈ if ride then l.flatMap fun m => ((ks.flatMap (·.2)).filter (·.1.m == m)).eraseDups else []) : ∃ k ∈ ks, y ∈ k.2 := by
  cases ride; · cases m
  exact let ⟨_, _, m⟩ := mem_flatMap.1 m; mem_flatMap.1 (mem_filter.1 (mem_eraseDups.1 m)).1
theorem clD (k : (cW o P Hs low full ride).Pack) (d : Up o.lt (dE o P) k.1 ∧ (true = true → k.1 ≠ [])) : ((cW o P Hs low full ride).claims k).1 =
    (Pack.facts o P k.1).map .k ++ k.2.flatMap fun y => [.l y.1 y.2, .row y.1 y.2] :=
  congrArg (List.map FactW.k · ++ _) (if_pos (door_of d))
def laW (tt : StrictTotal o.lt) : PartlessAgg.La (lvW (o := o) (P := P) (Hs := Hs) (low := low) full ride) where
  embF := .k
  embO := some
  ex := if ride then none else some 1
  dr k := Up o.lt (dE o P) k ∧ (true = true → k ≠ [])
  em := true = true
  ne h := h.2
  app e d n h := by
    subst e
    exact congrArg (Option.map _) (appN (low := low) (pass_mk tt (up_sortOn tt _ _) (fun _ m =>
      let ⟨k, u, q⟩ := mem_map.1 (mem_sortOn.1 m); q ▸ d k u) n) h)
  blks _ _ := mergeSort_perm _ _
  claims k d := (subset_append_left _ _).trans (Perm.of_eq (clD (full := full) (ride := ride) k d)).symm.subset
  agg := fun {_ _ _ y} _ h n => by
    have u := And.intro (up_sortOn tt (dE o P) y.1) fun e z => n e ((mergeSort_perm _ _).symm.trans (.of_eq (z : Doc.sortOn o.lt (dE o P) y.1 = []))).eq_nil
    refine ⟨_, ?a, (congrArg (Option.map _) (congrArg (Option.map _) h)).trans
      (congrArg (fun l => some (_, l)) (map_congr_left fun s _ => by cases s <;> rfl)), mergeSort_perm _ _, fun _ m => ?_, fun _ e => ?_,
      fun c _ g h => dq_cons.2 ⟨packK_S c h, dq_dl.2 fun y m => let ⟨k, mk, v⟩ := ride_mem m; dq_dl.1 (dq_cons.1 (g k mk)).2 y v⟩⟩
    case a => exact u
    · exact (mem_append.1 ((Perm.of_eq (clD (low := low) (full := full) (ride := ride) _ u)).subset m)).elim (mem_append_left _) fun m =>
        let ⟨y, u, q⟩ := mem_flatMap.1 m; let ⟨k, mk, v⟩ := ride_mem u
        mem_append_right _ (mem_flatMap.2 ⟨k, mk, mem_append_right _ (mem_flatMap.2 ⟨y, v, q⟩)⟩)
    · cases ride
      · cases e; exact (by omega : ∀ a b c, a ≤ 1 + b + c → max 1 a + 0 ≤ 1 + b + c) _ _ _ (size_S _)
      · cases e
  words := ⟨fun k => ((laS (Hs := Hs) (low := low)).words.1 k.1).trans (subset_append_left _ _), (laS (Hs := Hs) (low := low)).words.2.1,
    fun _ => (Perm.of_eq (append_nil _)).subset, fun _ => (Perm.of_eq (append_nil _)).subset⟩
  via h := ⟨congrArg (Option.map _) h, fun g v r => by
    rcases v with (⟨ls, x⟩ | _ | _) | _ | _
    · exact let ⟨u, a, b⟩ := g ls x; ⟨.k u, congrArg (Option.map _) a, b⟩
    all_goals cases r⟩
/-- agg with any size clause that the merge meets -/
theorem no_aggW [Flo P Hs] {N : Slot o P Hs} {w : World (cW o P Hs low full ride)} (ev : EnvOk o E) (law : Law o P Hs) (vp : VirtPub o P) (pl : PubLaw o P Hs)
    (kp : 2 ≤ Hs.kept) (kn : Knows o E Q) {ms} (r : run E (World.start _) ms = some w) {sl} (sm : Meet E w Q (lvW full ride) sl)
    (c : Cx o P (aggAll w (lvW full ride) N.sc)) : wonAgg (c := cW o P Hs low full ride) sl mde E w = false := have i := run_inv r
  PartlessAgg.no_agg (laW ev.ord) law pl kp kn (run_wf kn pl vp c.ok N.toSound r) i (fun k _ _ m h a => ⟨by
    show Up _ _ k.pack.1
    cases (i.pack k m).hon h with
    | plan a =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, e, _⟩ := (i.pack _ m).made _ a
      obtain ⟨_, e1, q⟩ := Option.map_eq_some_iff.1 e
      obtain ⟨y, e, rfl⟩ := Option.map_eq_some_iff.1 e1
      obtain ⟨_, _, _, _, ek, _⟩ := prove_mem (k := y.1) (st := y.2) e
      rw [← (Prod.mk.inj q).1]; exact ek ▸ pairwise_singleton ..
    | agg _ _ _ e =>
      obtain ⟨_, e1, q⟩ := Option.map_eq_some_iff.1 e
      obtain ⟨y, _, rfl⟩ := Option.map_eq_some_iff.1 e1
      rw [← (Prod.mk.inj q).1]; exact up_sortOn ev.ord _ _, fun _ z => by
    obtain ⟨_, a, _⟩ := Option.map_eq_some_iff.1 a
    have p := (congrArg (Blk.pass o P true) ((mkW (Hs := Hs) (low := low) (full := full) (ride := ride) (ch := []) k.pack).trans (congrArg ([·]) z))).symm.trans (Safe.X.appV (low := low) (ar := arch o P Hs) a).1
    cases (Bool.and_eq_true_iff.1 p).2⟩)
    (fun _ => sm) c
theorem thinW : Thin (lvW (o := o) (P := P) (Hs := Hs) (low := low) full false) := fun h => by
  obtain ⟨_, _, q⟩ := Option.map_eq_some_iff.1 h
  cases q; exact ⟨append_nil _, (by omega : ∀ a, max 1 a + 0 ≤ 16 + a) _⟩
/-- W on coreV (no tower parts, slot hGap, strangers strip; no privacy clause): 27 games with agg, both modes; delegAll with the full job; order is lost at the standard dials -/
theorem node_W {two} (hP : P.Ok) (pv : P.Live) (hC : 2 ≤ P.C ∧ 2 ≤ P.lgE) (hl : two = true → P.lag = 0) (R g) [Flo P (hGap P two R)]
    (a : g ∉ [.order, .syncList]) (d : g = .delegAll → full = true) : Meets (designW P two R full) mde g := by
  refine LedgerRules.Solo.meets ?_
  have nv : P.vt.on = false := by rw [pv.vt]; rfl
  have : g ∈ .graft :: integrity ∨ g ∈ fifteen ∨ g = .key ∨ g = .refee ∨ g = .agg ∨ g = .delegAll := by revert a; cases g <;> decide
  rcases this with m | m | rfl | rfl | rfl | rfl
  · exact (Safe.X.meets_W hP nv hl R full mde g m).sym
  · exact (meets_allW hP pv hC hl R g m).1
  · exact (Safe.X.key_all P two R nv full none mde).1
  · exact (Safe.X.refee_all hP nv hl R full mde).1
  · intro lt x y _ _ t r
    have ev : EnvOk _ (symEnv x y lt) := envOk_sym t
    exact (agg_eq (c := cW (symOps lt) P (hGap P two R) (fun _ => 0) full false) ..).trans <| no_aggW (full := full) (ride := false) (low := fun _ => 0) (N := .plain (hGap_sound _ two hP R (ord_of ev.ord) ev.num hl) nv) ev (hGap_law _ two hP R (ord_of ev.ord) ev.num hl)
      (virtPub_empty pv.vt) (hGap_pub two R) (Nat.le_add_right _ _) knows_sym r (Meet.thin knows_sym thinW) ⟨nc_sym lt _, ev.num, hP⟩
  · cases d rfl; exact meets_delegAll hP pv.vt hl
end LedgerRules.ChainCircuits.Variants.WideSignerGames
#print axioms LedgerRules.ChainCircuits.Variants.WideSignerGames.node_W
#print axioms LedgerRules.ChainCircuits.Variants.WideSignerGames.no_aggW
