import LedgerRules.PartlessPruneCanon
import LedgerRules.PartlessNode
import LedgerRules.StreamingAllGames
import LedgerRules.NodeAggregation
/-! The node without parts: 26 games, agg among them. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Safe.X
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.Key
variable [ChainCircuits.Stream]
def embSb {W : Type} [DecidableEq W] {o : Ops W} {P em Hs low ar} : Emb (extN o P em Hs low ar) := let M := embS (o := o) (P := P) (Hs := Hs) (low := low) (ar := ar)
  { f := .v, w := .v, need a := M.need (appV a).2, rel := @M.rel, doc := @M.doc, prove := @M.prove, serve := @M.serve, store := @M.store, agg := @M.agg, post := @M.post }
theorem refee_Sb {lt P em Hs low ar accts roles mde} {w : World (coreX (extN (symOps lt) P em Hs low ar))} (fa : Faithful (symOps lt) P Hs ar) (hP : P.Ok) (hv : P.vt.on = false)
    (nf : ∀ mk j, ∃ t xs, (t = DomainTagNumber.nf ∨ 64 ≤ t) ∧ Hs.Nf (val (symOps lt)) mk j = .h t xs)
    (st : ∀ Q, Closed (symOps lt) Q → ∀ ch, (∀ b ∈ ch, (dl dPack b).Cl Q) → ∀ s ∈ (ar ch).store (symOps lt) P Hs,
      ∃ i l, s = .own (.d i l) .d ∧ ∀ x ∈ l, Q x)
    {ms} (r : run (symEnv accts roles lt) (World.start _) ms = some w) : win mde (symEnv accts roles lt) w .refee = false :=
  refee_X (likeN fa) embSb (fun _ _ _ h S => sealN h hv S) hP hv nf st r
end LedgerRules.Safe.X
namespace LedgerRules.ChainCircuits.Variants.PartlessAgg
open Safe List
open PoolPackProfiles (Up up_sortOn)
open Safe.X (extN appV appV')
variable [Stream] {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {N : Slot o P Hs} {mde : Mode} {E : Env W} {Q : W → Prop} {em : Bool} {low : W → U}
def laB (tt : StrictTotal o.lt) : La (lvN (o := o) (P := P) (em := em) (Hs := Hs) (low := low)) :=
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
theorem no_aggB [Flo P Hs] {w : World (QuietViewGames.cV o P em Hs low)} (ev : EnvOk o E) (law : Law o P Hs) (pl : PubLaw o P Hs) (kp : 2 ≤ Hs.kept)
    (kn : Knows o E Q) {G} (i : Inv E w G) (cl : Clean Q w) (c : Cx o P (aggAll w lvN N.sc)) :
    win mde E w .agg = false :=
  (agg_eq mde E w).trans <| no_agg (laB ev.ord) law pl kp kn cl i (fun k _ _ m h a => ⟨by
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
    have p := (congrArg (Blk.pass o P em) ((QuietViewGames.mk_one (low := low) (em := em) (Hs := Hs) [] k.pack).trans (congrArg ([·]) z))).symm.trans (appV (low := low) (ar := arch o P Hs) a).1
    subst e; cases (Bool.and_eq_true_iff.1 p).2⟩) (fun _ => Meet.thin kn fun _ => ⟨rfl, Nat.le_add_left _ _⟩) c
end LedgerRules.ChainCircuits.Variants.PartlessAgg
namespace LedgerRules.ChainCircuits.PartlessNodeList
open Safe List
open QuietNodeDuties (Owed)
variable [Stream] {P : Par} {Hs : Hist} {em : Bool} {W : Type} [DecidableEq W] {o : Ops W}
def kind (P : Par) (Hs : Hist) (em : Bool) : X.Kind P Hs := fun _ _ o => X.extN o P em Hs (fun _ => 0) (arch o P _)
theorem like : X.Like (kind P Hs em W o) := X.likeN (X.arch_faithful o P _)
theorem duty {E : Env W} {Q} (k : Knows o E Q) (pl : PubLaw o P Hs) (vp : VirtPub o P) (hP : P.Ok) (law : Sound o P Hs) : Duty (nodeB P Hs em W o) E Q :=
  X.dutyN0 (X.dutyV (k.good.num _) (Variants.dutyS k pl vp hP law))
theorem games [Flo P Hs] (h : Owed P Hs) (mde) (g) (hg : g ∉ [.delegAll, .order, .syncList, .sync]) :
    LedgerRules.Solo (nodeB P Hs em) mde g := by
  have nv : P.vt.on = false := by rw [h.live.vt]; rfl
  by_cases k : g = .key
  · exact k ▸ X.key_X (Y := kind P Hs em) h.op (fun _ _ _ h D => X.dutyN0 (X.dutyV h.z (X.dutyS h D))) mde
  intro lt a b ms w t r
  obtain ⟨law, dl, dp, pl⟩ := h.law lt t
  have ev : EnvOk _ (symEnv a b lt) := envOk_sym t
  have i := run_inv r; have vp : VirtPub (symOps lt) P := virtPub_empty h.live.vt
  by_cases z : g = .agg
  · exact z ▸ Variants.PartlessAgg.no_aggB (N := .plain law.toSound nv) ev law pl (by have := dp.kept; omega) knows_sym i (Variants.QuietViewGames.run_wf knows_sym pl vp h.ok law.toSound r) ⟨nc_sym lt _, ev.num, h.ok⟩
  rcases Nd.cases30 g with u | u | rfl | rfl | u
  · exact X.no_win (X := kind P _ em _ _) (N := .plain law.toSound nv) like ⟨nc_sym lt _, ev.num, h.ok⟩ (Subset.refl _) i ev mde g u
  · rcases mem_append.1 u with u | u
    · exact Variants.live_like (N := .plain law.toSound nv) Variants.lvN law (dl _) h.live.n h.live.win ev idxInj_sym ⟨nc_sym lt _, ev.num, h.ok⟩ r u
        (fun _ => Variants.tmp_sym _ h.ok i) (Subset.refl _)
    simp only [mem_cons, not_mem_nil, or_false] at u
    rcases u with rfl | rfl | rfl | rfl
    · exact Variants.QuietViewGames.run_prune Variants.lvN h.ok law dp pl vp knows_sym r
    · exact Variants.QuietViewGames.no_canon ev i
    · exact Variants.QuietViewGames.no_deleg knows_sym pl vp h.ok law.toSound i (Variants.QuietViewGames.run_wf knows_sym pl vp h.ok law.toSound r)
    · exact absurd (by decide) hg
  · exact absurd rfl k
  · exact X.refee_Sb (X.arch_faithful _ P _) h.ok nv (h.nf lt) (fun _ c ch a => (archOk h.ok law.toSound ch).storeQ c pl (archQ a).1 (archQ a).2) r
  · exact absurd (by revert u z; cases g <;> decide) hg
theorem class_one {S : BuiltFileCheck.Lists P Hs} (hP : P.Ok) (nv : P.vt = .empty) (ow : BuiltFileCheck.Owes S) (mde) (g : Game) (h : g.classI = true) :
    MeetsAll (nodeB P Hs em) mde g 0 (2 ^ 256) 1 (BuiltFileCheck.calls (kind P Hs em) S) :=
  BuiltFileCheck.cls hP ow (fun _ _ _ => Variants.lvN) (fun _ _ _ _ _ _ _ law dp pl ev kn r =>
    ⟨Variants.QuietViewGames.run_prune Variants.lvN hP law dp pl (virtPub_empty nv) kn r, Variants.QuietViewGames.no_canon ev (run_inv r)⟩) g h
end LedgerRules.ChainCircuits.PartlessNodeList
#print axioms LedgerRules.ChainCircuits.PartlessNodeList.games
#print axioms LedgerRules.ChainCircuits.PartlessNodeList.class_one
