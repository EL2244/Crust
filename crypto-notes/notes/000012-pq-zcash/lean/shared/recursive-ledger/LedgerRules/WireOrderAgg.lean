import LedgerRules.LikeCoreLaws
import LedgerRules.LikeAggGame
import LedgerRules.WireDelegOrder
/-! Game agg in the wire order. The document shows one derived word a body, so the size clause holds up to 4 dH + 14 bodies. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.ChainCircuits.Variants
open Safe List
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {low : W → U}
theorem size_S (k : Pack W) : (dPackS o P k).size ≤ 1 + (dPack k).size + 1 * k.length := by
  show (Doc.list _).size ≤ 1 + (Doc.list _).size + _
  induction k with
  | nil => exact Nat.zero_le _
  | cons a r ih => simp only [map_cons, Doc.list, Doc.size, length_cons] at *; omega
def laS : La (lvS (o := o) (P := P) (Hs := Hs) (low := low)) where
  embF := id
  embO := id
  ex := some 1
  app h := (appK (low := low) h).trans (congrArg (fun l => some (_, l, [])) (map_id _).symm)
  blks _ _ := (mergeSort_perm _ _).trans (.of_eq (map_id _).symm)
  claims _ := (Perm.of_eq (map_id _)).subset
  agg := fun {_ _ ks y} _ h => ⟨_, (congrArg (Option.map _) ((congrArg _ (map_id ks).symm).trans h)).trans
      (congrArg (fun l => some (_, l)) ((map_id _).symm.trans (map_congr_left fun s _ => by cases s; rfl; exact congrArg (Step.via _) (map_id _).symm))),
    mergeSort_perm _ _, fun _ m => mem_append_left _ ((map_id _).symm ▸ m), fun _ e => Option.some.inj e ▸ size_S _,
    fun c _ _ => packK_S c⟩
  words := ⟨fun k => packS_K (Q := (· ∈ (dPackS o P k).words)) fun _ => id, fun b => blkS_K (Q := (· ∈ ((cS o P Hs low).docBlk b).words)) fun _ => id,
    fun _ => Subset.refl _, fun _ => Subset.refl _⟩
  via h := ⟨h, fun g v r => by
    cases v with
    | v ls x => exact g ls x
    | s => cases r
    | d => cases r⟩
variable {N : Slot o P Hs} {mde : Mode} {E : Env W} {w : World (cS o P Hs low)} {Q : W → Prop}
theorem no_aggS [Flo P Hs] (law : Law o P Hs) (vp : VirtPub o P) (pl : PubLaw o P Hs) (kp : 2 ≤ Hs.kept) (kn : Knows o E Q) {ms}
    (r : run E (World.start _) ms = some w)
    (c : Cx o P (aggAll w lvS N.sc)) : win mde E w .agg = false :=
  no_agg laS law pl kp kn (run_wf kn pl vp c.ok N.toSound r) (run_inv r)
    (.inr fun _ => ⟨rfl, Nat.le_add_left _ _⟩) c
/-- given Sized E w, every other clause holds at any size -/
theorem no_aggS' [Flo P Hs] (law : Law o P Hs) (vp : VirtPub o P) (pl : PubLaw o P Hs) (kp : 2 ≤ Hs.kept) (kn : Knows o E Q) {ms}
    (r : run E (World.start _) ms = some w) (sm : Sized E w) (c : Cx o P (aggAll w lvS N.sc)) : win mde E w .agg = false :=
  no_agg laS law pl kp kn (run_wf kn pl vp c.ok N.toSound r) (run_inv r) (.inl sm) c
theorem meets_aggS {two R} (hP : P.Ok) (nv : P.vt = .empty) (hl : two = true → P.lag = 0) [Flo P (hGap P two R)] :
    Solo (designS P two R) mde .agg := fun lt a b _ _ t r => have ev : EnvOk _ (symEnv a b lt) := envOk_sym t
  no_aggS (N := .plain (hGap_sound _ two hP R (ord_of ev.ord) ev.num hl) (by rw [nv]; rfl)) (hGap_law _ two hP R (ord_of ev.ord) ev.num hl)
    (virtPub_empty nv) (hGap_pub two R) (Nat.le_add_right _ _) knows_sym r ⟨nc_sym lt _, ev.num, hP⟩
end LedgerRules.ChainCircuits.Variants
#print axioms LedgerRules.ChainCircuits.Variants.meets_aggS
