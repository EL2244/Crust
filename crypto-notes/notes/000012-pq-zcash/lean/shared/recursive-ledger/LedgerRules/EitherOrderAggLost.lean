import LedgerRules.EitherOrderStandard
/-! The either-order node loses agg: one kept word a cell lies outside the body, so 16 cells and the anchor are 17 new words. Evaluated in the kernel at the standard dials, full job. -/
namespace LedgerRules.ChainCircuits.Variants.EitherOrderNode
open Fast Safe List
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (Hs : Hist) (s : Srt W) (r : Fact W → Wit W → Option (List (W × W)))
def RF : FactW W → WitW W → Option (List (W × W)) | .k (.v x), .k w => r (.v x) w | f, w => RW o P Hs f w
theorem RF_eq : RF o P Hs (R o P Hs box) = RW o P Hs := by funext f w; unfold RF; split <;> rfl
def coreOF (q : FactW W → WitW W → Option (List (W × W))) (fl : Stp W → Bool) : Core W := let c := coreF o P true Hs s r
  { coreO o P Hs (fun _ => 0) (arch o P Hs) true with
    R := q
    prove := fun ks d ch p ss _ fee dp co => ((c.prove ks d (ch.map (·.1)) p ss [] fee dp co).map fun r =>
      let l := (Plan.links o P p).map fun y => (y, shift o y.2.2.2 y.2.2.1 y.1)
      ((r.1, l.map fun y => (y.1.1, y.2)), (List.filter fl r.2.1).map stepW ++ l.flatMap (fun ((x, w, t, k), v) =>
        [.own (.l x v) (.l w t), .own (.row x v) (.row k t), .via none [.l x v, .row x v]]), r.2.2)).map fun r => (r.1, r.2.1.filter isOwn, r.2.2)
    claims := fun (k : Pack W × List (SPub W U × W)) => ((List.map FactW.k (c.claims k.1).1 ++ k.2.flatMap fun y => [FactW.l y.1 y.2, .row y.1 y.2]).filter FactW.kept, [])
    agg := fun ch op ks co => (c.agg (ch.map (·.1)) op (ks.map (·.1)) co).map fun r => ((r.1, (List.map (·.1.m o P) r.1).flatMap fun m =>
      ((ks.flatMap (·.2)).filter (·.1.m == m)).eraseDups), r.2.map stepW)
    mkBlk := fun _ ks => let l := s _ (fun k : Pack W × List (SPub W U × W) => dPackS o P k.1) ks; (l.map (·.1), l.flatMap (·.2.map (·.2))) }
theorem fastO (law : Law o P Hs) : coreOF o P Hs (srt o) (Rf o P Hs) (RF o P Hs (Rf o P Hs)) notS = nodeO P Hs true W o := by
  rw [srt_eq, Rf_eq o P Hs law, RF_eq]
  refine Eq.trans (congrArg _ (?_ : notS = ?f)) ?_
  case refine_2 => unfold coreOF nodeO coreO coreKw coreW; rfl
  funext s; rcases s with ⟨_ | _ | _, _⟩ | _ <;> rfl
set_option maxRecDepth 100000
theorem runO : lose (coreOF symOps .stdFour (hGap .stdFour false 16400) (srt symOps) (Rf symOps .stdFour (hGap .stdFour false 16400))
    (RF symOps .stdFour (hGap .stdFour false 16400) (Rf symOps .stdFour (hGap .stdFour false 16400))) notS) (fun _ => 0) = true := by decide +kernel
theorem lostO {P Hs} (law : Law symOps P Hs) (h : lose (coreOF symOps P Hs (srt symOps) (Rf symOps P Hs) (RF symOps P Hs (Rf symOps P Hs)) notS) (fun _ => 0) = true) (mde) :
    ¬ Meets (nodeO P Hs true) mde .agg := fun q => by
  rw [fastO _ _ _ law] at h
  obtain ⟨ms, w, r, a, _⟩ := lose_read h mde
  exact Bool.eq_false_iff.1 ((solo_iff fun _ => rfl).2 q _ _ _ _ w ord r) a
theorem agg_lost : ∀ mde, ¬ Meets (nodeO .stdFour (hGap .stdFour false 16400) true) mde .agg :=
  lostO (hGap_law symOps false stdFour_ok 16400 (ord_of ord) (numInj_sym _) nofun) runO
-- on the size clause only; 15 cells pass (16 rows, evaluated)
#guard keep cX 14 && !lose cX (fun _ => 99)
end LedgerRules.ChainCircuits.Variants.EitherOrderNode
#print axioms LedgerRules.ChainCircuits.Variants.EitherOrderNode.agg_lost
