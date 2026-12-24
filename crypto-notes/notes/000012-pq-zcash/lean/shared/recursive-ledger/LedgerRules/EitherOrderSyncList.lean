import LedgerRules.EitherOrderStandard
import LedgerRules.ServiceLostSyncList
/-! What the either-order node loses: syncList (no service; 16 settings). -/
namespace LedgerRules.ChainCircuits.Variants.EitherOrderNode
open SortingForm Safe Boxed
theorem list_lost (s : Sw) (mde full) : ¬ Meets (nodeO s.par (hGap s.par s.two s.rows) full) mde .syncList := fun k =>
  Listed.no (fun _ _ _ _ _ _ _ _ _ l e => by cases e; exact many l) (run_X (Y := fun _ _ o => X.extO o s.par _ (fun _ => 0) (arch o s.par _) full) ord (lvO full) s.ok.ok s.ok.toLive
    (hGap_law _ _ s.ok.ok _ (ord_of ord) (numInj_sym _) s.ok.lag) (fun _ => (decl_hGap s.ok.ok s.ok.lag).any _)
    (by obtain ⟨_ | _, _ | _, _ | _, _ | _⟩ := s <;> decide) (by obtain ⟨_ | _, _ | _, _ | _, _ | _⟩ := s <;> cases mde <;> cases full <;> decide +kernel) k)
theorem list_lostQuad (s : Sw) (mde full) : ¬ Meets (nodeO s.par (hQuad s.par s.two false 13 8 16384).ended full) mde .syncList := fun k =>
  let ⟨law, dl, _⟩ := Nd.duties_end (s.quadOk false 16384) ord
  Listed.no (fun _ _ _ _ _ _ _ _ _ l e => by cases e; exact many l) (run_X (Y := fun _ _ o => X.extO o s.par _ (fun _ => 0) (arch o s.par _) full) ord (lvO full) s.ok.ok s.ok.toLive law dl
    (by obtain ⟨_ | _, _ | _, _ | _, _ | _⟩ := s <;> decide) (by obtain ⟨_ | _, _ | _, _ | _, _ | _⟩ := s <;> cases mde <;> cases full <;> decide +kernel) k)
theorem wire_end {W} [DecidableEq W] {o : Ops W} {P two cv d m R full} : Wire (nodeO P (hQuad P two cv d m R).ended full W o) :=
  X.wireO (core_wire o P (hQuad P two cv d m R).ended (fun _ => 0) (arch o P _) (hQuad_doc (P := P) (two := two) (cv := cv) (d := d) (m := m) (R := R)))
def kindO (P : Par) (Hs : Hist) (full : Bool) : X.Kind P Hs := fun _ _ o => X.extO o P Hs (fun _ => 0) (arch o P Hs) full
/-- class I: any words, any hash -/
theorem class_one {P two R full} (hP : P.Ok) (pv : P.Live) (hC : 2 ≤ P.C) (hl : two = true → P.lag = 0) (mde) (g : Game) (h : g.classI = true) :
    MeetsAll (nodeO P (hGap P two R) full) mde g 0 (2 ^ 256) 1 fun W _ o E ms => ((kindO P (hGap P two R) full).calls W o E ms).map fun a => .h a.1 a.2 := by
  by_cases q : g ∈ integrity
  · exact (X.meets_X hP (by rw [pv.vt]; rfl) hl (kindO P _ full) (fun _ _ _ => (lvO full).like) mde g (.tail _ q)).all
  refine MeetsK.all fun W _ o E _ ev kn ms w r _ => ?_
  have du := duties_hGap (R := R) (ok := fun _ _ => True) hP pv hl (ord_of ev.ord) ev.num
  cases g
  case faithful => exact no_faithful (lvO full) hP (hGap_sound o two hP R (ord_of ev.ord) ev.num hl) (run_inv r)
  case prune => exact run_prune hP hC _ du.prune du.pub (virtPub_empty pv.vt) kn r
  case canon => exact no_canon ev (run_inv r)
  all_goals first | exact absurd (by decide) q | cases h
end LedgerRules.ChainCircuits.Variants.EitherOrderNode
#print axioms LedgerRules.ChainCircuits.Variants.EitherOrderNode.list_lostQuad
#print axioms LedgerRules.ChainCircuits.Variants.EitherOrderNode.class_one
#print axioms LedgerRules.ChainCircuits.Variants.EitherOrderNode.list_lost
