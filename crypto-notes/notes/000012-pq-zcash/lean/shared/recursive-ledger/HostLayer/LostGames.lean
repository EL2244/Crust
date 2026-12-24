import HostLayer.QuietLosses
import LedgerRules.AggRunGapSlot
import LedgerRules.AggRunWithEnds
/-! LOST by objA and objB, either disk, both modes: order, delegAll; by objA also syncList (16 settings) and agg (stdFour). -/
namespace LedgerRules.HostCore
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.SortingForm LedgerRules.ChainCircuits.Late List
open Boxed (ord)
local macro "dials" s:ident : tactic => `(tactic| obtain ⟨_ | _, _ | _, _ | _, _ | _⟩ := $s)
variable (s : Sw) (mde : Mode)
theorem quietGap : (∀ g ∈ [Game.order, .delegAll, .syncList], ¬ QuietG (node s.par (S1 s) true none) mde g) ∧ ∀ g ∈ [Game.order, .delegAll], ¬ QuietG (ServiceSetupsGrid.S1 s) mde g := by
  have dl := fun ok => (decl_hGap (o := symOps) (R := s.rows) (ho := ord_of ord) (hn := numInj_sym _) s.ok.ok s.ok.lag).any ok
  have a := viewsQ (em := true) (cap := none) (mde := mde) s.ok.ok s.ok.toLive _ dl (by clear dl; dials s <;> cases mde <;> decide +kernel)
  simp only [forall_mem_cons]
  refine ⟨⟨a.1, deleg_ofQ (nv s.ok) (fun _ _ => rfl) (Nd.live s.ok.ok s.ok.toLive s.ok.lag mde _ (by decide)) ?_,
    fun k => Boxed.Listed.no (fun _ _ _ _ _ _ _ _ _ l e => by cases e; exact Boxed.many l) (Boxed.run_Q (Y := Nd.kind _ _ true none) ord (Variants.lvV.prof none) s.ok.ok s.ok.toLive _ dl ?_ ?_ k), nofun⟩,
    a.2, delegSQ (nv s.ok) (fun _ _ => rfl) ((solo_iff).2 (ServiceSetupsGrid.rec_view s mde _ (by decide)).1) ?_, nofun⟩ <;> clear * - s mde <;> dials s <;> cases mde <;> decide +kernel
theorem quietQuad : (∀ g ∈ [Game.order, .delegAll, .syncList], ¬ QuietG (node s.par (Sb s).ended true none) mde g) ∧ ∀ g ∈ [Game.order, .delegAll], ¬ QuietG (ServiceSetupsGrid.Sb s) mde g := by
  obtain ⟨law, dl, -⟩ := Nd.duties_end (s.quadOk false 16384) ord
  have a := @viewsQ _ _ true none mde endOrd _ s.ok.ok s.ok.toLive law dl (by clear dl law; dials s <;> cases mde <;> decide +kernel)
  simp only [forall_mem_cons]
  refine ⟨⟨a.1, deleg_ofQ (nv s.ok) (fun _ _ => rfl) (Nd.games_end (s.quadOk false _) mde _ (by decide) nofun) ?_,
    fun k => Boxed.Listed.no (fun _ _ _ _ _ _ _ _ _ l e => by cases e; exact Boxed.many l) (Boxed.run_Q (Y := Nd.kind _ _ true none) ord (Variants.lvV.prof none) s.ok.ok s.ok.toLive law dl ?_ ?_ k), nofun⟩,
    a.2, @delegSQ _ _ _ endOrd _ (nv s.ok) (fun _ _ => rfl) ((solo_iff).2 (ServiceSetupsGrid.rec_view s mde _ (by decide)).2) ?_, nofun⟩ <;> clear * - s mde <;> dials s <;> cases mde <;> decide +kernel
variable (priv : Bool)
theorem lost_A : ∀ g ∈ [Game.order, .delegAll, .syncList], ¬ Meets (objA s.par (S1 s) priv) mde g ∧ ¬ Meets (objA s.par (Sb s).ended priv) mde g := fun g m =>
  have L := fun H => dkN_law (Hs := H) s.ok.ok priv; have n : g ∉ [Game.stateless, .reprove, .bump, .refork] := by revert m; cases g <;> decide
  ⟨(kept (L _) (devN_law s.ok.ok (L _)) n ((quietGap s mde).1 g m)).2, (kept (L _) (devN_law s.ok.ok (L _)) n ((quietQuad s mde).1 g m)).2⟩
theorem lost_B : ∀ g ∈ [Game.order, .delegAll], ¬ Meets (objB s.par (S1 s) priv) mde g ∧ ¬ Meets (@objB s.par (Sb s).ended endOrd priv) mde g := fun g m =>
  have n : g ∉ [Game.stateless, .reprove, .bump, .refork] := by revert m; cases g <;> decide
  ⟨(kept (dkL_law s.ok.ok priv) (devL_law s.ok.ok (dkL_law s.ok.ok priv)) n ((quietGap s mde).2 g m)).2,
   letI := endOrd; (kept (dkL_law s.ok.ok priv) (devL_law s.ok.ok (dkL_law s.ok.ok priv)) n ((quietQuad s mde).2 g m)).2⟩
theorem agg_A : ¬ Meets (objA .stdFour (hGap .stdFour false 16400) priv) mde .agg ∧ ¬ Meets (objA .stdFour (hQuad .stdFour false false 13 8 16384).ended priv) mde .agg :=
  have L := fun H => dkN_law (Hs := H) stdFour_ok priv
  ⟨(kept (L _) (devN_law stdFour_ok (L _)) (by decide) (Fast.lost_ofQ (hGap_law _ false stdFour_ok _ (ord_of ord) (numInj_sym _) nofun) Fast.runGap mde)).2,
   (Nd.duties_end (Sw.quadOk ⟨false, false, true, true⟩ false 16384) ord).elim fun l _ => (kept (L _) (devN_law stdFour_ok (L _)) (by decide) (Fast.lost_ofQ l Fast.runE mde)).2⟩
end LedgerRules.HostCore
#print axioms LedgerRules.HostCore.lost_A
#print axioms LedgerRules.HostCore.lost_B
#print axioms LedgerRules.HostCore.agg_A
