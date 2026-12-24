import HostLayer.OwnFilesNodeDevice
import HostLayer.OwnFilesQuietLosses
import HostLayer.TagEpochSyncLoss
import HostLayer.EmptyAskSweep
import LedgerRules.EmptyAskRunGap
import LedgerRules.EmptyAskRunEnds
/-! LOST by objN with own files, either disk, both modes. -/
namespace LedgerRules.HostCore
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.SortingForm LedgerRules.ChainCircuits.Late List
open Boxed (ord)
local macro "dials" s:ident : tactic => `(tactic| obtain ⟨_ | _, _ | _, _ | _, _ | _⟩ := $s)
theorem up [ChainCircuits.Stream] {P Hs mde g} (hP : P.Ok) (priv) (h : ¬ QuietG (nodeN P Hs true none) mde g) (n : g ∉ [Game.stateless, .reprove, .bump, .refork] := by decide) :
    ¬ Meets (objN P Hs priv) mde g := (kept (dkM_law hP priv) (devM_law hP priv) n h).2
variable (s : Sw) (mde : Mode) (priv : Bool)
/-- order, delegAll: 16 settings, empty ask or none -/
theorem lost_N [ChainCircuits.Stream] : ∀ H ∈ [S1 s, (Sb s).ended], ¬ Meets (objN s.par H priv) mde .order ∧ ¬ Meets (objN s.par H priv) mde .delegAll := by
  rename_i st
  simp only [forall_mem_cons]
  refine ⟨⟨up s.ok.ok priv (orderNQ (ow1 s) ?_), up s.ok.ok priv (delegNQ (nv s.ok) (fun _ _ => rfl) (QuietNodeDuties.games (ow1 s) mde _ (by decide) nofun) ?_)⟩,
    ⟨up s.ok.ok priv (orderNQ (owE s) ?_), up s.ok.ok priv (delegNQ (nv s.ok) (fun _ _ => rfl) (QuietNodeDuties.games (owE s) mde _ (by decide) nofun) ?_)⟩, nofun⟩ <;>
    obtain ⟨_ | _⟩ := st <;> dials s <;> cases mde <;> kernel_rfl
/-- sync (hard) and syncList: 16 settings, where the wallet has no ask -/
theorem sync_N : ∀ H ∈ [S1 s, (Sb s).ended], ¬ Meets (@objN ⟨false⟩ s.par H priv) mde .sync ∧ ¬ Meets (@objN ⟨false⟩ s.par H priv) mde .syncList := by
  letI : ChainCircuits.Stream := ⟨false⟩
  obtain ⟨l1, d1, -⟩ := (ow1 s).law _ ord; obtain ⟨l2, d2, -⟩ := (owE s).law _ ord
  have a := Boxed.none_Q (mde := mde) (Y := QuietNodeDuties.kind _ _ true none) ord (Variants.lvN.prof none) s.ok.ok s.ok.toLive l1 d1 (by clear d1 d2 l1 l2; dials s <;> decide)
    (by clear d1 d2 l1 l2; dials s <;> cases mde <;> kernel_rfl) fun _ _ _ _ _ _ _ => rfl
  have b := Boxed.none_Q (mde := mde) (Y := QuietNodeDuties.kind _ _ true none) ord (Variants.lvN.prof none) s.ok.ok s.ok.toLive l2 d2 (by clear a d1 d2 l1 l2; dials s <;> decide)
    (by clear a d1 d2 l1 l2; dials s <;> cases mde <;> kernel_rfl) fun _ _ _ _ _ _ _ => rfl
  simp only [forall_mem_cons]
  exact ⟨⟨up s.ok.ok priv a.1, up s.ok.ok priv a.2⟩, ⟨up s.ok.ok priv b.1, up s.ok.ok priv b.2⟩, nofun⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- the same with the EMPTY ask -/
theorem empty_N : ∀ H ∈ [S1 s, (Sb s).ended], ¬ Meets (@objN ⟨true⟩ s.par H priv) mde .sync ∧ ¬ Meets (@objN ⟨true⟩ s.par H priv) mde .syncList := by
  letI : ChainCircuits.Stream := ⟨true⟩
  have a := emptyQ (mde := mde) (ow1 s) (by dials s <;> decide) (by dials s <;> decide) (by dials s <;> decide +kernel)
  have b := emptyQ (mde := mde) (owE s) (by clear a; dials s <;> decide) (by clear a; dials s <;> decide) (by clear a; dials s <;> decide +kernel)
  simp only [forall_mem_cons]
  exact ⟨⟨up s.ok.ok priv a.1, up s.ok.ok priv a.2⟩, ⟨up s.ok.ok priv b.1, up s.ok.ok priv b.2⟩, nofun⟩
theorem agg_N : letI : ChainCircuits.Stream := ⟨true⟩; ¬ Meets (objN .stdFour (hGap .stdFour false 16400) priv) mde .agg ∧ ¬ Meets (objN .stdFour (hQuad .stdFour false false 13 8 16384).ended priv) mde .agg := letI : ChainCircuits.Stream := ⟨true⟩
  ⟨up stdFour_ok priv (aggNQ (hGap_law _ false stdFour_ok _ (ord_of ord) (numInj_sym _) nofun) Fast.runN1true),
   (Nd.duties_end (Sw.quadOk ⟨false, false, true, true⟩ false 16384) ord).elim fun l _ => up stdFour_ok priv (aggNQ l Fast.runNEtrue)⟩
end LedgerRules.HostCore
#print axioms LedgerRules.HostCore.lost_N
#print axioms LedgerRules.HostCore.sync_N
#print axioms LedgerRules.HostCore.agg_N
#print axioms LedgerRules.HostCore.empty_N
