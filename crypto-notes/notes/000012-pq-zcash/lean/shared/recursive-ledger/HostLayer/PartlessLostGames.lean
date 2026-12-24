import HostLayer.PartlessNodeDevice
import HostLayer.PartlessQuietLosses
import HostLayer.TagEpochSyncLoss
import HostLayer.PartlessEmptyAsk
/-! LOST by objM, either disk, both modes. -/
namespace LedgerRules.HostCore
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.SortingForm LedgerRules.ChainCircuits.Late List
open Boxed (ord)
local macro "dials" s:ident : tactic => `(tactic| obtain ⟨_ | _, _ | _, _ | _, _ | _⟩ := $s)
theorem upB [ChainCircuits.Stream] {P Hs mde g} (hP : P.Ok) (priv) (h : ¬ QuietG (nodeB P Hs true) mde g) (n : g ∉ [Game.stateless, .reprove, .bump, .refork] := by decide) :
    ¬ Meets (objM P Hs priv) mde g := (kept (dkB_law hP priv) (devB_law hP priv) n h).2
variable (s : Sw) (mde : Mode) (priv : Bool)
/-- order, delegAll: 16 settings, empty ask or none -/
theorem lost_M [ChainCircuits.Stream] : ∀ H ∈ [S1 s, (Sb s).ended], ¬ Meets (objM s.par H priv) mde .order ∧ ¬ Meets (objM s.par H priv) mde .delegAll := by
  rename_i st
  simp only [forall_mem_cons]
  refine ⟨⟨upB s.ok.ok priv (orderBQ (ow1 s) ?_), upB s.ok.ok priv (delegBQ (nv s.ok) (fun _ _ => rfl) (PartlessNodeList.games (ow1 s) mde _ (by decide)) ?_)⟩,
    ⟨upB s.ok.ok priv (orderBQ (owE s) ?_), upB s.ok.ok priv (delegBQ (nv s.ok) (fun _ _ => rfl) (PartlessNodeList.games (owE s) mde _ (by decide)) ?_)⟩, nofun⟩ <;>
    obtain ⟨_ | _⟩ := st <;> dials s <;> cases mde <;> kernel_rfl
/-- sync (hard) and syncList: 16 settings, where the wallet has no ask -/
theorem sync_M : ∀ H ∈ [S1 s, (Sb s).ended], ¬ Meets (@objM ⟨false⟩ s.par H priv) mde .sync ∧ ¬ Meets (@objM ⟨false⟩ s.par H priv) mde .syncList := by
  letI : ChainCircuits.Stream := ⟨false⟩
  obtain ⟨l1, d1, -⟩ := (ow1 s).law _ ord; obtain ⟨l2, d2, -⟩ := (owE s).law _ ord
  have a := Boxed.none_Q (mde := mde) (Y := PartlessNodeList.kind _ _ true) ord Variants.lvN s.ok.ok s.ok.toLive l1 d1 (by clear d1 d2 l1 l2; dials s <;> decide)
    (by clear d1 d2 l1 l2; dials s <;> cases mde <;> kernel_rfl) fun _ _ _ _ _ _ _ => rfl
  have b := Boxed.none_Q (mde := mde) (Y := PartlessNodeList.kind _ _ true) ord Variants.lvN s.ok.ok s.ok.toLive l2 d2 (by clear a d1 d2 l1 l2; dials s <;> decide)
    (by clear a d1 d2 l1 l2; dials s <;> cases mde <;> kernel_rfl) fun _ _ _ _ _ _ _ => rfl
  simp only [forall_mem_cons]
  exact ⟨⟨upB s.ok.ok priv a.1, upB s.ok.ok priv a.2⟩, ⟨upB s.ok.ok priv b.1, upB s.ok.ok priv b.2⟩, nofun⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- the same with the EMPTY ask -/
theorem empty_M : ∀ H ∈ [S1 s, (Sb s).ended], ¬ Meets (@objM ⟨true⟩ s.par H priv) mde .sync ∧ ¬ Meets (@objM ⟨true⟩ s.par H priv) mde .syncList := by
  letI : ChainCircuits.Stream := ⟨true⟩
  have a := emptyBQ (mde := mde) (ow1 s) (by dials s <;> decide) (by dials s <;> decide) (by dials s <;> decide +kernel)
  have b := emptyBQ (mde := mde) (owE s) (by clear a; dials s <;> decide) (by clear a; dials s <;> decide) (by clear a; dials s <;> decide +kernel)
  simp only [forall_mem_cons]
  exact ⟨⟨upB s.ok.ok priv a.1, upB s.ok.ok priv a.2⟩, ⟨upB s.ok.ok priv b.1, upB s.ok.ok priv b.2⟩, nofun⟩
end LedgerRules.HostCore
#print axioms LedgerRules.HostCore.lost_M
#print axioms LedgerRules.HostCore.sync_M
#print axioms LedgerRules.HostCore.empty_M
