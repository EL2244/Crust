import HostLayer.BuiltSlotDesigns
import HostLayer.PartlessNodeDevice
import HostLayer.PartlessQuietLosses
import HostLayer.PartlessEmptyAsk
import HostLayer.TagEpochSyncLoss
import HostLayer.OwnFilesQuietLosses
import HostLayer.EmptyAskSweep
/-! Objects objN (parts) and objM (no parts) with own files (no reads, no service), disk and signD, on the instantiated slot. -/
namespace LedgerRules.HostCore.OwnFileObjects
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.SortingForm LedgerRules.ChainCircuits.Late LedgerRules.ChainCircuits.BuiltSettings List
open Boxed (ord)
local macro "dials" s:ident : tactic => `(tactic| obtain ⟨_ | _, _ | _, _ | _, _ | _⟩ := $s)
variable (s : Sw) (mde : Mode) (priv : Bool)
theorem ow : QuietNodeDuties.Owed s.par (HB s) := ⟨s.ok.ok, s.ok.toLive, open_blt (nv s.ok), fun _ _ _ => ⟨DomainTagNumber.fin, _, .inr (by decide), rfl⟩, fun _ => duties_blt (s.quadOk true _)⟩
theorem upNode [ChainCircuits.Stream] {P Hs mde g} (hP : P.Ok) (priv) (h : ¬ QuietG (nodeN P Hs true none) mde g) (n : g ∉ [Game.stateless, .reprove, .bump, .refork] := by decide) :
    ¬ Meets (objN P Hs priv) mde g := (kept (dkM_law hP priv) (devM_law hP priv) n h).2
theorem upM [ChainCircuits.Stream] {P Hs mde g} (hP : P.Ok) (priv) (h : ¬ QuietG (nodeB P Hs true) mde g) (n : g ∉ [Game.stateless, .reprove, .bump, .refork] := by decide) :
    ¬ Meets (objM P Hs priv) mde g := (kept (dkB_law hP priv) (devB_law hP priv) n h).2
/-- objN: 24 hard games and refork; objM: 25 and refork (private disk: less refee) -/
theorem met_own [ChainCircuits.Stream] (g) (h : g ∉ [.delegAll, .order, .syncList, .sync]) (f : g = .refee → priv = false) :
    (g ≠ .agg → LedgerRules.Met (objN s.par (HB s) priv) mde g) ∧ LedgerRules.Met (objM s.par (HB s) priv) mde g :=
  have n : g ≠ .sync := by rintro rfl; exact h (by decide)
  ⟨fun u => met_of (par s Term symOps :) (all_N (ow s) priv g (by revert h u; clear f n; cases g <;> decide) f) (hasDisk_of (by clear u n f h; dials s <;> cases priv <;> kernel_rfl)) (absurd · n),
   met_of (par s Term symOps :) (all_M (ow s) priv g h f) (hasDisk_of (by clear n f h; dials s <;> cases priv <;> kernel_rfl)) (absurd · n)⟩
theorem games_own [ChainCircuits.Stream] : (Games (objN s.par (HB s) false) mde [.agg, .sync] fun _ W _ o E ms => BuiltFileCheck.calls (QuietNodeDuties.kind s.par (HB s) true none) (BuiltFileCheck.sB s.par s.two 13 8 16384) W o E ((ms.map StrictDevice.reM).map reM)) ∧
    Games (objM s.par (HB s) false) mde [.sync] fun _ W _ o E ms => BuiltFileCheck.calls (PartlessNodeList.kind s.par (HB s) true) (BuiltFileCheck.sB s.par s.two 13 8 16384) W o E ((ms.map StrictDevice.reM).map reM) :=
  ⟨games_at mde (ow s) (BuiltFileCheck.owesB (s.quadOk true _)) (games s mde).2.1, games_atM mde (ow s) (BuiltFileCheck.owesB (s.quadOk true _)) fun W _ o => ⟨wire_blt, par s W o⟩⟩
/-- LOST: order, delegAll (short job) -/
theorem lost_own [ChainCircuits.Stream] : ∀ D ∈ [objN s.par (HB s) priv, objM s.par (HB s) priv], ¬ Meets D mde .order ∧ ¬ Meets D mde .delegAll := by
  rename_i st
  simp only [forall_mem_cons]
  refine ⟨⟨upNode s.ok.ok priv (orderNQ (ow s) ?_), upNode s.ok.ok priv (delegNQ (nv s.ok) (fun _ _ => rfl) (QuietNodeDuties.games (ow s) mde _ (by decide) nofun) ?_)⟩,
    ⟨upM s.ok.ok priv (orderBQ (ow s) ?_), upM s.ok.ok priv (delegBQ (nv s.ok) (fun _ _ => rfl) (PartlessNodeList.games (ow s) mde _ (by decide)) ?_)⟩, nofun⟩ <;>
    obtain ⟨_ | _⟩ := st <;> dials s <;> cases mde <;> kernel_rfl
/-- LOST: sync (hard), syncList; no ask, 16 settings -/
theorem sync_own : ∀ D ∈ [@objN ⟨false⟩ s.par (HB s) priv, @objM ⟨false⟩ s.par (HB s) priv], ¬ Meets D mde .sync ∧ ¬ Meets D mde .syncList := by
  letI : ChainCircuits.Stream := ⟨false⟩
  obtain ⟨l, d, -⟩ := (ow s).law _ ord
  have a := Boxed.none_Q (mde := mde) (Y := QuietNodeDuties.kind _ _ true none) ord (Variants.lvN.prof none) s.ok.ok s.ok.toLive l d (by clear d l; dials s <;> decide)
    (by clear d l; dials s <;> cases mde <;> kernel_rfl) fun _ _ _ _ _ _ _ => rfl
  have b := Boxed.none_Q (mde := mde) (Y := PartlessNodeList.kind _ _ true) ord Variants.lvN s.ok.ok s.ok.toLive l d (by clear a d l; dials s <;> decide)
    (by clear a d l; dials s <;> cases mde <;> kernel_rfl) fun _ _ _ _ _ _ _ => rfl
  simp only [forall_mem_cons]
  exact ⟨⟨upNode s.ok.ok priv a.1, upNode s.ok.ok priv a.2⟩, ⟨upM s.ok.ok priv b.1, upM s.ok.ok priv b.2⟩, nofun⟩
set_option maxRecDepth 100000 in
/-- the same with the EMPTY ask, standard dials -/
theorem empty_own : ∀ D ∈ [@objN ⟨true⟩ .stdFour (HB SettingsGames.stdSetting) priv, @objM ⟨true⟩ .stdFour (HB SettingsGames.stdSetting) priv], ¬ Meets D mde .sync ∧ ¬ Meets D mde .syncList := by
  letI : ChainCircuits.Stream := ⟨true⟩
  have a := emptyQ (mde := mde) (ow SettingsGames.stdSetting) (by decide) (by decide) (by decide +kernel)
  have b := emptyBQ (mde := mde) (ow SettingsGames.stdSetting) (by decide) (by decide) (by decide +kernel)
  simp only [forall_mem_cons]
  exact ⟨⟨upNode stdFour_ok priv a.1, upNode stdFour_ok priv a.2⟩, ⟨upM stdFour_ok priv b.1, upM stdFour_ok priv b.2⟩, nofun⟩
end LedgerRules.HostCore.OwnFileObjects
#print axioms LedgerRules.HostCore.OwnFileObjects.met_own
#print axioms LedgerRules.HostCore.OwnFileObjects.games_own
#print axioms LedgerRules.HostCore.OwnFileObjects.lost_own
#print axioms LedgerRules.HostCore.OwnFileObjects.sync_own
#print axioms LedgerRules.HostCore.OwnFileObjects.empty_own
