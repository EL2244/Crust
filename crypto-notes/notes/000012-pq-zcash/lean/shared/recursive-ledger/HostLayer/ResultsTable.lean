import HostLayer.BuiltSlotObjects
import HostLayer.PartlessLostGames
import HostLayer.OwnFilesLostGames
import HostLayer.PublicWordsDisk
import LedgerRules.EmptyAskRunBuilt
import LedgerRules.ThinJobDelegation
import LedgerRules.BuiltSlotSigned
import HostLayer.BuiltSlotAggregation
/-! The table, one theorem: standard dials, the built slot, public disk, device signD, both modes. Every game is met or lost.
    The objects: one whose pool packs show leaves, with no ask; one with no parts and no ask; one with no parts, a private birth read and a list service. All are archive hosts. -/
namespace LedgerRules.HostCore
open LedgerRules.ChainCircuits LedgerRules.SortingForm LedgerRules.ChainCircuits.BuiltSettings
abbrev tabA : Design := @objN ⟨true⟩ .stdFour (HB SettingsGames.stdSetting) false
abbrev tabB : Design := @objM ⟨true⟩ .stdFour (HB SettingsGames.stdSetting) false
abbrev tabC : Design := @objB .stdFour (HB SettingsGames.stdSetting) endOrd false
def Row (D : Design) (lost : List Game) : Prop := ∀ mde g, if g ∈ lost then ¬ Meets D mde g else Met D mde g
theorem Row.of {D lost} (a : ∀ mde, ∀ g ∈ lost, ¬ Meets D mde g) (b : ∀ mde g, g ∉ lost → Met D mde g) : Row D lost := fun mde g => by
  split; exact a mde g ‹_›; exact b mde g ‹_›
theorem table : Row tabA [.agg, .sync, .syncList, .order, .delegAll] ∧ Row tabB [.sync, .syncList, .order, .delegAll] ∧ Row tabC [.order, .delegAll] := by
  letI : ChainCircuits.Stream := ⟨true⟩
  have e := fun mde => OwnFileObjects.empty_own mde false; have l := fun mde => OwnFileObjects.lost_own SettingsGames.stdSetting mde false
  refine ⟨.of (fun mde => ?_) fun mde g h => (OwnFileObjects.met_own SettingsGames.stdSetting mde false g (by revert h; cases g <;> decide) fun _ => rfl).1 (by revert h; cases g <;> decide),
    .of (fun mde => ?_) fun mde g h => (OwnFileObjects.met_own SettingsGames.stdSetting mde false g (by revert h; cases g <;> decide) fun _ => rfl).2,
    .of (fun mde => (OwnFileObjects.lost SettingsGames.stdSetting mde false).2) fun mde g h => (OwnFileObjects.met SettingsGames.stdSetting mde false g fun _ => rfl).2 (by revert h; cases g <;> decide)⟩ <;>
    simp only [List.forall_mem_cons]
  · exact ⟨(duties_blt (Sw.quadOk SettingsGames.stdSetting true 16384) Boxed.ord).elim fun w _ => up stdFour_ok false (Late.aggNQ w Fast.runNB),
      (e mde _ (.head _)).1, (e mde _ (.head _)).2, (l mde _ (.head _)).1, (l mde _ (.head _)).2, nofun⟩
  · exact ⟨(e mde _ (.tail _ (.head _))).1, (e mde _ (.tail _ (.head _))).2, (l mde _ (.tail _ (.head _))).1, (l mde _ (.tail _ (.head _))).2, nofun⟩
/-- the r = 1 ideal of either order, short job, no disk, S1: 28 met, delegAll lost -/
theorem table_he (s : Sw) (mde) : let D := nodeHE s.par (S1 s) true false; (∀ g ∉ [Game.stateless, .delegAll], Met D mde g) ∧ ¬ Meets D mde .delegAll :=
  have sm : s.par.maxN < 32768 := by obtain ⟨_ | _, _, _, _⟩ := s <;> exact (by decide : 4095 < 32768)
  have a := fun g (h : g ≠ .delegAll) => Variants.CoreGames.node_B (R := s.rows) (em := true) (full := false) (mde := mde) sm s.ok.ok s.ok.toLive s.ok.lag g (absurd · h)
  ⟨fun g h => ⟨params s Term symOps, a g (by revert h; cases g <;> decide), by cases g <;> first | trivial | exact a _ (by decide) | exact absurd (by decide) h⟩, (Late.deleg_lostB s mde).1⟩
end LedgerRules.HostCore
#print axioms LedgerRules.HostCore.table
#print axioms LedgerRules.HostCore.table_he
