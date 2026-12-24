import RobustTables.Proof.Batches.Over.Local.Par

/-! # Two claims on the simulator of batches -/
noncomputable section
namespace RobustTables.Batch.Over.Near
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinTables.Run.Frame (Sort' withRounds spread gather naming)
open MoulinTables.Run.Over (nonceX shown kitOf tossOf ownOf)
open MoulinTables.Run.Laws (Fresh nonceFrom kitFrom)
open MoulinTables.Run.Touch (setAt)
open RobustTools (Extra)
open Firm
open scoped ENNReal

/-- A quiet call runs alike on both states. -/
def QuietPar : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (E : Extra (F.setting C C')) (X : Rules F C C')
  (z : E.Call) as k k' (u u' : E.Mem × E.Sim), Quiet z → Meet as k k' → Pair as k k' u u' →
  Par NoStart (fun a b => a.1 = b.1 ∧ Pair as k k' a.2 b.2) (code X z u) (code X z u')
/-- So do the steps after a start on a new run. -/
def JoinPar : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (E : Extra (F.setting C C')) (X : Rules F C C')
  j t rid n y as k k' (u u' : E.Mem × E.Sim), X.profile.parse (.inr t) = some y → as j n = none → Meet (put as j n (some (rid, y.prog))) k k' →
  Pair as k k' u u' →
  Par NoStart (fun a b => a.1 = b.1 ∧ Pair (put as j n (some (rid, y.prog))) k k' a.2 b.2) (joinCode X j t rid n u) (joinCode X j t rid n u')

end RobustTables.Batch.Over.Near
