import RobustTables.Proof.Batches.Over.Until
import RobustTables.Proof.Batches.Over.Engine.Only
import RobustTables.Proof.Batches.Over.Engine.Twin

/-! # A quiet call of the batches over the functionality and over its copy -/
noncomputable section
namespace RobustTables.Batch.Over
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinTables.Run.Frame (Sort' withRounds spread gather naming)
open MoulinTables.Run.Over (nonceX shown kitOf tossOf ownOf)
open MoulinTables.Run.Laws (Fresh nonceFrom kitFrom)
open MoulinTables.Run.Touch (setAt)
open RobustTools (Extra)
open Firm
open scoped ENNReal
open Engine
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : Extra (F.setting C C')} {X : Rules F C C'} {c : Guess F}

/-- One call of the functionality. -/
theorem Engine.step (vs : ValuesShown) (ok : F.Ok) (h : Hashes E) (x : Lower E) (hx : loud x = false) {f f' : (F.setting C C').Func} (S : Sound X f)
    (T : Twin c f f') : Coupled (fun a b => Dead c a.2 ∨ (a.1 = b.1 ∧ After X c f a.2 b.2)) 1 0 (funcHost X h x f) (funcHost X h x f') := by
  obtain ⟨t, st, md, rfl⟩ : ∃ t st md, f' = alt f t st md := ⟨_, _, _, T.same⟩
  rcases x with (u | z) | z
  · cases u with
    | give i n y => exact Coupled.pure (same _ (after S T (move_entry _) T.stand T.made))
    | _ => cases hx
  · show Alike X c f t st md (fun z => h (.inl z)) z
    cases z with
    | hash z => exact alike_hash S T _ z
    | fix k => cases hx
    | points => exact alike_points S T _
    | go i n => exact alike_go S T _ i n
    | name rid v => exact alike_name S T _ rid v
    | «show» rid places => exact alike_show vs ok S T _ rid places
    | enter i n v o => exact alike_enter S T _ i n v o
    | spoil rid => exact alike_spoil S T _ rid
    | judge i n v => exact alike_judge vs ok S T _ i n v
  · exact Coupled.pure (same _ (still S T))

theorem engineStep_of (vs : ValuesShown) : EngineStep := by
  intro p F Y C C' E X N ε J h c z m f f' hz S T
  refine Coupled.map ((run_until (D := Dead c) (Rel := After X c f) (dead_stays h) (fun x s t hx r => ?_) _ (code_calls X z hz m)
    ⟨S, T, (Move.refl f).grows⟩).mono (fun a b r => r.imp_right fun r => ?_) le_rfl le_rfl)
  · exact (Engine.step vs J.frame h x hx r.1 r.2.1).mono
      (fun a b u => u.imp_right fun u => ⟨u.1, u.2.1, u.2.2.1, r.2.2.trans u.2.2.2⟩) le_rfl le_rfl
  · exact ⟨congrArg (·.1) r.1, congrArg (·.2) r.1, r.2⟩

end RobustTables.Batch.Over
