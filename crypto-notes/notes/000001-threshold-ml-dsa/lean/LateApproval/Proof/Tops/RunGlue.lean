import LateApproval.Proof.Tops.Glue
import MoulinTables.Proof.Engine.Runs.Joined
import MoulinTables.Proof.Sampled.Wire
import MoulinTables.Proof.Sampled.Chains

/-! # From the game around the engine to the bound -/
noncomputable section
namespace LateApproval.Three.Run
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting
open MoulinTables MoulinTables.Run MoulinTables.Run.Frame
open MoulinTables.Sampled MoulinTables.SampledWire
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f}

theorem play_along {Q Z β W : Type} {A : Q → Type} {B : Z → Type} (s : Shares → PMF Pair) (N : ℕ) (E : Ports F C C' Q A Z β B) (first : Key → PMF W)
    {T : Book p → Bytes → Prop} {ν : Notion} {P : W → Announcer p (Turn.Reply (F := F) (C := C) (C' := C') β B) (Bytes × Sig)}
    (h : ∀ key υ w, Leaves (fun r => T r.2.desk.book r.1.1.1 → Excused C r.2.desk.book r.1.2 r.1.1.1 ν) (played s N E key υ (door.gated (P w)))) :
    Along (· → ·) (play s N E first ν P) (playBut s N E first T fun w => door.shut (P w)) := by
  have e (key υ w) : played s N E key υ (door.shut (P w)) = (fun r => (r.1.1, r.2)) <$> played s N E key υ (door.gated (P w)) := serve_map ..
  simp only [play, playBut, e]
  exact .aside _ <| .aside _ <| .same _ fun key => .same _ fun w => .same _ fun υ => (Along.image (h key υ w) _).bind
    fun ⟨⟨⟨_, _⟩, _⟩, _⟩ _ ⟨e, e'⟩ => by cases e'; exact .last _ e

theorem unforgeable_from (holds : Holds) (core : CoreLate) (tr : Wire.Translates) (batches : ToBatches) : Unforgeable := by
  intro p F C C' X N ν P k h h' h'' m b ε J cap hν hP m' A
  have g := Along.envPr (real X.profile) (play_along (exactNoise 17 p.dev · 0) N (F.mailPorts C C') (fun _ => pure ()) (T := SignedLate C) (ν := ν)
    (P := fun _ => P) fun key υ _ => Ends.mono (holds p F C C' _ N key υ _ P) fun _ k => k.excused hν)
  have a := (batches p F C C' X N _ k h h' h'' m b ε (reads_late (C := C)) J).1 _ hP
  have c := Wire.late_le core tr J.profile J.rings J.sets.2 C'.2 cap (joinedCalls p F C C' X _ _ h h' h'' m b hP)
  refine within cap ENNReal.toReal_nonneg (g.trans (a.trans ?_))
  rw [add_assoc]
  exact add_le_add le_rfl c

theorem chained_from (holds : Holds) (core : CoreLate) (tr : Wire.Translates) (batches : ToBatches) (shown : Wire.Shown) : Chained := by
  intro p F C C' X N ν d P k h h' h'' m b ε a J fit dev cap hν hP m' A
  have g := Along.envPr (real X.profile) (play_along (drawn 17 d) N (F.mailPorts C C') (fun key => maskedKey key.2) (T := SignedLate C) (ν := ν)
    (P := P) fun key υ w => Ends.mono (holds p F C C' _ N key υ _ (P w)) fun _ k => k.excused hν)
  have e := (batches p F C C' X N _ k h h' h'' m b ε (reads_late (C := C)) J).2 (drawn 17 d) _ hP
  have calls (w) := joinedCalls p F C C' X _ _ h h' h'' m b (hP w)
  have c : A.Calls h h' m' :=
    ⟨calls_moving _ (fun _ _ _ => rfl) (calls_feigning fun w => (calls w).1), calls_moving _ (fun _ _ _ => rfl) (calls_feigning fun w => (calls w).2.1),
      calls_moving _ (fun _ _ _ => rfl) (calls_feigning fun w => (calls w).2.2)⟩
  have wide := devs_ge J.profile
  have under : Under 17 p.dev (drawn 17 d) (roundings 17) _ := dev ▸ chainNoise .three d fit (dev ▸ wide.1) (dev ▸ wide.2)
  have l := (within cap ENNReal.toReal_nonneg (Wire.late_le core tr J.profile J.rings J.sets.2 C'.2 cap c)).2 a
  exact g.trans (e.trans (add_le_add le_rfl (join_le cap (shown p F.R C C'.1 N _ _ _ _ _ reads_late under) ENNReal.toReal_nonneg l)))

end LateApproval.Three.Run
