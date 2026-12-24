import Coordinator.DMain
import Coordinator.DFast
import Coordinator.DShut
/-! The further claims on the specification. -/
namespace Threshold.Moulin.Out
open E2E hiding Head PartySlot
open MM hiding upd
open E2E.RO Fields Spec Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast

theorem holds2 : Holds2 := by
  intro o U s hon X P b l B t cm nd kp hX
  have F := face B
  have c := calm_of B cm
  obtain ⟨_, G⟩ := faceD B
  obtain ⟨f, L⟩ := link_run (X := X) F l
  replace L := L c
  have S := shut_run (X := X) F G l c kp
  have W := fun x hX wd hh hb => fast_run (X := X) (b := x) F hX wd hh hb l c
  obtain ⟨-, -, -, t4⟩ := told_facts F.sheet f
  unfold t at kp hX ⊢
  clear cm c t
  generalize tru o U s hon P b = V at *
  generalize l.foldl (Pit.move o U s hon X) (.start s P) = r at *
  have ne : r.told.getD 2 0 ≠ 0 ∨ 0 < r.full → _ := fun y => t4.resolve_left fun z => by rw [z.1, z.2.1] at y; simp at y
  have cr := fun i m => (L.2 i (hX i m).1 (hX i m).2.1).crew kp m
  have ac : ∀ i ∈ X, V.act i := fun i m => (cr i m).2.2.resolve_right fun y => by rw [(hX i m).2.2] at y; cases y.1
  refine ⟨fun y i m => ?_, fun wd => ?_⟩
  · have z := S ((ne (.inl y)).2.2.1.1 y) i m (ac i m)
    rw [(hX i m).2.2] at z
    exact z
  have W := fun x hh hb => W x ⟨nd, Nat.lt_of_lt_of_le F.sheet.f.2.2.1 wd.1, fun i m => ⟨(hX i m).1, (hX i m).2.1⟩⟩ wd hh hb
    ⟨kp, fun u m => ⟨pg_named L.1 (hX u m).1 (hX u m).2.1, (cr u m).1, fun i hi => pg_deny F f.wf L.1 (ac i hi) ⟨(hX u m).1, (hX u m).2.1⟩⟩⟩
  refine ⟨fun a y => (ne (.inr (by omega))).2.2.1.2 ((W true (fun i m => (hX i (a m)).2.1) (fun _ => a) (Nat.succ_le_succ y)).2 a), fun a y => ?_⟩
  obtain ⟨a0, a1, -, -, a4⟩ := ne (.inr (by omega))
  obtain ⟨w1, w2⟩ := (W false a nofun y).1
  rw [List.headD_eq_head?_getD, a0]
  exact ⟨a1.2 w1, w2.imp_right fun z k hk m => (a4 k hk).2 (z _ m)⟩
end Threshold.Moulin.Out
