import MoulinMajority.Adaptive.Proof.Plan
import MoulinMajority.Adaptive.Static.Proof.Simulation.Roll
/-! # Both games at a fixed table, as values under hosts -/
open Common.Hop Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
namespace MoulinMajority.Adaptive
open Classical Shared.Games Moulin.Proof Common Shared.Gauss
open Moulin.Proof.Box (Ora X)
open Moulin.Proof.Up (fixed_bind fixed_map serve_bind)
variable {G : Setup}

/-- The last step of the simulator. -/
def Sim.close (o : Win) (z : Stand G × Notes G) : OverIdeal Box.Output :=
  if z.1.Counts o then (letI := Bad.of z.1.fallen; Sim.last o z.1.s) else pure ⟨none, []⟩
theorem run_falls (P : Finset (Party G)) (A : Attacker G Win) :
    (simulatorAt G P).run A () = (A ()).serve (Sim.answer P) (.init, ⟨[], []⟩) >>= fun r => Sim.close r.1 r.2 := by
  let _ : Bad := ⟨fun _ => False⟩
  have : (simulatorAt G P).run A () = aside (simulatorAt G P).ν
      (lowered ((A ()).serve (Sim.answer P) (.init, ⟨[], []⟩) >>= fun r => Sim.close r.1 r.2)) := by
    rw [lowered, Hop.via_bind, Hop.via_serve]; rfl
  rw [this]
  refine (congrArg (Prod.fst <$> ·) (keeps_lowered _ _ _)).trans ?_
  rw [Functor.map_map]
  exact LawfulFunctor.id_map _
theorem ends_real (g : Oracles) (A : Attacker G Win) : fixed g ((gameFalls (Stand.wins true)).play A) true =
    Hop.val (realHost g) (fun o z => realPay g o z.1) (A ()) (.init, ()) := by
  let _ : Bad := ⟨fun _ => False⟩
  rw [show (gameFalls (Stand.wins true)).play A = _ from play_on Box.Ora.law _ _ _ A]
  refine (fixed_run g Stand.answer (Stand.wins true) (A ()) Stand.init).trans ?_
  refine (val_embed _ _ _ _ (fun z : Stand G => (z, ())) (fun x z => ?_) (fun a z => ?_) (A ()) Stand.init).symm <;> rfl
theorem ends_sim (g : Oracles) (P : Finset (Party G)) (A : Attacker G Win) :
    fixed g ((idealGame G.caps).play ((simulatorAt G P).run A)) true = Hop.val (simHost g P) (simWin g) (A ()) SimStand.init := by
  let _ : Bad := ⟨fun _ => False⟩
  let B := IdealSigner.answer G.caps (IdealSigner.step G.caps)
  have e : (idealGame G.caps).play ((simulatorAt G P).run A) = (A ()).serve (Law.nest (Sim.answer P) B) ((.init, ⟨[], []⟩), []) >>= fun r =>
      (Sim.close r.1 r.2.1).serve B r.2.2 >>= fun y => verdict y.1 y.2 := by
    rw [show (idealGame G.caps).play ((simulatorAt G P).run A) = _ from play_on Box.Ora.law _ _ _ _]
    simp only [play, pure_bind, run_falls, Law.serve_serve, map_eq_pure_bind, serve_bind, LawfulMonad.bind_assoc, B]
    rfl
  rw [e]
  refine (fixed_run g _ (fun o (z : (Stand G × Notes G) × List KeyState) =>
    (Sim.close o z.1).serve B z.2 >>= fun y => verdict y.1 y.2) (A ()) ((.init, ⟨[], []⟩), [])).trans ?_
  refine (val_embed _ _ _ _ (fun z : (Stand G × Notes G) × List KeyState => (z.1.1, z.1.2, z.2)) (fun x z => ?_) (fun o z => ?_) (A ()) ((.init, ⟨[], []⟩), [])).symm
  · simp only [simHost, boxed, Law.nest, B, Up.fixed_map, PMF.map_comp]
    rfl
  · simp only [simWin, Sim.close]
    split_ifs
    · rw [Up.fixed_bind]
      exact (bind_true _ _).symm
    · symm
      show fixed g (verdict ⟨none, []⟩ z.2) true = 0
      simp [verdict]
      exact (PMF.pure_apply false true).trans (if_neg nofun)
theorem endsFalls : EndsFalls := fun _ g A => ⟨ends_real g A, ends_sim g ∅ A⟩
end MoulinMajority.Adaptive
