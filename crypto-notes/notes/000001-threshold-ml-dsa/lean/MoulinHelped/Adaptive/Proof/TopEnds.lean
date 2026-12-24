import MoulinHelped.Adaptive.Proof.Plan
import MoulinHelped.Adaptive.Static.Proof.Simulation.Roll
/-! # Both games at a fixed table, as values under hosts -/
open Common.Hop Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive
open Classical Shared.Games Moulin.Proof Common Shared.Gauss
open Moulin.Proof.Box (Ora X)
open Moulin.Proof.Up (fixed_bind fixed_map serve_bind)
variable {G : Setup}

/-- The last step of the simulator. -/
def Sim.ending (o : Win) (z : Stand G × Notes G) : OverIdeal Box.Output := letI := Bad.of z.1.fallen; Sim.last o z.1.s
/-- The payoff of this step, whether or not the output counts. -/
def simAll (g : Oracles) (o : Win) (z : SimStand G) : ENNReal := letI := Bad.of z.1.fallen
  avg (onBox G g (Sim.last o z.1.s) z.2.2) fun r => fixed g (verdict r.1 r.2) true
theorem run_falls (P : Finset (Party G)) (A : Attacker G Win) :
    (simulatorAt G P).run A () = (A ()).serve (Sim.answer P) (.init, { coins := [], moved := [] }) >>= fun r => Sim.ending r.1 r.2 := by
  let _ : Bad := ⟨fun _ => False⟩
  have : (simulatorAt G P).run A () = aside (simulatorAt G P).ν
      (lowered ((A ()).serve (Sim.answer P) (.init, { coins := [], moved := [] }) >>= fun r => Sim.ending r.1 r.2)) := by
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
    fixed g ((idealGame G.caps).play ((simulatorAt G P).run A)) true = Hop.val (simHost g P) (simAll g) (A ()) SimStand.init := by
  let _ : Bad := ⟨fun _ => False⟩
  let B := IdealSigner.answer G.caps (IdealSigner.step G.caps)
  have e : (idealGame G.caps).play ((simulatorAt G P).run A) = (A ()).serve (Law.nest (Sim.answer P) B) ((.init, { coins := [], moved := [] }), []) >>= fun r =>
      (Sim.ending r.1 r.2.1).serve B r.2.2 >>= fun y => verdict y.1 y.2 := by
    rw [show (idealGame G.caps).play ((simulatorAt G P).run A) = _ from play_on Box.Ora.law _ _ _ _]
    simp only [play, pure_bind, run_falls, Law.serve_serve, map_eq_pure_bind, serve_bind, LawfulMonad.bind_assoc, B]
    rfl
  rw [e]
  refine (fixed_run g _ (fun o (z : (Stand G × Notes G) × List KeyState) =>
    (Sim.ending o z.1).serve B z.2 >>= fun y => verdict y.1 y.2) (A ()) ((.init, { coins := [], moved := [] }), [])).trans ?_
  refine (val_embed _ _ _ _ (fun z : (Stand G × Notes G) × List KeyState => (z.1.1, z.1.2, z.2)) (fun x z => ?_) (fun o z => ?_) (A ()) ((.init, { coins := [], moved := [] }), [])).symm
  · simp only [simHost, boxed, Law.nest, B, Up.fixed_map, PMF.map_comp]
    rfl
  · simp only [simAll, Sim.ending]
    rw [Up.fixed_bind]
    exact (bind_true _ _).symm
theorem endsFalls : EndsFalls := fun _ g A => ⟨ends_real g A, le_of_le_of_eq (Up.mean_mono _ fun r _ => by
  show simWin g _ _ ≤ simAll g _ _
  unfold simWin simAll; split_ifs; exacts [le_rfl, zero_le]) (ends_sim g ∅ A).symm⟩
end MoulinHelped.Adaptive
