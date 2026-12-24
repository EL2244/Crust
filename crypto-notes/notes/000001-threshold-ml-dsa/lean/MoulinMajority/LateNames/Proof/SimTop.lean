import MoulinMajority.LateNames.Proof.SimLink
import MoulinMajority.LateNames.Proof.SimSteps
/-! # The simulation over the ideal signer, with late names -/
open Common.Hop Moulin.Proof.Box MoulinMajority.IdealSigner MoulinMajority.Sim
noncomputable section
namespace MoulinMajority.LateNames
open Classical Shared.Games Moulin.Proof Common Shared.Gauss
open Moulin.Proof.Box (Ora X)
open Moulin.Proof.Up (fixed_bind fixed_map serve_bind)
variable {G : Setup}

theorem sim_runLate (A : Adversary G Win) :
    (simulatorLate G).run A () = (A ()).serve (hostLate (mode Sim.hooks firstCommit)) .init >>= fun r => Sim.last r.1 r.2.2 := by
  have : (simulatorLate G).run A () = aside (simulatorLate G).ν
      (lowered ((A ()).serve (hostLate (mode Sim.hooks firstCommit)) .init >>= fun r => Sim.last r.1 r.2.2)) := by
    rw [lowered, Hop.via_bind, Hop.via_serve]; rfl
  rw [this]
  refine (congrArg (Prod.fst <$> ·) (keeps_lowered _ _ _)).trans ?_
  rw [Functor.map_map]
  exact LawfulFunctor.id_map _
theorem unrollsLate (g : Oracles) (A : Adversary G Win) : fixed g ((idealGame G.caps).play ((simulatorLate G).run A)) true =
    worthLate Task.plan (simMode g) (simPay g) (A ()) (GameState.init.2, []) := by
  let H := hostLate (mode (Sim.hooks (G := G)) firstCommit)
  let B := IdealSigner.answer G.caps (IdealSigner.step G.caps)
  have e : (idealGame G.caps).play ((simulatorLate G).run A) = (A ()).serve (Law.nest H B) (GameState.init, []) >>= fun r =>
      (Sim.last r.1 r.2.1.2).serve B r.2.2 >>= fun y => verdict y.1 y.2 := by
    rw [show (idealGame G.caps).play ((simulatorLate G).run A) = _ from play_on Box.Ora.law _ _ _ _]
    simp only [play, pure_bind, sim_runLate, Law.serve_serve, map_eq_pure_bind, serve_bind, LawfulMonad.bind_assoc, H, B]
    rfl
  rw [e]
  refine (fixed_run g _ (fun o (z : GameState G × List KeyState) =>
    (Sim.last o z.1.2).serve B z.2 >>= fun y => verdict y.1 y.2) (A ()) (GameState.init, [])).trans ?_
  refine (val_embed _ _ _ _ (fun z => (z.1.1, z.1.2, z.2)) (fun x z => ?_) (fun o z => ?_) (A ()) (GameState.init, [])).symm
  · simp only [stepLate, step, StateT.run]
    rw [(boxHom_carries g).answer Task.plan x (z.1.1.late Task.plan x)]
    simp only [boxHom, Law.nest, H, B, hostLate, host, Up.fixed_map, PMF.map_comp]
    rw [show ∀ p : OverIdeal (x.Reply × GameState G), fixed g (p.serve (IdealSigner.answer G.caps (IdealSigner.step G.caps)) z.2) = onBox G g p z.2
      from fun _ => rfl, onBox_map, PMF.map_comp]
    rfl
  · rw [Up.fixed_bind]
    exact (bind_true _ _).symm
theorem cutsLate (g : Oracles) (A : Adversary G Win) : upperLate g (adversaryWins true) A ≤
    worthLate Task.plan (leftMode g) (payOn g State.Split) ((fun _ => ()) <$> A ()) (GameState.init.2, false) +
      worthLate Task.plan (leftMode g) (lined g) (A ()) (GameState.init.2, false) := by
  refine val_split (stepLate Task.plan (leftMode g)) (fun a z => paid g (adversaryWins true) a z.2) (fun a z => lined g a z.2)
    (fun a z => payOn g State.Split a z.2) (fun o z => ?_) (A ()) _
  simp only [paid, payOn, lined]
  by_cases h : z.2.2 = true
  · simp [h]
  · by_cases h' : z.2.1.Split
    · simp only [h, h', if_true, if_false, or_true, add_zero, Bool.false_eq_true]
      exact PMF.coe_le_one _ _
    · simp [h, h']
theorem simulationLate : SimulationLate :=
  fun G g A ok => (cutsLate g A).trans (add_le_add (handsSplitLate g _ ok) ((widesLate g _ _ _ ok).trans
    ((mul_le_mul_right ((sumsLate g _ _ _ ok).trans (mul_le_mul_right ((linksLate G g _ ok).trans_eq (unrollsLate g A).symm) _)) _).trans_eq
      (by rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; rfl))))
end MoulinMajority.LateNames
