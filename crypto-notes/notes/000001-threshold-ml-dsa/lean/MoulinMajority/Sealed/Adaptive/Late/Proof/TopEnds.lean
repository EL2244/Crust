import MoulinMajority.Sealed.Adaptive.Late.Proof.Plan
import MoulinMajority.Adaptive.Proof.TopEnds
/-! # Both games at a fixed table, as values under hosts that take the late names -/
open Common.Hop Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
namespace MoulinMajority.Adaptive.Late
open Classical Shared.Games Moulin.Proof Common Shared.Gauss
open Moulin.Proof.Box (Ora X)
open Moulin.Proof.Up (fixed_bind fixed_map serve_bind)
variable {G : Setup}

/-- The simulator's answers after the late names. -/
def simLate (x : Act G) (z : Stand G × Notes G) : OverIdeal (x.Reply × Stand G × Notes G) := Sim.answer ∅ x (z.1.late x, z.2)
theorem run_late (A : Attacker G Win) :
    (simulatorFallsLate G).run A () = (A ()).serve simLate (.init, ⟨[], []⟩) >>= fun r => Sim.close r.1 r.2 := by
  let _ : Bad := ⟨fun _ => False⟩
  have : (simulatorFallsLate G).run A () = aside (simulatorFallsLate G).ν
      (lowered ((A ()).serve simLate (.init, ⟨[], []⟩) >>= fun r => Sim.close r.1 r.2)) := by
    rw [lowered, Hop.via_bind, Hop.via_serve]; rfl
  rw [this]
  refine (congrArg (Prod.fst <$> ·) (keeps_lowered _ _ _)).trans ?_
  rw [Functor.map_map]
  exact LawfulFunctor.id_map _
theorem ends_realLate (g : Oracles) (A : Attacker G Win) : fixed g ((gameFallsLate (Stand.wins true)).play A) true =
    Hop.val (lateOf (realHost g)) (fun o z => realPay g o z.1) (A ()) (.init, ()) := by
  let _ : Bad := ⟨fun _ => False⟩
  rw [show (gameFallsLate (Stand.wins true)).play A = _ from play_on Box.Ora.law _ _ _ A]
  refine (fixed_run g Stand.answerLate (Stand.wins true) (A ()) Stand.init).trans ?_
  refine (val_embed _ _ _ _ (fun z : Stand G => (z, ())) (fun x z => ?_) (fun a z => ?_) (A ()) Stand.init).symm <;> rfl
theorem ends_simLate (g : Oracles) (A : Attacker G Win) :
    fixed g ((idealGame G.caps).play ((simulatorFallsLate G).run A)) true = Hop.val (lateOf (simHost g ∅)) (simWin g) (A ()) SimStand.init := by
  let _ : Bad := ⟨fun _ => False⟩
  let B := IdealSigner.answer G.caps (IdealSigner.step G.caps)
  have e : (idealGame G.caps).play ((simulatorFallsLate G).run A) = (A ()).serve (Law.nest simLate B) ((.init, ⟨[], []⟩), []) >>= fun r =>
      (Sim.close r.1 r.2.1).serve B r.2.2 >>= fun y => verdict y.1 y.2 := by
    rw [show (idealGame G.caps).play ((simulatorFallsLate G).run A) = _ from play_on Box.Ora.law _ _ _ _]
    simp only [play, pure_bind, run_late, Law.serve_serve, map_eq_pure_bind, serve_bind, LawfulMonad.bind_assoc, B]
    rfl
  rw [e]
  refine (fixed_run g _ (fun o (z : (Stand G × Notes G) × List KeyState) =>
    (Sim.close o z.1).serve B z.2 >>= fun y => verdict y.1 y.2) (A ()) ((.init, ⟨[], []⟩), [])).trans ?_
  refine (val_embed _ _ _ _ (fun z : (Stand G × Notes G) × List KeyState => (z.1.1, z.1.2, z.2)) (fun x z => ?_) (fun o z => ?_) (A ()) ((.init, ⟨[], []⟩), [])).symm
  · simp only [lateOf, simHost, boxed, Law.nest, B, Up.fixed_map, PMF.map_comp]
    rfl
  · simp only [simWin, Sim.close]
    split_ifs
    · rw [Up.fixed_bind]
      exact (bind_true _ _).symm
    · symm
      show fixed g (verdict ⟨none, []⟩ z.2) true = 0
      simp [verdict]
      exact (PMF.pure_apply false true).trans (if_neg nofun)
theorem endsLate : EndsLate := fun _ g A => ⟨ends_realLate g A, ends_simLate g A⟩
end MoulinMajority.Adaptive.Late
