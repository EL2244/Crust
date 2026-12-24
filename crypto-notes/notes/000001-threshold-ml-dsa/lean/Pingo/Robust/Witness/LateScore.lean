import Pingo.Robust.Witness.LateRun
import Pingo.Robust.Witness.Beside
/-! # A score before the turn -/
noncomputable section
namespace Pingo.Robust.Witness.LateScore
open Common Common.KeyOnly Function Classical JointTest JointTest.Test
open Finset hiding image

variable {T : Test} {a : Turn T} (P : Naming a) (μ : PMF (T.Member → ZMod 512)) {N : Test.Counts} (κ : T.Known) (k : Key)
/-- With a crew of one: name, image, score, turn. -/
def early (A : P.Named) (i : T.Member) (tw : T.Twist) (c : Chal) :
    Prog P.Call P.Answer (Option ℤ × Option (T.Member → ZMod 512)) := do
  Robust.Witness.move P (.name A)
  let _ ← Robust.Witness.move P (.other (.inl (.draw i tw)))
  let v ← Robust.Witness.move P (.other (.inl (.score i c)))
  let t ← Robust.Witness.move P .turn
  pure (v, t)
/-- Witness: the score is answered before the turn, and the turn is still answered. -/
theorem score_before_turn (h : 0 < N.a) (A : P.Named) (i tw c) (hi : T.crew (P.team A 0) = {i}) (hc : Fit c) :
    Prod.fst <$> Prog.serve (P.step μ N κ k) (early P A i tw c) ((fun _ => none, 0), fun _ => none) =
      sample (T.draw κ k (P.team A 0) i tw) >>= fun d => sample (T.score κ k (P.team A 0) i d.1 c) >>= fun s => sample T.coin >>= fun E =>
        sample μ >>= fun x => pure (some (E.1 + s.1), some x) := by
  simp only [early, Robust.Witness.move, Common.serve_seq, Common.serve_call, Naming.step, h, and_self, if_true, pure_bind, Starts, Waits, false_and, or_self, if_false]
  rw [Robust.Proof.route_some (F := id) (z := ({ team := P.team A 0 }, ∅)) (by simp), if_pos ⟨⟨⟨by simp [hi], rfl⟩, id⟩, nofun⟩]
  simp only [act, Test.act, bind_map_left, _root_.map_bind, LawfulMonad.bind_assoc, pure_bind, map_pure, update_self, Option.elim, Common.serve_pure]
  refine congrArg _ (funext fun d => ?_)
  rw [Robust.Proof.route_some (F := id) (z := (Slot.opened k.1.2 { team := P.team A 0 } i tw d, ∅)) (by simp [mark]),
    if_pos ⟨⟨by simp [Slot.opened], rfl, hc⟩, nofun⟩]
  have o : (Slot.opened k.1.2 ({ team := P.team A 0 } : T.Slot) i tw d).toSeen.Others i
      ((Slot.opened k.1.2 ({ team := P.team A 0 } : T.Slot) i tw d).scored · ≠ none) := fun j hj ne => absurd (by simpa [Slot.opened, hi] using hj) ne
  have dr : (Slot.opened k.1.2 ({ team := P.team A 0 } : T.Slot) i tw d).drawn i = some (tw, d) := by simp [Slot.opened]
  simp only [act, Test.act, dr, if_pos o, bind_map_left, _root_.map_bind, LawfulMonad.bind_assoc, pure_bind, map_pure]
  refine congrArg _ (funext fun s => congrArg _ (funext fun E => ?_))
  simp [Slot.opened, hi]

end Pingo.Robust.Witness.LateScore
