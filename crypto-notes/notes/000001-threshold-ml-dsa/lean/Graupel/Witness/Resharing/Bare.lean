import Graupel.Proof.Top.LiveWit
import Graupel.Witness.Resharing.BareSpec
import Graupel.Witness.Resharing.Loose
/-! # Graupel across resharing: with no blinds the lists show the errors, proved -/
noncomputable section
namespace Graupel.Reshare.Control
open Classical Finset Function Common Common.Threshold
open Graupel.Control hiding Shape Plays Conf Player round request breaker Won Honestly honest_iff sure_wins plays_breaker won
attribute [local irreducible] rings Model.game

theorem bare : Bare := by
  refine ⟨fun E L kem F C _ S r fits opened later many old new none => chance_one _ fun g => ?_, fun E L kem => ⟨⟨fun _ => 0, fun k x =>
    match x with
    | .base x => (Live.silentPrimitives E).prf k x
    | .draw _ _ .blinds _ => fun _ _ _ => 255
    | .pair .. | .tag _ | .point .. | .capsule .. | .coinKey .. | .stored .. | .draw _ _ .nonce _ | .draw _ _ .bytes _ => 0⟩,
    fun _ _ _ _ _ => sum_eq_zero fun _ _ => (congrArg _ Live.scan_full).trans (mul_zero _)⟩⟩
  rw [game_eqV]
  refine (sure_rings opened).bind fun k m => sure_skip fun κ a _ => (sure_bind (p := Prog.serve _ _ _)).2 ?_
  refine PlaysV.bind (plays_listing later (fun j u => (old j u).1) (fun b n => ?_) m) ?_
  · rcases n with n | n
    · rw [← old_party n.1, seat_old]; exact (old _ n.2).2
    · rw [← new_party n.1, seat_new]; exact new _ n.2
  rintro ⟨_, w⟩ ⟨sh, u, rfl, held⟩
  let s : Scene F := ⟨k, κ, a, S, r, u⟩
  have fit := fits.2 r
  have low : Low (L.t r) s.total := low_sum fun _ _ => low_curve fit.1 _ _
  have zero : s.total 0 = (∑ j ∈ S, lagrange S j • shares κ a j, 0) := by
    simp only [Scene.total, Scene.dealt, curve_zero, Scene.blinds, none _ _ _ _ _, Int.cast_zero]
    exact Prod.ext Prod.fst_sum (Prod.snd_sum.trans (sum_eq_zero fun _ _ => rfl))
  have opens : Reshare.opened (fun s => (w.state s).1) 0 S = ∑ j ∈ S, lagrange S j • shares κ a j :=
    sum_congr rfl fun j _ => congrArg _ (held j)
  show _ = _
  rw [show w.log.pub = _ from sh.pub, opens, ← zero]
  exact (low.lists fit.1 κ.table (s.weights g)).first fit.2.1 fit.2.2 (fun j x => by dsimp only; rw [marked_pos (x.trans_le fit.2.1)]; rfl) 0
end Graupel.Reshare.Control
