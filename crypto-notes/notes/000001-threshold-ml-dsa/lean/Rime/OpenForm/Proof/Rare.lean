import Rime.OpenForm.Proof.Face
import Rime.OpenForm.Proof.RareMark
import Rime.OpenForm.Proof.RareWork
import Rime.Proof.Game.RareOf
/-! # The checks on zero outputs change the game only at a rare answer of the hash -/
noncomputable section
namespace Rime.Tie.OpenTie.Outer
open Classical Shared.Games Shared.GamesRime Common Common.Hop Rime.Model Rime.Model.Rarely
section
variable {G : Setting} {T : Signer G} (p : Description G) (seed : Key) (i : Party G)
theorem near_two (a b c d f r) :
    Near (roundZ (T := T) p seed i false (.two a b c d f) (.two r)) (roundZ p seed i true (.two a b c d f) (.two r)) := by
  rw [roundZ, roundZ]
  iterate 6 refine near_then fun _ => ?_
  refine near_then fun ⟨rho, sid⟩ => near_then fun _ => near_then fun _ => Near.bind (near_mapM (fun j => ?_) _) fun _ => ?_
  · refine near_then fun m => ?_
    rcases G.W.kem.enc (r j).1.ek m with ⟨enc, key⟩
    exact near_then fun _ => near_then fun y => near_H fun _ n => near_test nofun (fun _ => hide_ne y n) (Near.refl _)
  · refine near_then fun _ => near_then fun _ => near_then fun _ => near_ite (Near.refl _) ?_
    exact near_H fun _ n => near_H fun ⟨_, _⟩ n' => near_test nofun (fun _ => ⟨n, fun k z => n' ⟨k, z⟩⟩) (Near.refl _)
theorem near_four (a b c d f g j k l m r) : Near (roundZ (T := T) p seed i false (.four a b c d f g j k l m) (.four r))
    (roundZ p seed i true (.four a b c d f g j k l m) (.four r)) := by
  rw [roundZ, roundZ]
  iterate 11 refine near_then fun _ => ?_
  exact near_H fun _ n => near_then fun _ => near_then fun _ => near_test nofun (fun _ => box_ne _ _ n) (Near.refl _)
theorem near_roundZ (a r) : Near (roundZ (T := T) p seed i false a r) (roundZ p seed i true a r) := by
  cases a <;> cases r <;> first | exact near_two .. | exact near_four .. | exact Near.refl _
end
variable {ℓ : Line} {W : World ℓ.n}
theorem alike (y s) : Until Zero (answer (W := W) false y s) (answer true y s) := by
  cases y with
  | deliver m r =>
    rw [answer.eq_def, answer.eq_def]
    dsimp only
    split
    · exact Until.bind (near_roundZ ..) fun _ => Until.refl _
    · exact Until.refl _
  | _ => exact Until.refl _
theorem read_few {Φ : Face (Open.signer ℓ W)} {watch rare n} (m : Φ.Marks watch rare) {β : Type} {p : X (Open.signer ℓ W) β}
    (h : Spent n p) : Law.Calls watch (p.via Φ.text) n := by
  simpa using calls_via (k := 1) h fun z => by simpa using m.count z
theorem rare : Rare := fun ℓ hℓ W w hw k least c A v N b n => by
  obtain ⟨watch, rare, m⟩ := marked hℓ w hw
  have := (steady w).1
  unfold chance game
  refine (until_le watch rare (o := Sum.isLeft) _ (fun x s h => ?_) (fun x s h => ?_) _ _ A).trans (add_le_add le_rfl
    (seldom (by positivity) m.mass (fun x h => ?_) (read_few m work_setup) (fun x s h => ?_)
      (fun a s => read_few m (work_final ..)) b n))
  all_goals rcases x with o | y
  · rfl
  · exact nomatch h
  · exact (h rfl).elim
  · exact Until.via (fun z => (m.link z).imp_right fun ⟨y, u, a, c, d⟩ => ⟨y, u, a, fun r z => ⟨c, d r z⟩⟩) (alike y s)
  · exact hosts w false k least c o
  · exact nomatch h
  · exact (h rfl).elim
  · exact read_few m (work_answer _ y s)
end Rime.Tie.OpenTie.Outer
