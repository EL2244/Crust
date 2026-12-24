import Gyre.Unfiltered.NoMessage.End
import Gyre.Unfiltered.Witness.Play4
open Common Common.Coin

noncomputable section
namespace Gyre.Unfiltered.NoMessage
open Classical Gyre.Unfiltered.Witness

def CanBeWon : Prop := Meets guesser 0 0 ∧ 0 < Coin.Pr (real guesser) ∧ 0 < forges (toForger guesser)

theorem hints_zeros (m : Bytes) : decide (Stock.hints (zeros m).h ≤ 55) = true :=
  decide_eq_true (by simp [Stock.hints, zeros])

attribute [local irreducible] setup Coin.unif box

theorem canBeWon : CanBeWon := by
  refine ⟨can_be_won.1, realWith_pos (𝒜 := guesser) (h := fun _ _ => 0)
    (last := fun A rho t f s => do pure ((← wins A rho t f s) && decide (Stock.hints f.h ≤ 55)))
    fun rho tr v => ⟨zeros [], St.init 0, .ret _, ?_⟩, ?_⟩
  · refine Under.bind (a := true) ((verify_zeros rfl rho []).bind (.ret _)) ?_
    rw [hints_zeros]; exact .ret _
  obtain ⟨s1, u1⟩ := Under.total (fun _ _ => 0) (box 5 (-4) 8)
  obtain ⟨s2, u2⟩ := Under.total (fun _ _ => 0) (box 6 (-4) 8)
  obtain ⟨v, u⟩ := setup_under (h := fun _ _ => 0) 0
  refine Under.Pr_pos (h := fun _ _ => 0) ((Under.unif 0).bind ((Under.unif 0).bind (u1.bind (u2.bind
    (Under.bind (a := zeros []) ?_ ?_)))))
  · rw [toForger_eq]
    exact u.bind ((Under.call _).bind (.ret _))
  · have w := verify_zeros (s := St.init 0) (A := 0) (t := Mat.app 0 s1 + s2) rfl 0 []
    rw [Witness.hash_eq rfl] at w
    refine w.bind ?_
    rw [hints_zeros]; exact .ret _

end Gyre.Unfiltered.NoMessage
