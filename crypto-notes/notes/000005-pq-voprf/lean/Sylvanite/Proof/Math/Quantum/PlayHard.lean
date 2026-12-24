import Sylvanite.Spec.PlayReductions
import Sylvanite.Proof.Math.Protocol.Omu.Ideal
/-! An experiment after KeyGen: a query bound for the whole play, and the game with a real key. -/
open Matrix ENNReal
namespace Sylvanite.Suite
open Privacy Params
variable {S : Suite} (C : S.Play)

theorem Play.play_qbound {n : ℕ} (hA : ∀ k L, (C.after k L).QBound n) (A mat) :
    (C.play A mat).QBound n := by
  refine .sample _ _ _ fun _ => .sample _ _ _ fun seed => .sample _ _ _ fun raw => .sample _ _ _ fun ρ =>
    .sample _ _ _ fun z => .sample _ _ _ ?_
  rintro ⟨_ | π, Lpk⟩
  · exact .pure _ _
  exact .sample _ _ _ fun o => hA ..

/-- The game with a real key. -/
noncomputable def Play.real : PMF Bool :=
  (PMF.uniformOfFintype S.P.MatA).bind fun A => S.keyCoins.bind fun c => C.playKey c.k A (c.pub A)

end Sylvanite.Suite
