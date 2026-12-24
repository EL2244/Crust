import Common.OracleGames.Statement.Base
import Common.Laws
import Common.Prog
/-! # Programs that draw alike

Alike relates two programs whose draws are written in other ways: a draw through a map, a certain draw, and a draw of a
draw. It is kept by bind, map and serve, on either side and in the host, so a reduction whose draws are written with
uniform coins may stand for one that samples from laws. Common.OracleGames.Proof.AlikeLaw shows that it keeps laws and counts, and
Common.OracleGames.Proof.AlikeRule that it keeps the rules of Common.OracleGames.Statement.Rules. -/
noncomputable section
namespace Common
open Classical
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type}

namespace Alike
end Alike
/-- A uniform coin read as a draw is alike a draw of the uniform law. -/
theorem alike_unif (β : Type) [Fintype β] [Nonempty β] :
    Alike (ofCoins (Coin.unif β) : Prog Q R β) (sample (unif β)) := by
  let e := (Fintype.equivFinOfCardEq (Nat.succ_pred_eq_of_pos (Fintype.card_pos (α := β))).symm).symm
  have m : (unif (Fin (Fintype.card β - 1 + 1))).map e = unif β := by
    ext b
    rw [PMF.map_apply, tsum_eq_single (e.symm b) fun i hi => if_neg fun h => hi (by rw [h, Equiv.symm_apply_apply])]
    simp only [Equiv.apply_symm_apply, if_true]
    change PMF.uniformOfFintype _ _ = PMF.uniformOfFintype _ _
    rw [PMF.uniformOfFintype_apply, PMF.uniformOfFintype_apply, Fintype.card_fin,
      Nat.succ_pred_eq_of_pos (Fintype.card_pos (α := β))]
  have := Alike.map (Q := Q) (R := R) (unif (Fin (Fintype.card β - 1 + 1))) e (k := fun i => .ret (e i)) (k' := .ret)
    fun i _ => .ret _
  rw [m] at this
  exact this
/-- A witness: a certain draw and its value are alike and unequal. -/
def AlikeLives : Prop := Alike (.draw (PMF.pure true) .ret : Prog Empty (fun _ => Unit) Bool) (.ret true) ∧
  (.draw (PMF.pure true) .ret : Prog Empty (fun _ => Unit) Bool) ≠ .ret true
theorem alikeLives : AlikeLives := ⟨.sure true _, fun h => by cases h⟩
end Common
