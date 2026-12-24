import Cost.Statement.Ladder
/-! # Two controls on prices

The controls on steps hold for any library, or for code with no subroutine, and they feed the machine lists of bits. So they see neither
a library that lends a solver nor arithmetic on long numbers at one step. -/
noncomputable section
namespace Cost.Controls
open Classical Common Val
/-- **The ladder's library lends coins alone.** Each subroutine gives 0, and each draw is a uniform number up to a bound that the input names and whose bits the fee pays. -/
def Coins : Prop := ∀ (O : Ladder.Oracles) j u, O.library.box j u = pure (num 0) ∧ ∃ n : ℕ, (n = u.snd.nat ∨ n + 1 = 2 ^ u.snd.nat) ∧
  O.library.law j u = (unif (Fin (n + 1))).map (fun x => num x.val) ∧ n.size ≤ O.library.fee j u
/-- **Arithmetic is paid by bits.** Each operation on two numbers pays more than their bits, and a product, quotient or remainder pays the product of their lengths. -/
def Operands : Prop := ∀ x y : ℕ, (∀ o, o ≠ .get → o ≠ .put → x.size + y.size < (Op.run o (num x) (num y)).2) ∧
  ∀ o ∈ [Op.mul, .div, .mod], x.size * y.size < (Op.run o (num x) (num y)).2
end Cost.Controls
