import Block.Proof.Deliver
import Block.Sets.Statement
import Block.Proof.Sharing
import Common.Tools.Mean
/-! # What the parties get on true values, from what they get on zero values

The share of `i₀` moves by the totals, and each dealt point by `vanish` times the dealt values. The pad on the share of `s₁` of
each other honest party `j` moves by `-mv j`, which keeps the distribution of the pads, and the pad of `i₀` by the sum of these. -/
noncomputable section
namespace Block.Sets
open Common Common.Threshold Moulin MoulinUnaided Finset Classical
open MoulinTracked.Signer (noise lines18)
set_option linter.unusedSectionVars false
attribute [local instance] lines18
variable [U : Rules]
variable (bad : ℕ → Prop) (t : Task) (mv : ℕ → Vec 5 Fq)

variable {bad t mv} {sid : ℕ}
theorem extra_shift : (extraLaw sid).map (Extra.shift bad t mv) = (extraLaw sid) := by
  let c : (Fin 127 → Auth) × (Fin 127 → Wide Fq) × (Fin 129 → Pads) := (0, 0, fun r => (0, t.moveAt bad mv r))
  have e := unif_map_equiv (Equiv.subRight c)
  simp only [extraLaw, bind, pure, PMF.map_bind, PMF.pure_map]
  conv_rhs => rw [← e, PMF.bind_map]
  rfl

/-- The draw of a session on totals `x`, as a draw on zero totals that is raised. -/
theorem draw_raise (h : #t.S ≤ 128) (N : Named) (x : Totals) :
    (extraLaw sid).map (deliver bad t N x) =
      (extraLaw sid).map fun u j => (deliver bad t N ⟨0, 0, 0, 0⟩ u j).raise bad t mv x j := by
  conv_lhs => rw [← extra_shift (bad := bad) (t := t) (mv := mv), PMF.map_comp]
  exact congrArg (PMF.map · _) (funext fun u => funext (deliver_raise h N x u))

end Block.Sets
