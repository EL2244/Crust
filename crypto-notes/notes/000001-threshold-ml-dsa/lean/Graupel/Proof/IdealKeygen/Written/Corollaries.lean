import Graupel.Proof.IdealKeygen.Corollaries
import Graupel.Proof.IdealKeygen.Opened.Corollaries
import Graupel.Proof.IdealKeygen.Written.Join
import Graupel.Statement.IdealKeygen.WrittenCorollaries
/-! # Graupel after the ideal key generation: standard problems in the bounds for the game on one coin -/
noncomputable section
namespace Graupel.IdealKeygen.Written
open Classical Finset Function Common Common.Threshold
open Graupel.Top (calls_nonneg)
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) (A : IdealKeygen.Adversary F T N)
  {x : Generator.Blocks.Teller → ℝ} {y : Ladder.KeyOnly .rom → ℝ}
set_option exponentiation.threshold 600
attribute [local irreducible] Law.Calls
theorem rises (count : Count) (u : x ∈ generatorTerms) (f : ∀ B, World.rom.nma65 true B ≤ y B) {n ε o : ℝ} (n0 : 0 ≤ n) (e : 0 ≤ ε) :
    let a := count.staying F T N C A + x (count.telling F T N C A); let b := count.factor * y (count.forging F T N C A)
    bound n ε o (count.machinery F T N C A) (count.core F T N C A) ≤ bound n ε o a b ∧
    quantumBound n ε o (count.machinery F T N C A) (count.core F T N C A) ≤ quantumBound n ε o a b := by
  obtain ⟨m, k⟩ := Opened.Solver.named E F T N C A
  obtain ⟨-, r, l, s, c, -⟩ := Opened.signs F T N C A
  obtain ⟨m', k'⟩ := Solver.named E F T N C A
  obtain ⟨-, r', l', s', c', -⟩ := signs F T N C A
  have late := Sizes.claims.2.1 _ _ _ _ o o _ _ _ _ n0 e ((add_nonneg r' l').trans_eq s'.symm) c' le_rfl le_rfl le_rfl
    ((m'.trans (add_right_comm ..)).trans_le (add_le_add le_rfl (Top.generator_term u _ (telling_asks F T N C A))))
    (k'.trans_le (mul_le_mul_of_nonneg_left (f _) (by positivity)))
  cases count
  exacts [Sizes.claims.2.1 _ _ _ _ _ _ _ _ _ _ n0 e ((add_nonneg r l).trans_eq s.symm) c le_rfl le_rfl le_rfl
    ((m.trans (add_right_comm ..)).trans_le (add_le_add le_rfl (Top.generator_term u _ (Opened.telling_asks F T N C A))))
    (k.trans_le ((f _).trans_eq (one_mul _).symm)), late, late]
theorem fromStandard : FromStandard := fun x u => by
  have classical {y : Ladder.KeyOnly .rom → ℝ} (f : ∀ B, World.rom.nma65 true B ≤ y B) : UnforgeableWith x y :=
    fun count E F T N C ε Ω coin A qH M tn n few e ok blind b => (unforgeable count E F T N C ε Ω coin A qH M tn n few e ok blind b).trans
      (add_le_add le_rfl (rises F T N C _ count u f (calls_nonneg _ M) e).1)
  exact ⟨fun _ v => ⟨classical (Top.key_term v), fun count E F T N C ε Ω coin B q d h M tn n few e ok blind caps b =>
    (quantumUnforgeable count E F T N C ε Ω coin B q d h M tn n few e ok blind caps b).trans (add_le_add le_rfl
      (rises F T N C _ count u (Top.key_term v) (add_nonneg (by positivity) (calls_nonneg _ M)) e).2)⟩,
    fun passes pre S low high => classical fun B => Graupel.Ending.toStock B passes pre S low high⟩
end Graupel.IdealKeygen.Written
