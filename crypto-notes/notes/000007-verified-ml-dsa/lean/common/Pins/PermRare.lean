import Pins.SolverDef
import Complete.Final
import Runs.PermCalls
/-! The bound of completeness over the permutation as a number, and signers that fail it. -/
namespace MlDsa.Pins
open Skel Skel.Q Skel.Dist Signer Signer.Join Sponge

theorem answersP_iff {X : Type} (run : _ → X → Exec) (off a) : AnswersP run off a ↔ ∀ (A : Prog ((Cmd × X) ⊕ PQ) (Ans ⊕ St) Octets) q k n ℓ,
    A.Budget (onCmd fun c => off c.2 c.1 + c.1.isXof) 0 → A.Budget isPerm q → A.Budget (onCmd (·.1.isMake)) k →
    A.Budget (onCmd (·.1.isSign)) n → A.Budget (onCmd (·.1.bytes)) ℓ →
    wins (fun π w c => step (run π c.2) w c.1) {} (fun _ w => .ret (empty w)) A ≤ Test.missP a q k n ℓ := by
  have e : ∀ q k n ℓ, Test.missP a q k n ℓ = Test.miss (4 * q) k n + term (q + a * (k + n) + ℓ / 136) := fun q k n ℓ => by
    simp only [Test.missP, term, Rat.natCast_add (_ + _ + _) 1]; rfl
  simp only [AnswersP, e, Test.miss]
theorem keyless : ∀ l ∈ [[.reply [] []], [.reply [1] [], .fault]],
    ¬ AnswersP (fun _ (_ : Unit) _ _ => .ret l) (fun _ _ => 0) Params.permCalls := fun l m h => by
  have z := h (.ask (.inl (.make, ())) fun _ => .ret []) 0 1 0 0 ⟨Nat.le_refl 0, fun _ => trivial⟩ ⟨Nat.le_refl 0, fun _ => trivial⟩
    ⟨Nat.le_refl 1, fun _ => trivial⟩ ⟨Nat.le_refl 0, fun _ => trivial⟩ ⟨Nat.le_refl 0, fun _ => trivial⟩
  refine absurd (Rat.le_trans (le_of_eq' ?_) z) (show ¬ (1 : Rat) ≤ _ by decide +kernel)
  refine Eq.symm ((E_congr _ (g := fun _ => 1) fun π => (run_pv _ ind _).trans ?_).trans perms_mass)
  simp only [Prog.via, Signer.step, Prog.map, Prog.bind, pv]
  refine (E_congr _ (g := fun _ => 1) fun _ => ?_).trans (mass_unif (Problems.PF.univ_ne (α := Seed) (h := ⟨fun _ => 0⟩)))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl <;> rfl
end MlDsa.Pins
