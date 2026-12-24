import Graupel.Generator.Main
/-! A control: the generator's game can be won by more than the slack of the theorem. Mod 3, in dimension 1, with arcs of
one residue, two queries show two multiples of one secret. -/
noncomputable section
namespace Graupel.Generator.Witness
open Graupel.Generator Common Classical

instance primeThree : Fact (Nat.Prime 3) := ⟨by norm_num⟩

/-- The map that shows the residue itself. -/
def plainMap : Steps 3 1 (ZMod 3) := ⟨0, 3, fun _ => 1, fun c => c.val, by decide, by decide⟩
theorem plainMap_at : ∀ y, plainMap.at y = y := by decide +kernel

/-- Asks twice and tests that both values fit one secret. -/
def twice : Distinguisher 3 0 1 1 1 (ZMod 3) :=
  .ask (0, fun _ => plainMap) fun x => .ask (0, fun _ => plainMap) fun y => .ret (x.2 0 * y.1 0 = y.2 0 * x.1 0)

theorem sum_one {M : Type} [AddCommMonoid M] [i : Fintype (Fin 1 → ZMod 3)] (f : (Fin 1 → ZMod 3) → M) :
    ∑ a, f a = f (fun _ => 0) + f (fun _ => 1) + f (fun _ => 2) := by
  rw [← (Equiv.funUnique (Fin 1) (ZMod 3)).symm.sum_comp]
  exact Fin.sum_univ_three _

theorem pure_true (P : Prop) : ((PMF.pure P) True).toReal = if P then 1 else 0 := by
  by_cases h : P <;> simp [PMF.pure_apply, h]

/-- The advantage is 16/27, and the slack is 1/3. -/
theorem twice_wins : generator twice = 16 / 27 := by
  have pb {α β : Type} (p : PMF α) (f : α → PMF β) : p >>= f = p.bind f := rfl
  have pp {α : Type} (a : α) : (pure a : PMF α) = PMF.pure a := rfl
  simp only [generator, samples_Pr, twice, fresh, pb, pp, PMF.bind_bind, PMF.pure_bind, plainMap_at]
  have real : ∀ (k : Secrets 3 0 1 1) (a b : Fin 1 → ZMod 3), ((a ⬝ᵥ k 0 0) * b 0 = (b ⬝ᵥ k 0 0) * a 0) = True := by
    intro k a b; simp [dotProduct]; ring
  simp only [real, PMF.bind_const, bind_toReal, sum_one, pure_true]
  have two : (2 : ZMod 3) * 2 = 1 := by decide
  have h01 : (0 : ZMod 3) ≠ 1 := by decide
  have h02 : (0 : ZMod 3) ≠ 2 := by decide
  have h12 : (1 : ZMod 3) ≠ 2 := by decide
  simp [sum_one, two, h01, h02, h12, h01.symm, h02.symm, h12.symm]
  norm_num
theorem twice_beats_slack : (1 * 1 : ℝ) / 3 ^ (0 + 1) < generator twice := by rw [twice_wins]; norm_num
end Graupel.Generator.Witness
