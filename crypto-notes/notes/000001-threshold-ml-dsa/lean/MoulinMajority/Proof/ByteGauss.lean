import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Shared.Gauss.Hints.HintRing
import Moulin.Model.Window.Defs
import Moulin.Proof.Circuit.Base2
import Moulin.Proof.Circuit.Base4
import MoulinMajority.Model.Bytes.Encoding
open Common Shared Moulin.Sampler
noncomputable section
namespace MoulinMajority.Byte
open Classical Finset Shared.Games Moulin.Proof MoulinMajority
open Moulin.Engine (nth)
open scoped ENNReal

theorem map_fst_unif {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] :
    (unif (A × B)).map Prod.fst = unif A := by
  rw [← PMF.bind_pure_comp, Circuit.Base.uniform_bind_prod]
  simp only [Function.comp, PMF.bind_const, PMF.bind_pure]

theorem marginal {ι κ β : Type} [Fintype ι] [Fintype κ] [Fintype β] [Nonempty β] [inst : Fintype (κ → β)]
    [inst' : Fintype (ι → β)] (e : ι → κ) (he : e.Injective) :
    (@PMF.uniformOfFintype (κ → β) inst _).map (fun s i => s (e i)) = @PMF.uniformOfFintype (ι → β) inst' _ := by
  obtain rfl : inst = Pi.instFintype := Subsingleton.elim _ _
  obtain rfl : inst' = Pi.instFintype := Subsingleton.elim _ _
  let E1 := Equiv.piEquivPiSubtypeProd (fun k => k ∈ Set.range e) (fun _ => β)
  let E2 : (Set.range e → β) ≃ (ι → β) := Equiv.arrowCongr (Equiv.ofInjective e he).symm (Equiv.refl β)
  let E := E1.trans (E2.prodCongr (Equiv.refl _))
  have h : (fun (s : κ → β) i => s (e i)) = Prod.fst ∘ E := rfl
  rw [h, ← PMF.map_comp, Circuit.Base.uniform_map_equiv, map_fst_unif]

theorem integer_range (g : ℕ → Fin 256) : ∀ n, integer ((List.range n).map g) = ∑ j ∈ range n, (g j).val * 256 ^ j := by
  intro n
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, sum_range_succ']
    simp only [integer, List.foldr_cons] at ih ⊢
    rw [ih (g ∘ Nat.succ), mul_sum, pow_zero, mul_one, add_comm]
    refine congrArg₂ _ (sum_congr rfl fun j _ => ?_) rfl
    simp only [Function.comp, pow_succ]; ring

theorem sign_mul (c : Prop) [Decidable c] (z : ℤ) : (if c then -1 else 1) * z = if c then -z else z := by
  split_ifs <;> ring

def gaussOf (v : Fin 16 → Fin 256) : ℤ :=
  let x := ∑ j, (v j).val * 256 ^ j.val
  let size : ℤ := #{k ∈ Icc 1 155 | x / 2 < Moulin.Sampler.c 13.2 155 16 k}
  if x % 2 = 1 then -size else size

theorem draw_eq : draw 13.2 155 16 = PMF.map gaussOf (unif _) := by
  unfold draw
  exact PMF.monad_map_eq_map _ _

end MoulinMajority.Byte
