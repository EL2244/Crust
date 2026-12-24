import Quantum.Statement.Unrolled
import Common.Oracle
import Common.Prog
/-! # Unroll, part one: permutations and operations on larger registers -/
noncomputable section
namespace Quantum.Unrolled
open Classical Common Matrix
variable {Q α σ C : Type} {R : Q → Type} {S S' : Regs}

theorem pull_mulVec (π : S.Basis → S.Basis) (ψ : S.Basis → ℂ) : pull π *ᵥ ψ = fun z => ψ (π z) := by
  funext z
  simp [pull, Matrix.mulVec, dotProduct]
theorem pull_keeps {π : S.Basis → S.Basis} (h : Function.Injective π) :
    ∑ _i : Fin (0 + 1), (pull π)ᴴ * pull π = 1 := by
  have hb : Function.Bijective π := Finite.injective_iff_bijective.1 h
  rw [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  ext a b
  obtain ⟨c, rfl⟩ := hb.2 a
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, pull, Matrix.of_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single c]
  · by_cases e : π c = b
    · simp [e]
    · simp [e, Ne.symm e]
  · intro z _ hz
    have : π c ≠ π z := fun e => hz (h e).symm
    simp [this]
  · simp
theorem law_step (h : (x : Q) → σ → PMF (R x × σ)) (π : S.Basis → S.Basis) (k : Tree S Q R α) (ψ : S.Basis → ℂ) (t : σ) :
    lawWith h ((step π k).shadow ψ) t = lawWith h (k.shadow fun z => ψ (π z)) t := by
  simp only [step, Tree.shadow, lawWith, pull_mulVec]
  exact PMF.bind_const _ _
theorem caps_step {o : Q → Bool} {ok : Prog Q R S.V → Prop} {π : S.Basis → S.Basis} (hπ : Function.Injective π)
    {k : Tree S Q R α} {q d n : ℕ} (hk : k.Caps o ok q d n) : (step π k).Caps o ok q d n :=
  ⟨pull_keeps hπ, fun _ => hk⟩

variable [Fintype C] (e : S'.Basis ≃ S.Basis × C)
theorem sum_split {M : Type} [AddCommMonoid M] (F : S.Basis → C → M) :
    ∑ z : S'.Basis, F (e z).1 (e z).2 = ∑ y, ∑ c, F y c := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv e _ _ fun _ => rfl
theorem mass_beside (c : C) (ψ : S.Basis → ℂ) : mass (beside e c ψ) = mass ψ := by
  unfold mass beside
  rw [sum_split e fun y c' => ‖if c' = c then ψ y else 0‖ ^ 2]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single c] <;> simp +contextual
theorem widen_mulVec (M : Matrix S.Basis S.Basis ℂ) (c : C) (ψ : S.Basis → ℂ) :
    widen e M *ᵥ beside e c ψ = beside e c (M *ᵥ ψ) := by
  funext z
  simp only [Matrix.mulVec, dotProduct, widen, beside, Matrix.of_apply]
  rw [sum_split e fun y c' => (if (e z).2 = c' then M (e z).1 y else 0) * if c' = c then ψ y else 0]
  by_cases hz : (e z).2 = c
  · simp only [hz, if_true]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_eq_single c] <;> simp +contextual
  · simp only [hz, if_false]
    refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun c' _ => ?_
    by_cases h : c' = c
    · subst h; simp [hz]
    · simp [h]
theorem born_widen {m : ℕ} (op : Fin (m + 1) → Matrix S.Basis S.Basis ℂ) (c : C) (ψ : S.Basis → ℂ) :
    born (fun i => widen e (op i)) (beside e c ψ) = born op ψ := by
  simp only [born, widen_mulVec, mass_beside]
theorem widen_square (M : Matrix S.Basis S.Basis ℂ) : (widen e M)ᴴ * widen e M = widen e (Mᴴ * M) := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, widen, Matrix.of_apply]
  rw [sum_split e fun y c => star (if c = (e a).2 then M y (e a).1 else 0) * if c = (e b).2 then M y (e b).1 else 0]
  by_cases hab : (e a).2 = (e b).2
  · simp only [hab, if_true]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_eq_single (e b).2] <;> simp +contextual
  · simp only [hab, if_false]
    refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun c _ => ?_
    by_cases h : c = (e a).2
    · subst h; simp [hab]
    · simp [h]
theorem widen_keeps {m : ℕ} {op : Fin (m + 1) → Matrix S.Basis S.Basis ℂ} (h : ∑ i, (op i)ᴴ * op i = 1) :
    ∑ i, (widen e (op i))ᴴ * widen e (op i) = 1 := by
  ext a b
  have := congrFun (congrFun h (e a).1) (e b).1
  simp only [widen_square, Matrix.sum_apply] at this ⊢
  simp only [widen, Matrix.of_apply]
  by_cases hab : (e a).2 = (e b).2
  · simp only [hab, if_true, this, Matrix.one_apply]
    refine if_congr ⟨fun h1 => e.injective (Prod.ext h1 hab), fun h1 => by rw [h1]⟩ rfl rfl
  · have : a ≠ b := fun h1 => hab (by rw [h1])
    simp [hab, this]
end Quantum.Unrolled
