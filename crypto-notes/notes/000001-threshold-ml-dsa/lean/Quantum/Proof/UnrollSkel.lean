import Quantum.Proof.Unroll
import Common.Prog
import Common.Laws
import Common.Oracle
/-! # Unroll makes the adversary's classical calls and no other

The new tree adds permutations, each an operation with one outcome, and layers, which the skeleton leaves out. So its
skeleton is alike the old one. -/
noncomputable section
namespace Quantum
namespace Unrolled
open Classical Common Function
variable {Q α : Type} {R : Q → Type} {S : Regs} {V : Type} [Fintype V] [AddCommGroup V] {j : ℕ}

theorem unif_fin_one : unif (Fin 1) = PMF.pure 0 := by
  ext i
  rw [Subsingleton.elim i 0]
  simp [unif, PMF.uniformOfFintype_apply]
/-- An operation with one outcome is a sure draw in the skeleton. -/
theorem skel_step (π : (wide S V j).Basis → (wide S V j).Basis) (k : Tree (wide S V j) Q R α) :
    Alike (step π k).skel k.skel := by
  show Alike (Prog.draw (unif (Fin (0 + 1))) fun _ => k.skel) k.skel
  rw [unif_fin_one]
  exact .sure 0 _
variable (o : Q → Bool) (enc : (x : Q) → R x → V)
theorem skel_nest (x₀ : Q) (l : Finset (Fin S.K)) (f : S.X → Prog Q R S.V) :
    ∀ (n m : ℕ) (k : Tree (wide S V j) Q R α), Alike (nest o enc x₀ l f m n k).skel k.skel
  | 0, _, k => skel_step _ k
  | n + 1, m, k => by
    rw [nest]
    split
    · rename_i h
      exact (skel_step (swap id ⟨m, h⟩) _).trans ((skel_nest x₀ l f n (m + 1) _).trans (skel_step (swap Neg.neg ⟨m, h⟩) _))
    · exact .refl _
theorem skel_unroll (t : Tree S Q R α) : Alike (unroll o enc j t).skel t.skel := by
  induction t with
  | ret a => exact .refl _
  | draw p k ih => exact Alike.draw p fun b _ => ih b
  | ask x k ih => exact .ask x ih
  | act m op k ih => exact Alike.draw _ fun i _ => ih i
  | layer l f k ih =>
    rw [unroll]
    split
    · exact (skel_nest o enc _ l f j 0 _).trans ih
    · exact (skel_step _ _).trans ih
end Unrolled
open Unrolled in
theorem unroll : Unroll := fun _ _ _ V _ _ _ A o _ j _ _ _ enc hi hm hc =>
  ⟨⟨wide A.S V j, beside split 0 A.start, fun i => Unrolled.unroll o enc j (A.tree i)⟩, AddEquiv.refl V,
    (mass_beside split 0 A.start).trans hm, fun i => caps_unroll (hc i), fun i => skel_unroll o enc (A.tree i),
    fun i _ _ t hs => law_unroll hi hs (hc i) A.start t⟩
end Quantum
