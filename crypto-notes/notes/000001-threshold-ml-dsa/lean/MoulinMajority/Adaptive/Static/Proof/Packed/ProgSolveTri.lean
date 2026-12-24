-- Counterpart under static corruption: `MoulinMajority.Proof.Packed.ProgSolveTri`.
import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Shared.Gauss.Hints.HintRing
import Moulin.Model.Window.Defs
import MoulinMajority.Adaptive.Static.Model.CheckTerms
import MoulinMajority.Adaptive.Static.Proof.Packed.Base
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive.Packed.Prog.Solve
open Classical Moulin.Proof
variable {ι : Type} (I : ι → Prop) (cell : ι → Bool × ℕ) (rank : ι → ℕ)

def Agree (n : ℕ) (v v' : Dealt) : Prop := ∀ b k, (∀ j, I j → cell j = (b, k) → rank j < n) → v b k = v' b k
variable {I cell rank}
theorem Agree.mono {n n' : ℕ} {v v' : Dealt} (h : Agree I cell rank n' v v') (hn : n ≤ n') : Agree I cell rank n v v' :=
  fun b k hk => h b k fun j hj e => (hk j hj e).trans_le hn

theorem triangle (g : ι → Dealt → Moulin.Fp) (N : ℕ) (hN : ∀ i, I i → rank i < N) (inj : ∀ i j, I i → I j → cell i = cell j → i = j)
    (hg : ∀ i, I i → ∀ v v', Agree I cell rank (rank i) v v' → g i v = g i v') :
    ∃ fill : Dealt → Dealt, (∀ v v', Agree I cell rank 0 v v' → fill v = fill v') ∧ (∀ v, Agree I cell rank 0 (fill v) v) ∧
      (∀ v i, I i → fill v (cell i).1 (cell i).2 = g i (fill v)) ∧
      ∀ v, (∀ i, I i → v (cell i).1 (cell i).2 = g i v) → fill v = v := by
  let step (v : Dealt) : Dealt := fun b k => if h : ∃ i, I i ∧ cell i = (b, k) then g h.choose v else v b k
  have on (v) (i) (hi : I i) : step v (cell i).1 (cell i).2 = g i v := by
    have h : ∃ j, I j ∧ cell j = ((cell i).1, (cell i).2) := ⟨i, hi, rfl⟩
    simp only [step, dif_pos h]
    rw [inj _ _ h.choose_spec.1 hi h.choose_spec.2]
  have off (v) : Agree I cell rank 0 (step v) v := fun b k hk =>
    dif_neg fun ⟨j, hj, e⟩ => Nat.not_lt_zero _ (hk j hj e)
  have offs (n v) : Agree I cell rank 0 (step^[n] v) v := by
    induction n with
    | zero => exact fun _ _ _ => rfl
    | succ n ih => rw [Function.iterate_succ_apply']; exact fun b k hk => (off _ b k hk).trans (ih b k hk)
  have grow (v v') (h : Agree I cell rank 0 v v') (n) : Agree I cell rank n (step^[n] v) (step^[n] v') := by
    induction n with
    | zero => exact h
    | succ n ih =>
      intro b k hk
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      by_cases e : ∃ i, I i ∧ cell i = (b, k)
      · obtain ⟨i, hi, e⟩ := e
        have a := on (step^[n] v) i hi
        have a' := on (step^[n] v') i hi
        rw [e] at a a'
        rw [a, a']
        exact hg i hi _ _ (ih.mono (Nat.lt_succ_iff.1 (hk i hi e)))
      · have none : ∀ j, I j → cell j = (b, k) → rank j < 0 := fun j hj e' => absurd ⟨j, hj, e'⟩ e
        rw [off _ b k none, off _ b k none]
        exact ih b k fun j hj e' => absurd ⟨j, hj, e'⟩ e
  have same (v v') (h : Agree I cell rank 0 v v') : step^[N] v = step^[N] v' :=
    funext fun b => funext fun k => grow v v' h N b k fun j hj _ => hN j hj
  refine ⟨step^[N], same, offs N, fun v i hi => ?_, fun v hv => Function.iterate_fixed (funext fun b => funext fun k => ?_) N⟩
  · rw [← on _ i hi, ← Function.iterate_succ_apply' step, Function.iterate_succ_apply, same _ _ (off v)]
  · by_cases e : ∃ i, I i ∧ cell i = (b, k)
    · obtain ⟨i, hi, e⟩ := e
      have a := on v i hi
      have a' := hv i hi
      rw [e] at a a'
      exact a.trans a'.symm
    · exact off v b k fun j hj e' => absurd ⟨j, hj, e'⟩ e
end MoulinMajority.Adaptive.Packed.Prog.Solve
