import LargeTables.Statement.Engine.Honest
import LargeTables.Proof.Rings.Residues
import LargeTables.Proof.Rings.Shapes

/-! The figures of the bound, block sums of a mix, residues and shapes. -/
set_option exponentiation.threshold 1024
noncomputable section
namespace LargeTables.Proof
open Finset Function Classical SeedEngine

theorem bound_le (G : Setting) (N : Setting.Counts) (n : ℕ) {η : ℝ} (h0 : 0 ≤ η) (c : N.calls ≤ n) (s : N.salts ≤ n) (m : N.names ≤ n) :
    G.bound N η ≤ 3 * (((1 + Fintype.card G.H) * n + n : ℕ) : ℝ) ^ 2 / Fintype.card G.Dg + (n + n) / Fintype.card G.Mac + n * (14 * η) + n * (5 * η) +
      n * (28 * G.spare) := by
  have : 0 ≤ G.spare := sum_nonneg fun _ _ => by positivity
  have st : N.steps ≤ n := le_trans (Nat.le_add_left _ _) c
  have a : N.all G ≤ (1 + Fintype.card G.H) * n + n := Nat.add_le_add (Nat.mul_le_mul_left _ c) s
  unfold Setting.bound
  gcongr

theorem engineNumbers : EngineNumbers := by
  intro G N h d m sp η
  have h0 : 0 ≤ η := by positivity
  refine ⟨fun c s n => (bound_le G N _ h0 c s n).trans ?_, fun c s n => (bound_le G N _ h0 c s n).trans ?_⟩ <;>
  · have h' : (Fintype.card G.H : ℝ) ≤ 256 := by exact_mod_cast h
    simp only [d, m, η]; push_cast; grw [h', sp]; norm_num

theorem ontoBlocks : OntoBlocks := by
  intro H ι Col Row _ _ _ p meet eC eR C' h
  have S {A : Type} [AddCommGroup A] (r : Row) (g : Col → A) :
      ∑ c, (if (eR r).1 = (eC c).1 then p.mix (eR r).2 (eC c).2 else 0) • g c = ∑ c, p.mix (eR r).2 c • g (eC.symm ((eR r).1, c)) := by
    rw [← eC.symm.sum_comp, Fintype.sum_prod_type, sum_eq_single (eR r).1] <;> simp +contextual [eq_comm]
  intro y v hv hq hs
  have := fun i => h (fun r => y (eR.symm (i, r))) (fun c => v (eC.symm (i, c))) (fun c hc => hv _ (by simpa using hc)) (fun r => hq _)
    (fun r => by have := hs (eR.symm (i, r)); dsimp only at this ⊢; rw [S] at this; simpa using this)
  choose x hx hy using this
  refine ⟨fun c => x (eC c).1 (eC c).2, fun c => ?_, fun r => ?_⟩
  · have := hx (eC c).1 (eC c).2; simpa [Pool.Quiet] using this
  · have := hy (eR r).1 (eR r).2; dsimp only at this ⊢; rw [S]; simpa using this

theorem otherRings : OtherRings := ⟨fun _ _ h => exists_residues (h.trans_lt (by decide)), fun _ _ _ k ⟨s⟩ =>
  have : Nontrivial k.P := (algebraMap k.P k.Λ).domain_nontrivial
  k.toRing.exists_shapes s⟩

end LargeTables.Proof
