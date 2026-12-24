import Moulin.Proof.Signer.Whole.Base
import Moulin.Proof.Signer.Whole.LawSpec
open Moulin.Proof.Box
noncomputable section
namespace Moulin.Proof.Up.Gate
open Classical Finset Function Shared.Games Common
open Moulin.Proof.Box (Ora)
open scoped ENNReal

def boxTry (r : Row) (a : Fin 4 → Both Fp) (b : Drawn) (d : Fin 4 → Pair) (i : Fin 4) : Attempt :=
  let x := slice b.1.nonce i; let e := residue r (modP x - a i) (d i); ⟨x, (b.2 i).1.gn, (b.2 i).2, a i, e, d i + e, .made⟩
abbrev Blocks := List (ℕ × (Fin 4 → Attempt))
def addBlocks (k : KeyState) (L : Blocks) : KeyState := { k with tries := { k.tries with blocks := k.tries.blocks ++ L } }
theorem lookup_of_mem {γ : Type} {j : ℕ} {x : γ} : ∀ {L : List (ℕ × γ)}, (j, x) ∈ L → (∀ y, (j, y) ∈ L → y = x) →
    L.lookup j = some x
  | (i, z) :: L, h, h' => by
    by_cases e : j = i
    · subst e; rw [h' z List.mem_cons_self]; simp
    · have e' : (j == i) = false := by simpa using e
      rw [List.lookup_cons, e']
      exact lookup_of_mem ((List.mem_cons.1 h).resolve_left fun h => e (congrArg Prod.fst h))
        fun y hy => h' y (List.mem_cons_of_mem _ hy)
theorem mean_succ {α : Type} {n : ℕ} (μ : Fin (n + 1) → PMF α) (g : (Fin (n + 1) → α) → ℝ≥0∞) :
    avg (each (n + 1) μ) g = avg (μ 0) fun a => avg (each n fun i => μ i.succ) fun v => g (Fin.cons a v) := by
  rw [each]
  simp only [mean_bind', mean_pure']
end Moulin.Proof.Up.Gate
