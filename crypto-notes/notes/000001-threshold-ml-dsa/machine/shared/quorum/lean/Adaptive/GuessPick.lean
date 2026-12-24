import Adaptive.Guess
import Adaptive.Stmt
/-! Three picks. -/
namespace Threshold.Moulin.Guess
open Classical
open E2E (upd)

/-- The sublists of at most k parties. -/
def picks : List Nat → Nat → List (List Nat)
  | [], _ => [[]]
  | _ :: _, 0 => [[]]
  | a :: l, k + 1 => picks l (k + 1) ++ (picks l k).map (a :: ·)
def families (W : Num → Com) : List Num → List Sets
  | [] => [fun d => (W d).bad]
  | d :: D => (picks (List.range (W d).N) (W d).spare).flatMap fun b => (families W D).map fun β =>
      upd β d (b ++ (List.range (W d).N).filter (· ∈ (W d).bad))
/-- Parties of β are corrupted at any time, and all of β counts as corrupt; the play ends with the parties of a family in L; parties are corrupted freely in D. -/
noncomputable def within (β : Sets) : Pick := ⟨fun _ => True, fun α => if ∀ d, α d ⊆ β d then some β else none, [β]⟩
noncomputable def among (W : Num → Com) (L : List Sets) : Pick :=
  ⟨fun _ => True, fun α => if ∃ β ∈ L, ∀ p, Honest (fixed W α) p ↔ Honest (fixed W β) p then some α else none, L⟩
def free (W : Num → Com) (D : List Num) : Pick := ⟨(· ∈ D), some, families W D⟩
end Threshold.Moulin.Guess
