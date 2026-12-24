import NistP.SmallBase.Asm.Lemmas
/-! # Lists of operations -/
namespace NistP.SmallBase.Asm
open Isa Isa.Core Isa.X86 Isa.Sym NistP.Word

theorem ops_sat {F : Calls} {σ} (g : Nat → Stmt) (w : ∀ k, (g k).width = 1) : ∀ (l : List Nat) (i : Nat), Sat F σ i (l.map g) →
    ∀ k (h : k < l.length), (g l[k]).Sat F σ (i + k)
  | a :: r, i, s, 0, _ => s.1
  | a :: r, i, s, k + 1, h => by
    have := ops_sat g w r _ s.2 k (by simpa using h)
    rwa [w, Nat.add_assoc, Nat.add_comm 1] at this

theorem ops_wf (g : Nat → Stmt) (n : Nat) : ∀ (l : List Nat) (i : Nat), n ≤ i → (∀ k ∈ l, (g k).atoms.all (·.lt n) = true) →
    wfBody i (l.map g) = true
  | [], _, _, _ => rfl
  | a :: r, i, hi, h => by
    simp only [List.map_cons, wfBody, Bool.and_eq_true]
    refine ⟨List.all_eq_true.2 fun x hx => ?_, ops_wf g n r _ (by omega) fun k hk => h k (.tail _ hk)⟩
    have := List.all_eq_true.1 (h a (.head _)) x hx
    cases x <;> simp only [Atom.lt, decide_eq_true_eq] at this ⊢; omega

end NistP.SmallBase.Asm
