import NistP.Kernel.LateStrict
/-! # The search for unused statements as a loop -/
namespace NistP.Kernel
open Isa.Kernel
open Isa

def deadStep : List (Nat × Stmt) × Nat × List Bool → Option (List (Nat × Stmt) × Nat × List Bool)
  | ([], _) => none
  | ((i, s) :: r, live, acc) =>
    bif Nat.beq (Nat.mod (Nat.shiftRight live i) (Nat.shiftLeft 1 s.width)) 0 then some (r, live, true :: acc)
    else Flat.force (markBits live s.atoms) fun m => some (r, m, false :: acc)

theorem iter_dead : ∀ {l n acc x}, iter deadStep l.length (l, n, acc) = some x → deadBits l n acc = x.2.2
  | [], _, _, _, h => by cases h; rfl
  | (i, s) :: r, n, acc, x, h => by
    simp only [List.length_cons, iter, deadStep, deadBits, Flat.force_eq] at h ⊢
    cases c : Nat.beq (Nat.mod (Nat.shiftRight n i) (Nat.shiftLeft 1 s.width)) 0 <;> rw [c] at h <;> exact iter_dead h

@[kernel_rule] theorem deadBits_rule {l n acc x r} (h : iter deadStep l.length (l, n, acc) = some x) (k : x.2.2 = r) :
    deadBits l n acc = r := k ▸ iter_dead h

kernelize deadStep

end NistP.Kernel
