import NistP.Kernel.Word
import NistP.Small.Check.Way
/-! # Uses of laws, one by one -/
namespace NistP.Kernel.Small
open Isa.Kernel
open Lean Meta NistP.Small

@[kernel_rule] theorem uses_rule {laws parts l h z r} (a : l.zip h = z) (n : Nat.ble l.length h.length = true)
    (k : iter (allStep fun y => y.2.ok laws parts y.1) z.length z = some r) : usesOk laws parts l h = true := by
  replace k := iter_all k
  subst a
  induction l generalizing h with
  | nil => rfl
  | cons x l ih => cases h with
    | nil => cases n
    | cons y h => simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at k; simp only [usesOk, k.1, ih n k.2, Bool.and_self]

/-- Compiled code allocates next to nothing here, so a plan cuts by what steps cost in the kernel. -/
initialize handlers.modify (·.insert ``usesOk fun prove g _ => do
  let some (whole, leave) ← planning.get | return false
  planning.set (some (3000000, leave))
  try for h in ← withReducible (g.applyConst ``uses_rule { newGoals := .all }) do if ← isProp (← h.getType) then prove h
  finally planning.set (some (whole, leave))
  return true)

end NistP.Kernel.Small
