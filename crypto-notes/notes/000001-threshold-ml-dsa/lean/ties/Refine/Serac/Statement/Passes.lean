import Refine.Serac.Statement.Attempts
import Refine.Serac.Statement.Keygen
import Refine.Serac.Statement.Kits
import Refine.Serac.Statement.Nonces
/-! # The engine takes the programs -/
noncomputable section
namespace Refine.Serac
open Aeneas Aeneas.Std Rust serac Refine.SeedEngine
open Refine.NunatakCores (Serves lists)

/-- **Key generation and batches of attempts have a plan on each row. On one slot, so have nonces and kits,** as the layouts admit them. -/
def Passes : Prop := Words64 → ∀ p t, Row p → Valid t → Serves t p.cores →
  (∃ a, Keygen.program p t = .ok (.Ok a)) ∧ ∀ S A : U32, Chosen p S.val → A.val = everyone p →
    (∀ τ names, τ < T p → names.val ≠ [] → Attempts.Sized p names → ∃ a, Attempts.program p t S A τ (lists names.val) = .ok (.Ok a)) ∧
    (slots p = 1 → ∀ count : Usize, 1 ≤ count.val → (count.val ≤ 128 → ∃ a, Nonces.program p t S A count = .ok (.Ok a)) ∧
      (count.val ≤ 1024 → ∃ a, Kits.program p t S A count = .ok (.Ok a)))

end Refine.Serac
