import Sylvanite.Proof.Math.Uc.QEngine
import Sylvanite.Spec.Uc.QFree
import Sylvanite.Proof.Math.Quantum.OpenDefs
/-!
The updates `nextKeys` and `nextCorrupt` of the key count and the corrupt list, the invariant `Tame` that the
simulator names only corrupt keys, and `lifted_call`, which writes a call of `lifted` as `callOn` of the inner
simulator.
-/
set_option linter.unusedSectionVars false
namespace Sylvanite.Final.Uc.Wrap
open Quantum Model
open Sylvanite.Comp hiding pure
variable {Q O Leak : Type} {R : Q → Type} {S : Scheme Q R Leak} [Fintype O] [Nonempty O] (K : Kit S O)
  {Q' : Type} {R' : Q' → Type} [DecidableEq Q'] [∀ q, Fintype (R' q)] [∀ q, Nonempty (R' q)]
  [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] {M : Reg Q} (X : Final.QSim R R' M Leak) (ω : ∀ x, XR R O x)

local instance : ∀ q, Fintype (XR R O q) := by rintro (q | q) <;> infer_instance
local instance : ∀ q, Nonempty (XR R O q) := by rintro (q | q) <;> infer_instance

def nextKeys : Q ⊕ Final.SimQ → ℕ → ℕ
  | .inr (.key _), n => n + 1
  | _, n => n

def nextCorrupt : Q ⊕ Final.SimQ → ℕ → List ℕ → List ℕ
  | .inr (.corrupt i), n, c => if i < n then i :: c else c
  | _, _, c => c

/-- The simulator names only corrupt keys: `I s n c` after `n` keys, with `c` corrupt. -/
structure Tame (I : X.σ → ℕ → List ℕ → Prop) : Prop where
  init : I X.init 0 []
  sub : ∀ s n c, I s n c → ∀ i ∈ X.corrupt s, i ∈ c
  wake : ∀ s n c, I s n c → (X.wake s).Leaves (I · n c)
  query : ∀ q s n c, I s n c → (X.query q s).Leaves (I · n c)
  call : ∀ q s n c, q.elim (fun _ => True) Asked → I s n c → (X.call q s).Leaves fun o => I o.2 (nextKeys q n) (nextCorrupt q n c)

variable {X} {I : X.σ → ℕ → List ℕ → Prop} (T : Tame X I)

include T
omit T in
theorem lifted_call {M : Model Q R} {W : World Q R O} (X : Final.Simulator M (rom Q' R') Leak) (q s) :
    (lifted (W := W) K X).step (.inr q) s = callOn K (inner (S := S) X) q s := by
  have : ∀ i t l s, permits (S := S) (W := W) X i t l s = permitsOn (inner (S := S) X) i t l s := fun i t l => by
    induction l with
    | nil => exact fun _ => rfl
    | cons n l ih => exact fun _ => congrArg _ (funext fun _ => ih _)
  have lo : lowIdeal (S := S) (W := W) X = lowOn (S := S) (inner (S := S) X) := by
    funext q; cases q <;> rfl
  have co : onInner (W := W) K X = coreOn K (inner (S := S) X) := by
    funext q s; simp only [onInner, coreOn, lo]; congr 2; funext x; cases x <;> rfl
  cases q <;> simp only [lifted, callOn, co, this]
  rfl

end Sylvanite.Final.Uc.Wrap
