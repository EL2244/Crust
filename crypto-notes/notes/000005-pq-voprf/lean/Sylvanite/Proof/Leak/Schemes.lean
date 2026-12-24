import Sylvanite.Spec.Traced.Schemes
import Meta.Fwd
import Meta.Simulate
import Meta.Instrument
import Sylvanite.Gen.Scheme
/-! A generator that meets the contract of Spec/Traced/Schemes.lean. -/
open sylvanite_core sylvanite_core.Shipped Aeneas.Std
namespace Sylvanite.Leak
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
def bytesOf (n : Usize) (f : ℕ → U8) : alloc.vec.Vec U8 := .from ((List.range n.val).map f) (by simp; scalar_tac)

/-- A stream of secret bytes that may be broken. -/
def Rand.stream : Rand where
  Self := (ℕ → U8) × Bool
  inst := ⟨fun r n => .ok (if r.2 then some (bytesOf n r.1) else none, (fun i => r.1 (i + n.val), r.2))⟩
  d := (fun r _ => [.pub [r.2.toNat]], ())
  sd := (fun r n => Sim.next fun v => v.head?.map fun b => (if b = 1 then some (bytesOf n r.1) else none, r), ())
  draw := by
    rintro ⟨f, b⟩ r' n _ rfl a p e
    obtain rfl := Result.ok_injective e
    cases b
    · exact ⟨_, rfl, trivial, trivial⟩
    · exact ⟨_, rfl, lenV.rel (by simp [lenV, bytesOf]), trivial⟩
  marks := by rintro ⟨f, b⟩ n x e; obtain rfl := Result.ok_injective e; cases b <;> rfl

end Sylvanite.Leak
