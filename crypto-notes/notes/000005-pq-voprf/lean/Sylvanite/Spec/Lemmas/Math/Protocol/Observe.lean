import Sylvanite.Spec.Math.Protocol.Bytes.KidOmu
import Sylvanite.Spec.Math.Protocol.Closed
/-! What `retryN` returns, a single attempt can return. -/
open PMF ENNReal
namespace Sylvanite
open Privacy
open Sylvanite.Comp hiding pure bind

namespace Suite
open Params
variable {S : Suite} {α : Type}
namespace Dummy

theorem mem_retryN {Q : Type} {R : Q → Type} {H : ∀ q : Q, R q} {c : Comp Q R (Option α)} {m n a}
    (h : (n, some a) ∈ ((retryN c m).eval H).support) : some a ∈ (c.eval H).support :=
  mem_eval_retry (n := m) (by
    rw [retry_eq_retryN, eval_map, mem_support_map_iff]; exact ⟨_, h, rfl⟩)

end Dummy
end Suite
end Sylvanite
