import Target.RareB
import Target.RareC
import Orc.Octets
/-! Trees: a uniform function against an injection. -/
namespace MlDsa.Target
open Skel Classical
open Problems (unifT)
open FinSum (FinT univ card)
variable {T V : Type} [FinT T] [FinT V] [Nonempty V] {d k : Nat} {c ε : Rat} {f : (T → V) → Rat}

theorem switchC (v₀ : V) (h : card T ≤ card V) (hk : Tree k c f) :
    (unifT (T → V)).E f ≤ (inj v₀ (univ T) (univ V)).E f + c * (k * (k - 1) / 2 / card V) := by
  have a := tree_switch FinSum.nodup_univ FinSum.mem_univ v₀ hk (univ T) (univ V) 0 FinSum.nodup_univ h rfl
  rw [Nat.mul_zero, Nat.zero_add, tri_cast] at a
  rw [Orc.unifT_fun v₀, Rat.div_def (_ / 2)]
  exact a
end MlDsa.Target
