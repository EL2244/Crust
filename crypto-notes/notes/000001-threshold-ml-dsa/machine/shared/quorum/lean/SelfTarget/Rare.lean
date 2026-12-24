import SelfTarget.RareB
import SelfTarget.RareC
import Oracle.Octets
/-! Trees: a uniform function against a uniform injection. -/
namespace Threshold.Target
open Skel Classical
open E2E (unifT)
open MM (FinT univ card)
variable {T V : Type} [FinT T] [FinT V] [Nonempty V] {d k : Nat} {c ε : Rat} {f : (T → V) → Rat}

theorem inj_injective (v₀ : V) {ι : T → V} (h : (inj v₀ (univ T) (univ V)).Supp ι) (x x' : T) (e : ι x = ι x') : x = x' :=
  (inj_supp v₀ MM.nodup_univ MM.nodup_univ h).2 x (MM.mem_univ x) x' (MM.mem_univ x') e
theorem switchC (v₀ : V) (h : card T ≤ card V) (hk : Tree k c f) :
    (unifT (T → V)).E f ≤ (inj v₀ (univ T) (univ V)).E f + c * (k * (k - 1) / 2 / card V) := by
  have a := tree_switch MM.nodup_univ MM.mem_univ v₀ hk (univ T) (univ V) 0 MM.nodup_univ h rfl
  rw [Nat.mul_zero, Nat.zero_add, tri_cast] at a
  rw [Orc.unifT_fun v₀, Rat.div_def (_ / 2)]
  exact a
end Threshold.Target
