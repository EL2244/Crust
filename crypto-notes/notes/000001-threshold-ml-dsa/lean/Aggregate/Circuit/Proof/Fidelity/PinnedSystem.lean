import Aggregate.Circuit.Proof.Fidelity.PinsTie
import Aggregate.Circuit.Statement.Fidelity.Pinned
import Aggregate.Circuit.Statement.Fidelity.StackMeaning
open Aggregate.Iop.Inner

open Classical Finset

namespace Aggregate.Iop.Fidelity.Pinned

open Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Fidelity.Shown Aggregate.Iop.Fidelity.PinsTie Aggregate.Iop.Fidelity.Tie Aggregate.Iop.KeyLists Aggregate.Iop.Compile Aggregate.Iop.CompileOuter
open Aggregate.Iop.Fields (K E4)

def Sizes (y : All.Circuit) (x : Row) : Prop :=
  y.k ∈ [1, 4] ∧ y.c.n + 2 ≤ y.cz ∧ y.cz ≤ y.S.mu ∧ 18 ≤ y.S.m ∧ y.cz + 24 ≤ 911 ∧ y.S.lty = 4 ∧
    y.payload = 36 + 4 * (y.S.mu + y.S.m + 6) ∧ x.pins.n = y.c.n ∧ 2 ^ y.c.n - 16 < 2 ^ 16 ∧
    y.c.coms = 1 + 7 * 2 ^ x.pins.capLog

instance (y : All.Circuit) (x : Row) : Decidable (Sizes y x) := by unfold Sizes; infer_instance

noncomputable def made (nm : Shown.sorts.Dig) (y : All.Circuit) (x : Row) (p : Pin) (L : Terms) :
    System Rest :=
  { pinned := ⟨nm, y.S.mu, y.S.m, y.cz, y.c.n, y.k, p.ly.mu, p.ly.sl, p.ly.cut,
      Stack.keyOf L, univ.filter fun k => ClaimFold.zOf y.S.mu y.S.m y.cz k = none⟩
    kind := kind x, levels := y.height, verify := All.verify77 ops Q.limb y 0
    ran := fun X σ o => Top.runOf X embAlg σ (y.c.top true y.S) (opened σ) o.rest }

theorem class_of {x : Row} (hx : x ∈ classes) {c} (hc : c ∈ pinnedClasses) (h : c.1.n = x.pins.n) :
    c.2 = x.tabs := by
  simp only [pinnedClasses, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases mem_classes hx with rfl | rfl | rfl <;> rcases hc with rfl | rfl | rfl <;>
    first | rfl | exact absurd h (by decide)

theorem clearAt_lt {k i a : ℕ} (hk : Top.clearAt k i = some a) (h16 : k < 16) : a < 2928 := by
  unfold Top.clearAt at hk
  split_ifs at hk with h h' <;> cases hk <;> simp only [mem_Icc] at * <;> omega

end Aggregate.Iop.Fidelity.Pinned
