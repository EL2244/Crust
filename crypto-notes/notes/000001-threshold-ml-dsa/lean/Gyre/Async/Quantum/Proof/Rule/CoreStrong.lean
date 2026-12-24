import Gyre.Async.Proof.Strong.Carry
import Gyre.Async.Quantum.Proof.Rule.CoreTrade
open Common
noncomputable section
namespace Gyre.Async.Rule
open Gyre.Async.Arith Gyre.Async Gyre.Async.Base Gyre.Async.Game Gyre.Async.Coupling Classical
variable {L : Type} [Field L] [Algebra Fq L] {I : Idx L} {E : Coupling.Env L}

theorem simL_swap (z : Wide I) (x : Call₂ (V L)) (g : Rec L × Strong.Sent × Coupling.ISt) :
    Strong.simL E (swap E z).1 x g =
      if Hid E z.1 x then (fake (third z.2) x, g) else Strong.simL E z.1 x g := by
  unfold Strong.simL
  rw [swap_answer]
  split_ifs <;> rfl
theorem side_mark [Fintype L] (hE : E.Fit) : Side (I := I) E (Strong.simL E) (rec0, [], ist0)
    (fun ω f σ => Strong.Forged E.p E.u ω.H (E.c ω) σ f)
    fun ω f z => (Strong.mark E.p E.u ω.H z.1 z.2.1 f).ct ≠ [] where
  trade := simL_swap
  still _ _ _ := Iff.rfl
  carry _ _ _ _ _ f hp hF hL e h := Strong.carry hE hp hF hL ⟨f, e, h⟩
end Gyre.Async.Rule
