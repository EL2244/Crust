import Ml87.Glaze.SmallPool.Proof.Session.HonestMain
import Ml87.Glaze.Joined.Proof.Runs.Driven
-- At the constants of ML-DSA-87.
/-! # The protocol signs on pools of both families -/
noncomputable section
namespace Glaze.Game.Joined.OnEngine.Squares
open Classical

theorem Served.rename [Cap] {Γ : Setting} {C a T} {B B' : Order Γ} (sv : Served (task (C := C) a T B)) (row : B.row < 256) (blocks : B.blocks < 2 ^ 16) (e : B'.row = B.row) (e' : B'.blocks = B.blocks) :
    Served (task (C := C) a T B') := by
  have o {B : Order Γ} (row : B.row < 256) (blocks : B.blocks < 2 ^ 16) : order (task (C := C) a T B) = B.bare := order_task' (B := B.bare) row blocks rfl
  have b (i) : byte (task (C := C) a T B') i = byte (task (C := C) a T B) i := by rw [byte_number row blocks, byte_number (e ▸ row) (e' ▸ blocks)]
  have q : request (order (task (C := C) a T B')) = request (order (task (C := C) a T B)) := by
    rw [o row blocks, o (B := B') (e ▸ row) (e' ▸ blocks)]
    simp only [request, Order.bare, Order.line, Order.quartets, Order.size, Order.K, e, e']
    congr
  have l : (order (task (C := C) a T B')).line = (order (task (C := C) a T B)).line := by
    rw [o row blocks, o (B := B') (e ▸ row) (e' ▸ blocks)]; exact congrArg Γ.line e
  refine ⟨(show T.card = _ from sv.1).trans (congrArg (·.T') l).symm, ?_⟩
  have := sv.2
  simp only [shapeOf] at this ⊢
  simp only [b, q]; exact this
theorem signs : Signs := fun Γ a r oneKey d Qa Qs kept J last R pos lines spec sound long fits B hl runs row sv =>
  have blocks : J.B.blocks < 2 ^ 16 := by
    have a : J.B.blocks * 2 ≤ J.B.size := Nat.mul_le_mul_left _ ((by decide +kernel : ∀ L ∈ Joined.lines, 2 ≤ L.K) _ (lines.2 _))
    have b := fits.2.1
    omega
  signsDriven Γ _ _ oneKey d Qa Qs kept J last R pos lines spec sound long fits B hl fun _ =>
    plays Γ a r _ _ _ lines runs ((Run.lines_signers _ (lines.2 _)).2.1.trans fits.1.ge) row blocks rfl (sv.rename row blocks rfl rfl)

end Glaze.Game.Joined.OnEngine.Squares
