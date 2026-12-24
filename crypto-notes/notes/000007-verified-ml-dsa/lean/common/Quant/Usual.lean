import Quant.Stmt
/-! The usual registers. -/
namespace MlDsa.Quant
open Skel Skel.Q
open Problems (Y)

def xorY (a b : Y) : Y := fun i => ⟨(a i).val ^^^ (b i).val, Nat.xor_lt_two_pow (n := 8) (a i).isLt (b i).isLt⟩
theorem xor_xor (a b : Y) : xorY (xorY a b) b = a := funext fun i => Fin.ext (by
  show ((a i).val ^^^ (b i).val) ^^^ (b i).val = (a i).val
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero])
/-- A register I that names the points p i, an answer register, and a workspace W. A call maps (i, y, w) to (i, y xor h(p i), w). -/
noncomputable def usual {I W : Type} [FinSum.FinT I] [FinSum.FinT W] (p : I → XQ) (i₀ : I) (w₀ : W) : Reg XQ Y where
  B := I × Y × W
  uB := FinSum.univ (I × Y × W)
  nodup := FinSum.nodup_univ
  all := FinSum.mem_univ
  b0 := (i₀, fun _ => 0, w₀)
  y0 _ := 0
  pt b := p b.1
  act y b := (b.1, xorY b.2.1 y, b.2.2)
  act_act y b := by rw [xor_xor]
  pt_act _ _ := rfl
end MlDsa.Quant
