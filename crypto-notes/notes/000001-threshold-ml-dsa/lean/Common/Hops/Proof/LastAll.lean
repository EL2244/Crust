import Common.Hops.Proof.LastLayer
import Common.Hops.Proof.LastUnrollTop
/-! # Unroll at 2 j - 1 calls, for layers, with a witness and a control -/
noncomputable section
namespace Common.Hop
open Last
theorem unrollLast : UnrollLast := Last.unrollLast
theorem lasts : Lasts := Last.lasts unrollLast
/-- A first call y = f, then G at y, whose code holds y: the pair ends by adding at two calls. At one call left, a
routine that does not add its last answer fails. -/
def EndsLives : Prop :=
  Ends (R := fun _ : Option (ZMod 2) => ZMod 2) (G := ZMod 2 × ZMod 2) (fun _ => true) (fun x r => (x.getD r, x.elim 0 fun _ => r))
    (.ask none fun y => .ask (some y) fun z => .ret (y, z)) 2 ∧
  ¬ Ends (R := fun _ : Unit => ZMod 2) (G := ZMod 2) (fun _ => true) (fun _ r => r) (.ask () fun _ => .ret 0) 1
theorem endsLives : EndsLives := by
  refine ⟨⟨rfl, (if_neg (by decide)).mpr ⟨by decide, fun y => ends_add rfl le_rfl 0 fun z => by simp⟩⟩, fun h => ?_⟩
  obtain ⟨b, e⟩ := (if_pos rfl).mp h.2
  have h0 := Prog.ret.inj (e 0); have h1 := Prog.ret.inj (e 1)
  clear e; revert h0 h1; revert b; decide
end Common.Hop
