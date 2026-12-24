import Graupel.Keygen.Whole.Proof.Read
/-! # Key generation: the map φ on the secrets that the engine makes -/
noncomputable section
namespace Graupel.Keygen.Whole.Made
open Classical Finset Function Common
open Graupel.Proof.Rows (elt_surjective)
open Graupel.Proof.Two.Rows (switch_kind)
attribute [local irreducible] rowsUnderSk rowsUnderOk RingSk.element RingOk.element
variable (κ : Made)

theorem lock_made (j : Fin 5) : lockInRows (lockOf κ.value j) = lockInRows (κ.g j) := by
  funext i
  simp only [lockInRows]
  split_ifs with h
  · rw [lockOf, dif_pos (by dsimp only; omega)]
    exact congrArg (κ.g j) (Fin.ext (by dsimp only; omega))
  · rfl
theorem square_made {r : Row} (h : r.kind = .square) (w s γ) :
    gadgetRow r (fun a k => κ.value (.square a k)) = r.payload (κ.sk, w) s γ := by
  have e : RingSk.element (fun a k => κ.value (.square a k)) = RingSk.element κ.sk ^ 2 := rightInverse_invFun elt_surjective _
  have limb (p) : Row.limb { r with kind := .switch } (fun a k => κ.value (.square a k), 0) 0 0 p = r.limb (κ.sk, w) s γ p := by
    unfold Row.limb
    rw [h]
    exact congrArg (· * _) e
  simp only [gadgetRow, Row.payload, limb]
  rfl
theorem switch_made {r : Row} (h : r.kind = .switch) (x w w' s s' γ γ') : r.payload (x, w) s γ = r.payload (x, w') s' γ' := by
  unfold Row.payload Row.limb
  rw [h]
theorem product_made (j : Fin 5) :
    LockRing.element (fun k => κ.value (.product j k)) = LockRing.element (lockInRows (κ.g j)) * LockRing.element κ.ok :=
  (congrArg (Ideal.Quotient.mk _) (rightInverse_invFun RingOk.element_bijective.2 _)).trans (map_mul ..)
/-- On the secrets of the engine, φ is the payload of the keys less c₁ times the key. -/
theorem phi_made (T : Table) (γ : Gamma) (w : Fin 3 → Parts) : phi κ.value T γ w =
    (payloadSk (κ.sk, w) κ.s γ - T.halvesSk * rowsSk.into (κ.sk, w),
      payloadOk (κ.sk, w) κ.s.1 κ.g κ.ok - T.halvesOk * rowsOk.into κ.ok) := by
  refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) (Prod.ext ?_ (Prod.ext (funext fun z => ?_) (funext fun r => ?_))))
  · show (if _ then _ else _) - _ * _ = rowsUnderSk[i].payload (κ.sk, w) κ.s γ - T.halvesSk i * rowsSk.into (κ.sk, w) i
    split_ifs with h
    · rw [square_made κ h w κ.s γ]; rfl
    · rfl
  · show rowsUnderOk[i].payload (κ.sk, 0) (κ.s.1, 0) 0 + 0 + 0 - _ * _ =
      rowsUnderOk[i].payload (κ.sk, w) (κ.s.1, 0) 0 + 0 + 0 * _ - T.halvesOk.1 i * (rowsOk.into κ.ok).1 i
    rw [zero_mul, switch_made (switch_kind i) _ 0 w]; rfl
  · show ringElement (padded κ.s.1) * _ + 0 + 0 - _ * _ = ringElement (padded κ.s.1) * _ + 0 + 0 * _ - T.halvesOk.2.1 * ringElement κ.ok
    rw [zero_mul]; rfl
  · show 0 + 0 + 0 - _ * _ = 0 + 0 + 0 * _ - T.halvesOk.2.2.1 z * ringElement κ.ok
    rw [zero_mul]; rfl
  · show 0 + lockPart 0 (lockOf κ.value) r + (if _ then _ else 0) - _ * LockRing.element κ.ok =
      0 + lockPart 0 κ.g r + lockPart 1 κ.g r * LockRing.element κ.ok - T.halvesOk.2.2.2 r * LockRing.element κ.ok
    simp only [lockPart, lock_made, product_made, ite_mul, zero_mul, mul_right_comm]
end Graupel.Keygen.Whole.Made
