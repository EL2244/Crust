import NistP.GoSmall.Asm.Cuts.MeansPlain384
import NistP.GoSmall.Asm.Cuts.MeansPlain521
import NistP.GoSmall.Check.VectorPlanes
/-! # One lane of a product or a sum in the field planes -/
namespace NistP.GoSmall.Asm.Cuts
open Isa Trace

theorem holds384 {c x v} (h : c ∈ [16, 17, 18]) : (planes false).Holds params384.p c x v ↔ In384 c x v :=
  holds_iff ((by decide +kernel : ∀ c ∈ [16, 17, 18], (planes false).limbs = .plain ∧ (planes false).scale = 1 ∧ (planes false).range c = (span384 c).map (fun e => ((e.1 : ℤ), (e.2 : ℤ))) ∧ (span384 c).length = (planes false).planes) c h)
theorem holds521 {c x v} (h : c ∈ [16, 17, 18]) : (planes true).Holds params521.p c x v ↔ In521 c x v :=
  holds_iff ((by decide +kernel : ∀ c ∈ [16, 17, 18], (planes true).limbs = .plain ∧ (planes true).scale = 1 ∧ (planes true).range c = (span521 c).map (fun e => ((e.1 : ℤ), (e.2 : ℤ))) ∧ (span521 c).length = (planes true).planes) c h)

/-- f takes elements of the classes i and j to one of class o, and computes op. -/
def Lane (V : Vector) (p i j o : ℕ) (f : List W → List W) (op : ZMod p → ZMod p → ZMod p) : Prop :=
  ∀ a b x y, V.Holds p i a x → V.Holds p j b y → V.Holds p o (f (a ++ b)) (op x y)

variable (F : Calls)
theorem lane_mul384 : Lane (planes false) params384.p 16 16 17 (cuts.mul_384.eval F) (· * ·) := fun _ _ _ _ h k =>
  (holds384 (by decide)).2 (by simpa using mul_384.means F ((holds384 (by decide)).1 h) ((holds384 (by decide)).1 k))
theorem lane_wide384 : Lane (planes false) params384.p 16 16 17 (cuts.wide_384.eval F) (· * ·) := fun _ _ _ _ h k =>
  (holds384 (by decide)).2 (by simpa using wide_384.means F ((holds384 (by decide)).1 h) ((holds384 (by decide)).1 k))
theorem lane_add384 : Lane (planes false) params384.p 18 16 17 (cuts.add_384.eval F) (· + ·) := fun _ _ _ _ h k =>
  (holds384 (by decide)).2 (by simpa using add_384.means F ((holds384 (by decide)).1 h) ((holds384 (by decide)).1 k))
theorem lane_sub384 : Lane (planes false) params384.p 18 16 17 (cuts.sub_384.eval F) (· - ·) := fun _ _ _ _ h k =>
  (holds384 (by decide)).2 (by simpa using sub_384.means F ((holds384 (by decide)).1 h) ((holds384 (by decide)).1 k))
theorem lane_mul521 : Lane (planes true) params521.p 16 16 17 (cuts.mul_521.eval F) (· * ·) := fun _ _ _ _ h k =>
  (holds521 (by decide)).2 (by simpa using mul_521.means F ((holds521 (by decide)).1 h) ((holds521 (by decide)).1 k))
theorem lane_wide521 : Lane (planes true) params521.p 16 16 17 (cuts.wide_521.eval F) (· * ·) := fun _ _ _ _ h k =>
  (holds521 (by decide)).2 (by simpa using wide_521.means F ((holds521 (by decide)).1 h) ((holds521 (by decide)).1 k))
theorem lane_add521 : Lane (planes true) params521.p 18 16 17 (cuts.add_521.eval F) (· + ·) := fun _ _ _ _ h k =>
  (holds521 (by decide)).2 (by simpa using add_521.means F ((holds521 (by decide)).1 h) ((holds521 (by decide)).1 k))
theorem lane_sub521 : Lane (planes true) params521.p 18 16 17 (cuts.sub_521.eval F) (· - ·) := fun _ _ _ _ h k =>
  (holds521 (by decide)).2 (by simpa using sub_521.means F ((holds521 (by decide)).1 h) ((holds521 (by decide)).1 k))

end NistP.GoSmall.Asm.Cuts
