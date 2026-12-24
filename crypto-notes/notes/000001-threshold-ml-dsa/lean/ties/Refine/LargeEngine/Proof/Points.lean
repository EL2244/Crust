import Refine.LargeEngine.Proof.Points.Weights
import Refine.LargeEngine.Proof.Points.Expand
import Refine.LargeEngine.Proof.Points.Lower
import Refine.LargeEngine.Proof.Huge
/-! # Elements, weights and products of points -/
noncomputable section
namespace Refine.LargeEngine.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust large_engine Points
open large_engine.base (Ring)
variable {Self : Type} {ty : UScalarTy} {B : base.Base Self (UScalar ty)} {ρ : Ring}

theorem Points.map_spec [L : Laws B ρ] {nodes targets : Slice Element} {x y : List (Pt ρ)} (hx : AreElems ρ nodes.val x)
    (hy : AreElems ρ targets.val y) (h1 : 1 ≤ x.length) (cap : x.length ≤ 512) (cap' : y.length ≤ 512) :
    points.map B nodes targets ⦃ r => IsMat ρ r (interp ρ x y) ∧ (ρ ≠ .Huge → r.high.val = []) ⦄ := by
  have hn : nodes.len.val = x.length := by simpa using elems_length hx
  have dvd : nodes.len.val ∣ (weightTable x y).length := by rw [weightTable_length, hn]; exact dvd_mul_left ..
  have rows : (weightTable x y).length / nodes.len.val ≤ 4096 := by rw [weightTable_length, hn, Nat.mul_div_cancel _ h1]; omega
  unfold points.map
  rw [interp, ← hn]
  by_cases ne : ρ = .Huge
  · subst ne
    have H := onHuge_holds L.words64
    simp only [L.ring, eq_same, bind_tc_ok, if_true]
    exact spec_bind (H.2.2.1 nodes targets x y hx hy cap cap') fun v hv =>
      spec_mono (H.2.2.2.2.1 v.deref _ _ (by simpa using hv) (by omega) (by omega) dvd rows) fun _ h => ⟨h, fun e => absurd rfl e⟩
  · simp only [L.ring, eq_other ne, bind_tc_ok, Bool.false_eq_true, if_false]
    exact spec_bind (lagrange_spec ne hx hy cap cap') fun v hv =>
      spec_mono (expand_spec (by omega) (by omega) dvd rows ne (a := v.deref) (by simpa using hv)) fun _ h => ⟨h.1, fun _ => h.2⟩

theorem onPoints_holds : OnPoints := fun _ _ _ =>
  ⟨fun _ _ => constant_spec, digits_spec, fun t j => ⟨slot_spec t j, point_spec t j⟩,
    fun _ _ _ _ hx hy h1 cap cap' => spec_mono (map_spec hx hy h1 cap cap') fun _ h => h.1, fun _ _ => lower_spec,
    fun ne => ⟨fun _ _ _ _ ha hb => ⟨sub_spec ne ha hb, mul_spec ne ha hb, inverse_spec ne ha⟩, double_spec ne, traces_spec ne,
      fun b hb => ⟨lane_in_spec ne b hb, lane_out_spec ne b hb⟩, fun _ _ _ _ hx hy => lagrange_spec ne hx hy,
      fun _ _ _ ha h1 cap dvd cap' => expand_spec h1 cap dvd cap' ne ha, fun _ _ _ _ _ _ => add_product_spec⟩⟩

end Refine.LargeEngine.Proof
