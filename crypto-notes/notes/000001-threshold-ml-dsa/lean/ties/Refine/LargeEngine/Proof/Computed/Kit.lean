import Refine.LargeEngine.Proof.Carried.Image
/-! Wires that stand, and products before they are lowered. -/
noncomputable section
namespace Refine.LargeEngine.Proof.Places
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Finset Classical Refine.SeedEngine
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.program (Plan Step To Form Star Op Wire)
open large_engine.places (Stage)
open Refine.LargeEngine.Calls Refine.LargeEngine.Proof.Supply
variable {Self : Type} {ty : UScalarTy} {ρ : Ring}

theorem data_at {d : List base.Data} {x : List Vector} (h : AreData d x) {w : ℕ} (hw : w < d.length) : IsData d[w] (x.getD w none) := by
  rw [List.getD_eq_getElem _ _ (h.length_eq ▸ hw)]
  exact h.get hw (h.length_eq ▸ hw)
theorem _root_.Refine.LargeEngine.StandsAt.lt {x : List Vector} {w n : ℕ} (h : StandsAt x w ρ n) : w < x.length := by
  obtain ⟨g, e, -⟩ := h
  by_contra c
  rw [List.getD_eq_default _ _ (by omega)] at e
  cases e
theorem _root_.Refine.LargeEngine.StandsAt.wire {x : List Vector} {w : Wire} {n : ℕ} (h : StandsAt x w.val ρ n) :
    x.getD w.val none = some (ρ, wireAt x w) ∧ (wireAt x w).planes = coords ρ ∧ (wireAt x w).count = n := by
  obtain ⟨g, e, h⟩ := h
  obtain rfl : wireAt x w = g := by rw [wireAt, e]; rfl
  exact ⟨e, h⟩
theorem wire_ok (H : base.Held Self (UScalar ty)) [HeldLaws H ρ] {d : Slice base.Data} {x : List Vector} (hd : AreData d.val x) {w : Wire} {n : ℕ}
    (h : StandsAt x w.val ρ n) : ∃ e p, Slice.index_usize d w = ok e ∧ base.seen H e = ok p ∧ Holds ρ p ⟨coords ρ, n, (wireAt x w).val⟩ := by
  have lt : w.val < d.val.length := hd.length_eq ▸ h.lt
  obtain ⟨e, p, c⟩ := h.wire
  obtain ⟨y, ey, hy, -⟩ := spec_imp_exists (seen_spec H _ _ (e ▸ data_at hd lt))
  exact ⟨_, y, Build.sidx d w lt, ey, p ▸ c ▸ hy⟩
theorem bump {y : Planes Self (UScalar ty)} {p n k : ℕ} {G : ℕ → ℕ → ℤ} {f : ℕ → ℤ}
    (h : Holds ρ y ((⟨p, n, G⟩ : Grid).setPlane k fun i => G k i + f i)) : Holds ρ y ⟨p, n, fun c i => G c i + if c = k then f i else 0⟩ :=
  holds_eq h rfl rfl fun c _ i _ => by
    rw [setPlane_val]
    split <;> simp [*]
theorem clear_planes (B : base.Base Self (UScalar ty)) [L : Laws B ρ] {x : Planes Self (UScalar ty)} {g : Grid} (h : Holds ρ x g) {z : UScalar ty}
    (hz : z.val = 0) : core.slice.Slice.fill B.zeroizeDefaultIsZeroesInst.coremarkerCopyInst.cloneInst x.data.slice z ⦃ r =>
      Holds ρ ({ x with data := ⟨r⟩ } : Planes Self (UScalar ty)) ⟨g.planes, g.count, fun _ _ => 0⟩ ⦄ :=
  spec_mono (core.slice.Slice.fill.spec _ _ z (Base.clone_spec B z)) fun r hr =>
    holds_zeros hz h.planes h.count h.caps.1 h.caps.2 (by rw [← h.length]; exact hr.2)

/-- Coordinate k of a product before it is lowered, and the point of such coordinates. -/
def longAt (ρ : Ring) (f g : ℕ → ℤ) (k : ℕ) : ℤ := ∑ c ∈ range (coords ρ), ∑ d ∈ range (coords ρ), if k = c + d then f c * g d else 0
def lowered (ρ : Ring) (G : ℕ → ℤ) : Pt ρ := ∑ k ∈ range (2 * coords ρ - 1), (G k : Pt ρ) * zed ρ ^ k
theorem lower_eq (p n : ℕ) (G : ℕ → ℕ → ℤ) : lower ρ ⟨p, n, G⟩ = .ofPoints ρ n fun i => lowered ρ fun k => G k i := rfl
theorem lowered_long (f g : ℕ → ℤ) : lowered ρ (longAt ρ f g) = elem ρ f * elem ρ g := Points.long_product f g
theorem lowered_sum (s : Finset ℕ) (F : ℕ → ℕ → ℤ) : lowered ρ (fun k => ∑ a ∈ s, F a k) = ∑ a ∈ s, lowered ρ (F a) := by
  simp only [lowered, Int.cast_sum, sum_mul]
  exact sum_comm
theorem lowered_list {α : Type} (l : List α) (F : α → ℕ → ℤ) : lowered ρ (fun k => (l.map (F · k)).sum) = (l.map fun a => lowered ρ (F a)).sum := by
  induction l with
  | nil => simp [lowered]
  | cons a l ih => rw [List.map_cons, List.sum_cons, ← ih]; simp [lowered, add_mul, sum_add_distrib]
theorem point_zero (g : Grid) (i : ℕ) : g.point ρ 0 i = elem ρ fun c => g.val c i := by simp [Grid.point]
theorem long_planes [Fact Words64] (w : Usize) (hw : w.val = coords ρ) : ∃ a b : Usize, 2#usize * w = ok a ∧ a - 1#usize = ok b ∧
    b.val = 2 * coords ρ - 1 := by
  have := coords_le ρ
  have := coords_pos ρ
  obtain ⟨a, ea, ha⟩ := spec_imp_exists (mul_ok 2#usize w (by simp; omega))
  obtain ⟨b, eb, hb⟩ := spec_imp_exists (sub_ok a 1#usize (by simp [ha]; omega))
  exact ⟨a, b, ea, eb, by simp [hb, ha, hw]⟩

end Refine.LargeEngine.Proof.Places
