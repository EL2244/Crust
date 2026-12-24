import Refine.LargeEngine.Proof.Planes.Plain
/-! The calls on matrices that read no ring. -/
noncomputable section
namespace Refine.LargeEngine.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Rust large_engine Finset Classical Refine.SeedEngine
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.text (Text)
open seed_engine (Abort)
theorem matrix_new (rows cols : Usize) (h : rows.val < 2 ^ 16) (h' : cols.val < 2 ^ 16) :
    base.Matrix.new rows cols ⦃ r => (∀ ρ, IsMat ρ r (.zero rows.val cols.val)) ∧ r.high.val = [] ⦄ := by
  have := usize_big
  have : rows.val * cols.val ≤ (2 ^ 16 - 1) * (2 ^ 16 - 1) := Nat.mul_le_mul (by omega) (by omega)
  unfold base.Matrix.new
  step as ⟨i, hi⟩
  step with alloc.vec.from_elem_spec core.clone.CloneU64 0#u64 i rfl as ⟨v, hv, hl⟩
  refine ⟨fun ρ => isMat_of_entries rfl rfl ⟨h, h'⟩ (by simp [hv, hi]) (by simp) fun r u c k => ?_, by simp⟩
  have := index_lt u k
  simp only [matZero_rows, matZero_cols] at this
  simpa [hv, hi, List.getElem!_eq_getElem?_getD, this] using isScalar_zero ρ
theorem matrix_row {ρ : Ring} (m : base.Matrix) (M : Mat) (hm : IsMat ρ m M) (i : Usize) (h : i.val < M.rows) :
    base.Matrix.row m i ⦃ r => r.val = (m.at.val.drop (i.val * M.cols)).take M.cols ⦄ := by
  have := usize_big
  have := hm.caps
  have u := succ_mul_le (n := M.cols) h
  have l := hm.length
  have := m.at.property
  unfold base.Matrix.row
  rw [← hm.cols] at u l ⊢
  refine Planes.ends_spec (by omega) (by omega) fun a b ha hb => ?_
  step as ⟨s, hs, hs'⟩
  rw [hs, List.slice, ha, show b.val - i.val * m.cols.val = m.cols.val by omega]
theorem matrix_keep {ρ : Ring} (m : base.Matrix) (M : Mat) (hm : IsMat ρ m M) (rows : Usize) (h : rows.val ≤ M.rows) :
    base.Matrix.keep m rows ⦃ r => IsMat ρ r (M.keep rows.val) ∧ (m.high.val = [] → r.high.val = []) ⦄ := by
  have := usize_big
  have := hm.small
  have u : rows.val * m.cols.val ≤ M.rows * M.cols := hm.cols ▸ Nat.mul_le_mul_right _ h
  unfold base.Matrix.keep
  step as ⟨i, hi⟩
  step as ⟨v, hv⟩
  step as ⟨j, hj⟩
  step as ⟨w, hw⟩
  rw [hm.cols] at hi hj u
  refine ⟨⟨rfl, hm.cols, ⟨h.trans_lt hm.caps.1, hm.caps.2⟩, by simp [hv, hi, hm.length, u], hm.high.imp (fun e => by simp [hw, e]) fun e => by
    simp [hw, hj, e, u], fun a ha => hm.good a (List.mem_of_mem_take (hv ▸ ha)), fun r k c k' => ?_⟩, fun e => by simp [hw, e]⟩
  have l : r * M.cols + c < rows.val * M.cols := index_lt k k'
  have := hm.val r (k.trans_le h) c k'
  simp only [keep_cols, keep_val, hv, hw, hi, hj, nats_getD, List.getElem!_eq_getElem?_getD, List.getElem?_take, if_pos l] at this ⊢
  exact this

end Refine.LargeEngine.Proof
