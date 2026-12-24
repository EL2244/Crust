import Refine.RimeEarned.Proof.Base
import Refine.Mldsa.Proof.Basic
/-! # Signed words, and vectors of polynomials -/
noncomputable section
namespace Refine.RimeEarned
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}

omit [rime_earned.Ext] in section
namespace Signed
theorem b32 {z : ℤ} (h : |z| < 2 ^ 31) : z.bmod (2 ^ 32) = z := by
  rw [abs_lt] at h; exact Int.bmod_eq_of_le (by omega) (by omega)
theorem b64 {z : ℤ} (h : |z| < 2 ^ 63) : z.bmod (2 ^ 64) = z := by
  rw [abs_lt] at h; exact Int.bmod_eq_of_le (by omega) (by omega)
theorem b128 {z : ℤ} (h : |z| < 2 ^ 127) : z.bmod (2 ^ 128) = z := by
  rw [abs_lt] at h; exact Int.bmod_eq_of_le_mul_two (by push_cast; omega) (by push_cast; omega)
theorem add32 (x y : I32) (h : |x.val + y.val| < 2 ^ 31) : (core.num.I32.wrapping_add x y).val = x.val + y.val := by
  rw [core.num.I32.wrapping_add_val_eq]; exact b32 h
theorem sub32 (x y : I32) (h : |x.val - y.val| < 2 ^ 31) : (core.num.I32.wrapping_sub x y).val = x.val - y.val := by
  rw [core.num.I32.wrapping_sub_val_eq]; exact b32 h
theorem mul32 (x y : I32) (h : |x.val * y.val| < 2 ^ 31) : (core.num.I32.wrapping_mul x y).val = x.val * y.val := by
  rw [core.num.I32.wrapping_mul_val_eq]; exact b32 h
theorem add64 (x y : I64) (h : |x.val + y.val| < 2 ^ 63) : (core.num.I64.wrapping_add x y).val = x.val + y.val := by
  rw [core.num.I64.wrapping_add_val_eq]; exact b64 h
theorem sub64 (x y : I64) (h : |x.val - y.val| < 2 ^ 63) : (core.num.I64.wrapping_sub x y).val = x.val - y.val := by
  rw [core.num.I64.wrapping_sub_val_eq]; exact b64 h
theorem mul64 (x y : I64) (h : |x.val * y.val| < 2 ^ 63) : (core.num.I64.wrapping_mul x y).val = x.val * y.val := by
  rw [core.num.I64.wrapping_mul_val_eq]; exact b64 h
theorem add128 (x y : I128) (h : |x.val + y.val| < 2 ^ 127) : (core.num.I128.wrapping_add x y).val = x.val + y.val := by
  rw [core.num.I128.wrapping_add_val_eq]; exact b128 h
theorem mul128 (x y : I128) (h : |x.val * y.val| < 2 ^ 127) : (core.num.I128.wrapping_mul x y).val = x.val * y.val := by
  rw [core.num.I128.wrapping_mul_val_eq]; exact b128 h
theorem mul_le {a b : ℤ} {α β : ℕ} (ha : |a| ≤ α) (hb : |b| ≤ β) : |a * b| ≤ (α * β : ℕ) := by
  rw [abs_mul]; push_cast; exact mul_le_mul ha hb (abs_nonneg _) (by positivity)
theorem sum_le {f : ℕ → ℤ} {n β : ℕ} (h : ∀ p < n, |f p| ≤ β) : |∑ p ∈ range n, f p| ≤ (n * β : ℕ) := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (β : ℤ) fun p hp => h p (mem_range.1 hp)).trans ?_)
  simp
/-- A read of place i of a slice, and of a vector. -/
theorem slice_read {T : Type} [Inhabited T] (v : Slice T) (i : Usize) (h : i.val < v.val.length) :
    v.index_usize i ⦃ a => a = v.val[i.val]! ⦄ := by
  step as ⟨a, e⟩; rw [e, getElem!_pos]
theorem vec_read {T : Type} [Inhabited T] (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i ⦃ a => a = v.val[i.val]! ⦄ := by
  step as ⟨a, e⟩; rw [e, getElem!_pos]
theorem vec_write {T : Type} [Inhabited T] (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T) v i
      ⦃ a back => a = v.val[i.val]! ∧ ∀ b, (back b).val = v.val.set i.val b ⦄ := by
  step as ⟨a, back, e, e'⟩
  exact ⟨by rw [e, getElem!_pos], fun b => by simp [e']⟩
theorem rows_spec {T : Type} (inst : core.clone.Clone T) (h : ∀ x, inst.clone x = ok x) {N : Usize} (a : Array T N) (n : Usize) :
    alloc.vec.from_elem (core.clone.CloneArray N inst) a n ⦃ v => v.val.length = n.val ⦄ := by
  obtain ⟨a', e, e'⟩ := spec_imp_exists (core.array.CloneArray.clone_spec inst a fun x _ => h x)
  exact spec_mono (alloc.vec.from_elem_spec _ a n (by rw [← e'] at e; exact e)) fun v hv => hv.2
theorem list_set {T : Type} [Inhabited T] (v : List T) (i j : ℕ) (b : T) (h : i < v.length) :
    (v.set i b)[j]! = if j = i then b else v[j]! := by
  split_ifs with c
  · subst c; simp_lists
  · simp_lists
end Signed

variable {ty : IScalarTy} {n : ℕ} {v : List (Array (IScalar ty) 256#usize)} {X : ℕ → ℤ}
theorem _root_.Refine.RimeEarned.Holds.at (h : Holds n v X) {l i : ℕ} (hl : l < n) (hi : i < 256) : ((v[l]!).val[i]!).val = X (256 * l + i) := by
  have := h.2 (256 * l + i) (by omega)
  rwa [show (256 * l + i) / 256 = l by omega, show (256 * l + i) % 256 = i by omega] at this
theorem _root_.Refine.RimeEarned.Holds.of_at (hl : v.length = n) (h : ∀ l < n, ∀ i < 256, ((v[l]!).val[i]!).val = X (256 * l + i)) : Holds n v X :=
  ⟨hl, fun p hp => by rw [h _ (by omega) _ (by omega), Nat.div_add_mod]⟩
theorem _root_.Refine.RimeEarned.Holds.take (h : Holds n v X) {k : ℕ} (hk : k ≤ n) : Holds k (v.take k) X :=
  .of_at (by simp [h.1, hk]) fun l hl i hi => by rw [← h.at (by omega) hi]; simp_lists
theorem _root_.Refine.RimeEarned.Holds.drop (h : Holds n v X) {k : ℕ} (hk : k ≤ n) : Holds (n - k) (v.drop k) fun p => X (256 * k + p) :=
  .of_at (by simp [h.1]) fun l hl i hi => by
    rw [show 256 * k + (256 * l + i) = 256 * (k + l) + i by ring, ← h.at (by omega) hi]; simp_lists
theorem _root_.Refine.RimeEarned.Holds.congr (h : Holds n v X) {Y : ℕ → ℤ} (e : ∀ p < 256 * n, X p = Y p) : Holds n v Y :=
  ⟨h.1, fun p hp => (h.2 p hp).trans (e p hp)⟩
end
end Refine.RimeEarned
