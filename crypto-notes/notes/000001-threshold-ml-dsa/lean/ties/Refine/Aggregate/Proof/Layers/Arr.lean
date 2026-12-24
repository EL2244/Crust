import Refine.Aggregate.Proof.Layers.Base
import Refine.Aggregate.Proof.Layers.MathEq
open Refine.Aggregate.Math.Layers

namespace Refine.Aggregate.Layers
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow
variable {F E : Type} [Zero E] (φ : F → E)

theorem arr_get {N : Usize} (a : Array F N) (i : Usize) (hi : i.val < N.val) :
    a.index_usize i ⦃ x => φ x = tab φ a.val i.val ⦄ := by
  have hl : i.val < a.length := by simpa using hi
  refine spec_mono (Array.index_usize_spec a i hl) ?_
  rintro x rfl
  exact tab_getElem φ _ _ _

theorem arr_set {N : Usize} (a : Array F N) (i : Usize) (x : F) (hi : i.val < N.val) :
    a.update i x ⦃ b => tab φ b.val = Function.update (tab φ a.val) i.val (φ x) ⦄ := by
  have hl : i.val < a.length := by simpa using hi
  refine spec_mono (Array.update_spec a i x hl) ?_
  rintro b rfl
  rw [Array.set_val_eq, tab_set φ _ _ _ hl]

theorem arr_mut {N : Usize} (a : Array F N) (i : Usize) (hi : i.val < N.val) :
    a.index_mut_usize i ⦃ x back => φ x = tab φ a.val i.val ∧
      ∀ y, tab φ (back y).val = Function.update (tab φ a.val) i.val (φ y) ⦄ := by
  have hl : i.val < a.length := by simpa using hi
  refine spec_mono (Array.index_mut_usize_spec a i hl) ?_
  rintro ⟨x, back⟩ ⟨rfl, rfl⟩
  exact ⟨tab_getElem φ _ _ _, fun y => by rw [Array.set_val_eq, tab_set φ _ _ _ hl]⟩

theorem slice_get (a : Slice F) (i : Usize) (hi : i.val < a.length) :
    a.index_usize i ⦃ x => φ x = tab φ a.val i.val ⦄ := by
  refine spec_mono (Slice.index_usize_spec a i hi) ?_
  rintro x rfl
  exact tab_getElem φ _ _ _

theorem tab_repeat_zero (N : Usize) (z : F) (h : φ z = 0) : tab φ (Array.repeat N z).val = fun _ => 0 := by
  rw [Array.repeat_val, tab_replicate_zero φ _ _ h]

theorem fill_step {E : Type} {a b G : ℕ → E} {k : ℕ} {v : E} (ha : a = Function.update b k v)
    (hb : ∀ j < k, b j = G j) (hv : v = G k) : ∀ j < k + 1, a j = G j := fun j hj => by
  rcases Nat.lt_succ_iff_lt_or_eq.1 hj with c | rfl
  · rw [ha, Function.update_of_ne c.ne, hb j c]
  · rw [ha, Function.update_self, hv]

theorem one_shl (k : Usize) (hk : k.val < 32) : (1#usize <<< k : Result Usize) ⦃ i => i.val = 2 ^ k.val ⦄ := by
  refine spec_mono (Usize.ShiftLeft_spec 1#usize k (lt_numBits hk)) ?_
  rintro i ⟨h, -⟩
  have h1 : 2 ^ k.val < 2 ^ 32 := Nat.pow_lt_pow_right (by norm_num) hk
  have h2 : 2 ^ 32 ≤ Usize.size := by
    rcases System.Platform.numBits_eq with e | e <;> simp [Usize.size, Usize.numBits, e]
  rw [h, Nat.shiftLeft_eq, show (1#usize).val = 1 from rfl, Nat.one_mul, Nat.mod_eq_of_lt (by omega)]

theorem bit_usize {x i i1 : Usize} {k : ℕ} (h : i.val = x.val >>> k) (h1 : i1.val = (i &&& 1#usize).val) :
    i1 = 1#usize ↔ x.val.testBit k = true := by
  rw [← shift_and_one_iff, ← h, UScalar.eq_equiv, h1, UScalar.val_and]
  rfl

theorem bit_u64 {x i i1 : U64} {k : ℕ} (h : i.val = x.val >>> k) (h1 : i1.val = (i &&& 1#u64).val) :
    i1 = 1#u64 ↔ x.val.testBit k = true := by
  rw [← shift_and_one_iff, ← h, UScalar.eq_equiv, h1, UScalar.val_and]
  rfl

end Refine.Aggregate.Layers
