import Refine.SeedEngine.Proof.Program.Sound
import Refine.SeedEngine.Proof.Plan.Calls
import Refine.SeedEngine.Proof.Keys
/-! # Calls of the library as equations -/
noncomputable section
namespace Refine.SeedEngine.Batch.Build.Code
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof

theorem eq_ok {α : Type} {m : Result α} {a : α} (h : m ⦃ r => r = a ⦄) : m = ok a := by
  obtain ⟨r, e, rfl⟩ := spec_imp_exists h; exact e
theorem of_eq {α : Type} {m : Result α} {a : α} {p : α → Prop} (h : m = ok a) (hp : p a) : m ⦃ p ⦄ := by
  rw [h]; simpa using hp
theorem unc {α β : Type} {γ : Type} (f : α → β → γ) (p : α × β) : uncurry f p = f p.1 p.2 := rfl
theorem word_wide (W : Words64) {n : ℕ} (h : n < 2 ^ 64) : (word n).val = n := by
  show (BitVec.ofNat _ n).toNat = n
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by simpa [UScalarTy.numBits, show System.Platform.numBits = 64 from W] using h)
theorem idx {T : Type} [Inhabited T] (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i = ok v.val[i.val]! := by
  refine eq_ok ?_
  step as ⟨x, hx⟩
  rw [hx, getElem!_pos v.val _ h]
theorem sidx {T : Type} [Inhabited T] (v : Slice T) (i : Usize) (h : i.val < v.val.length) : Slice.index_usize v i = ok v.val[i.val]! := by
  refine eq_ok ?_
  step as ⟨x, hx⟩
  rw [hx, getElem!_pos v.val _ h]
theorem set_vec {T : Type} (v : alloc.vec.Vec T) (i : Usize) (x : T) : v.set i x = vec (v.val.set i.val x) := vec_eq (by simp)
theorem idxMut {T : Type} [Inhabited T] (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T) v i = ok (v.val[i.val]!, fun x => vec (v.val.set i.val x)) := by
  refine eq_ok ?_
  step as ⟨x, hx, hy⟩
  refine Prod.ext (by rw [hx, getElem!_pos v.val _ h]) ?_
  rw [hy]; funext x; exact set_vec ..
theorem push_eq {T : Type} (v : alloc.vec.Vec T) (x : T) (h : v.val.length + 1 < 2 ^ 32) : v.push x = ok (snoc v x) := by
  refine eq_ok ?_
  have := le_max h
  step as ⟨y, hy⟩
  exact vec_eq hy
theorem len_eq {T : Type} (v : alloc.vec.Vec T) : v.len = word v.val.length := word_eq (by simp)
theorem slen_eq {T : Type} (v : Slice T) : v.len = word v.val.length := word_eq (by simp)
theorem new_eq (T : Type) : alloc.vec.Vec.new T = vec [] := vec_eq (by simp)
theorem cap_eq' (T : Type) (n : Usize) : alloc.vec.Vec.with_capacity T n = vec [] := vec_eq (by simp [alloc.vec.Vec.with_capacity])
theorem add_eq (a b : Usize) (h : a.val + b.val < 2 ^ 32) : a + b = ok (word (a.val + b.val)) := by
  refine eq_ok ?_
  have := le_max h
  step as ⟨y, hy⟩
  exact word_eq hy
theorem add_wide (W : Words64) (a b : Usize) (h : a.val + b.val < 2 ^ 64) : a + b = ok (word (a.val + b.val)) := by
  refine eq_ok ?_
  have := umax W
  step as ⟨y, hy⟩
  exact word_eq hy
theorem mul_wide (W : Words64) (a b : Usize) (h : a.val * b.val < 2 ^ 64) : a * b = ok (word (a.val * b.val)) := by
  refine eq_ok ?_
  have := umax W
  step as ⟨y, hy⟩
  exact word_eq hy
theorem sub_eq (a b : Usize) (h : b.val ≤ a.val) : a - b = ok (word (a.val - b.val)) := by
  refine eq_ok ?_
  step as ⟨y, hy⟩
  exact word_eq (by omega)
theorem rem_eq (a b : Usize) (h : 0 < b.val) : a % b = ok (word (a.val % b.val)) := by
  refine eq_ok ?_
  step as ⟨y, hy⟩
  exact word_eq hy
theorem div_eq (a b : Usize) (h : 0 < b.val) : a / b = ok (word (a.val / b.val)) := by
  refine eq_ok ?_
  step as ⟨y, hy⟩
  exact word_eq hy
theorem larger_eq (a b : Usize) : program.larger a b = ok (word (max a.val b.val)) :=
  eq_ok (spec_mono (larger_spec a b) fun _ h => word_eq h)
theorem next_some (a b : Usize) (h : a.val < b.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨a, b⟩ = ok (some a, ⟨word (a.val + 1), b⟩) := by
  obtain ⟨⟨o, it⟩, e, h1, h2, h3⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_Usize_some_spec ⟨a, b⟩ h)
  rw [e]
  obtain ⟨s, t⟩ := it
  simp only at h1 h2 h3
  rw [h1, word_eq h2, h3]
theorem next_none (a b : Usize) (h : b.val ≤ a.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨a, b⟩ = ok (none, ⟨a, b⟩) := by
  obtain ⟨⟨o, it⟩, e, h1, h2⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_Usize_none_spec ⟨a, b⟩ h)
  rw [e, h1, h2]
theorem snoc_nil {T : Type} (x : T) : snoc (vec []) x = vec [x] := by simp [snoc]
theorem last_eq {T : Type} (v : alloc.vec.Vec T) (x : T) (h : v.val.length + 1 < 2 ^ 32) :
    (snoc v x).len - 1#usize = ok (word v.val.length) := by
  rw [sub_eq _ _ (by simp [snoc_val x h])]
  simp [snoc_val x h]

/-! ## Sets -/
theorem count_eq (U : U32) : core.num.U32.count_ones U = ok (set (card U)) := by
  unfold core.num.U32.count_ones
  rw [card, ← listed_length]; rfl
theorem card_le (U : U32) : card U ≤ 32 := members_le _
theorem card_val (U : U32) : (set (card U)).val = card U := set_val (by have := card_le U; omega)
theorem cast_card (U : U32) : UScalar.cast .Usize (set (card U)) = word (card U) :=
  word_eq (by have := card_le U; rw [UScalar.cast_val_eq, card_val]; exact Nat.mod_eq_of_lt (by scalar_tac))
theorem within_iff (U V : U32) : U &&& ~~~V = 0#u32 ↔ Within U V := by
  rw [Within, ← UScalar.val_and, ← UScalar.eq_equiv, UScalar.eq_equiv_bv_eq, UScalar.eq_equiv_bv_eq]
  show U.bv &&& ~~~V.bv = 0#32 ↔ U.bv &&& V.bv = U.bv
  constructor
  · intro h; ext i hi; have := congrArg (·[i]) h; revert this; simp
  · intro h; rw [← h]; ext i hi; simp
theorem one_eq (j : Usize) : (do let i ← j % 32#usize; (1#u32 <<< i : Result U32)) = ok (one j) := by
  refine eq_ok ?_
  step as ⟨i, hi⟩
  have : j.val % 32 < 32 := Nat.mod_lt _ (by norm_num)
  step as ⟨x, hx⟩
  refine set_eq ?_
  rw [hx, hi, Nat.one_shiftLeft, U32.size, U32.numBits]
  exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) this)
theorem mod32 (j : Usize) : j % 32#usize = ok (word (j.val % 32)) := rem_eq _ _ (by simp)
theorem mod32_val (j : Usize) : (word (j.val % 32)).val = j.val % 32 := word_val (by omega)
theorem shl_eq (j : Usize) : (1#u32 <<< word (j.val % 32) : Result U32) = ok (one j) := by
  have := one_eq j
  rwa [mod32, bind_tc_ok] at this
/-- Bit i of a set, as the code reads it. -/
def bitAt (U : U32) (i : ℕ) : U32 := set (U.val >>> i)
theorem shr_eq (U : U32) (i : Usize) (h : i.val < 32) : (U >>> i : Result U32) = ok (bitAt U i.val) := by
  refine eq_ok ?_
  step as ⟨x, hx⟩
  exact set_eq hx
theorem bitAt_val (U : U32) (i : ℕ) : (bitAt U i &&& 1#u32).val = (U.val.testBit i).toNat :=
  bit_one (set_val ((Nat.shiftRight_le ..).trans_lt U.bv.isLt)) rfl
theorem bit_one_iff (U : U32) (i : ℕ) : bitAt U i &&& 1#u32 = 1#u32 ↔ U.val.testBit i := by
  rw [UScalar.eq_equiv, bitAt_val]; cases U.val.testBit i <;> simp
theorem bit_zero_iff (U : U32) (i : ℕ) : bitAt U i &&& 1#u32 = 0#u32 ↔ ¬ U.val.testBit i := by
  rw [UScalar.eq_equiv, bitAt_val]; cases U.val.testBit i <;> simp

/-! ## need -/
theorem ext' {c d : Program} (h1 : c.plan = d.plan) (h2 : c.slot = d.slot) (h3 : c.follows = d.follows) (h4 : c.packs = d.packs)
    (h5 : c.«name» = d.«name») (h6 : c.growth = d.growth) (h7 : c.refused = true ↔ d.refused = true) (h8 : c.wide = d.wide := by rfl)
    (h9 : c.hides = d.hides := by rfl) : c = d := by
  cases c; cases d; simp only at *; subst h1 h2 h3 h4 h5 h6 h8 h9; rw [Bool.eq_iff_iff.2 h7]
theorem ext'' {c d : Program} (h1 : c.plan = d.plan) (h2 : c.slot = d.slot) (h3 : c.follows = d.follows) (h4 : c.packs = d.packs)
    (h5 : c.«name» = d.«name») (h6 : c.growth = d.growth) (h7 : c.refused = false ↔ d.refused = false) (h8 : c.wide = d.wide := by rfl)
    (h9 : c.hides = d.hides := by rfl) : c = d := ext' h1 h2 h3 h4 h5 h6 (by cases hc : c.refused <;> cases hd : d.refused <;> simp_all) h8 h9
@[simp] theorem need_plan (c : Program) (p : Prop) : (need c p).plan = c.plan := rfl
@[simp] theorem need_slot (c : Program) (p : Prop) : (need c p).slot = c.slot := rfl
@[simp] theorem need_follows (c : Program) (p : Prop) : (need c p).follows = c.follows := rfl
@[simp] theorem need_packs (c : Program) (p : Prop) : (need c p).packs = c.packs := rfl
@[simp] theorem need_name (c : Program) (p : Prop) : (need c p).«name» = c.«name» := rfl
@[simp] theorem need_growth (c : Program) (p : Prop) : (need c p).growth = c.growth := rfl
@[simp] theorem need_refused (c : Program) (p : Prop) : (need c p).refused = true ↔ c.refused = true ∨ ¬ p := by simp [need]
theorem need_need (c : Program) (p q : Prop) : need (need c p) q = need c (p ∧ q) := ext' rfl rfl rfl rfl rfl rfl (by simp; tauto)
theorem need_congr (c : Program) {p q : Prop} (h : p ↔ q) : need c p = need c q := by rw [propext h]
theorem need_true (c : Program) {p : Prop} (h : p) : need c p = c := ext' rfl rfl rfl rfl rfl rfl (by simp [h])
@[simp] theorem need_slotOf (c : Program) (p : Prop) (r : Ring) : slotOf (need c p) r = slotOf c r := rfl
@[simp] theorem need_wire (c : Program) (p : Prop) (w : Wire) : wire (need c p) w = wire c w := rfl
@[simp] theorem need_here (c : Program) (p : Prop) (w : Wire) : Here (need c p) w ↔ Here c w := Iff.rfl

end Refine.SeedEngine.Batch.Build.Code
