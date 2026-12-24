import Refine.SeedEngineFirm.Proof.Loops
import Refine.SeedEngine.Proof.Hash
import Refine.SeedEngine.Proof.Long.Base
import Refine.SeedEngine.Proof.Wire.Take
import Refine.SeedEngine.Proof.Name
import Refine.SeedEngine.Proof.K.Basic
/-! # Casts, flat lists and refusals -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Refine.SeedEngine Refine.SeedEngine.Proof Classical
open Common (Bytes)

theorem low_byte (x : Usize) : [byte (UScalar.cast .U8 x)] = le 1 x.val := by
  rw [← le_one, show (UScalar.cast .U8 x).val = x.val % 256 ^ 1 by simp [UScalar.cast_val_eq], le_mod]
theorem low_two (x : Usize) : le 2 (UScalar.cast .U16 x).val = le 2 x.val := by
  rw [show (UScalar.cast .U16 x).val = x.val % 256 ^ 2 by simp [UScalar.cast_val_eq], le_mod]
theorem low_four (x : Usize) : le 4 (UScalar.cast .U32 x).val = le 4 x.val := by
  rw [show (UScalar.cast .U32 x).val = x.val % 256 ^ 4 by simp [UScalar.cast_val_eq], le_mod]
theorem le_number {n : ℕ} (b : Bytes) (h : b.length = n) : le n (number b) = b := by
  subst h
  induction b with
  | nil => rfl
  | cons a b ih =>
    have := a.isLt
    rw [List.length_cons, le_succ, number_cons, show (a.val + 256 * number b) / 256 = number b by omega, ih]
    congr 1; exact Fin.ext (by simp)
theorem flatten_spec {N : Usize} (s : Slice (Array U8 N)) (h : N.val * s.val.length ≤ Usize.max) :
    core.slice.SliceArray.as_flattened s ⦃ r => bytes r.val = (s.val.map (bytes ·.val)).flatten ⦄ := by
  have e : ∀ l : List (Array U8 N), (l.flatMap (·.val)).length = N.val * l.length ∧ bytes (l.flatMap (·.val)) = (l.map (bytes ·.val)).flatten := fun l => by
    induction l with
    | nil => simp
    | cons a l ih => simp [ih.1, ih.2, Nat.mul_add, Nat.add_comm]
  unfold core.slice.SliceArray.as_flattened
  rw [dif_pos (by rw [(e _).1]; exact h)]
  simpa using (e s.val).2
/-- A result and a value of the specification that match are two refusals of one kind, or two values. -/
theorem matches_cases {α β : Type} {rel : α → β → Prop} {o : core.result.Result α Abort} {e : Except Abort β} (h : Matches rel o e) :
    (∃ b, o = .Err b ∧ e = .error b) ∨ ∃ u v, o = .Ok u ∧ e = .ok v ∧ rel u v := by
  cases o <;> cases e <;> simp_all [Matches]
@[simp] theorem branch_ok {α : Type} (x : α) : core.result.Result.Insts.CoreOpsTry.branch (.Ok x : core.result.Result α Abort) = ok (.Continue x) := rfl
@[simp] theorem branch_err {α : Type} (e : Abort) :
    core.result.Result.Insts.CoreOpsTry.branch (.Err e : core.result.Result α Abort) = ok (.Break (.Err e)) := rfl
@[simp] theorem passed_on (T : Type) (e : Abort) : core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual T
    (core.convert.FromSame Abort) (.Err e) = ok (.Err e) := Take.passed_on T e
theorem mapM_mem {α β : Type} {f : α → Option β} {l : List α} {v : List β} (h : l.mapM f = some v) : ∀ e ∈ v, ∃ a ∈ l, f a = some e := by
  induction l generalizing v with
  | nil => cases h; simp
  | cons a l ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨y, e1, u, e2, rfl⟩ := h
    simpa using ⟨.inl e1, fun e he => .inr (by simpa using ih e2 e he)⟩
theorem _root_.Finset.sum_range_list {R : Type} [AddCommMonoid R] (n : ℕ) (f : ℕ → R) : ∑ i ∈ Finset.range n, f i = ((List.range n).map f).sum := by
  induction n with
  | zero => simp
  | succ n ih => simp [Finset.sum_range_succ, List.range_succ, ih]
theorem words_eq {N : Usize} (a b : Array U64 N) : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU64 a b ⦃ r => (r = true ↔ a = b) ⦄ := by
  obtain ⟨r, e, h⟩ := spec_imp_exists (core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU64 a.to_slice b.to_slice fun x y => by simp)
  have : a.to_slice = b.to_slice ↔ a = b := by
    rw [Slice.eq_iff]; exact ⟨fun h => Aeneas.Std.Array.ext _ _ (by simpa using h), fun h => by rw [h]⟩
  have e' : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU64 a b = ok r := by
    rw [← e]; simp [core.array.equality.PartialEqArray.eq, core.slice.cmp.PartialEqSlice.eq]
  rw [e', spec_ok, h, this]
/-- A loop that appends the bytes of each item. -/
theorem bytes_loop {T : Type} [Inhabited T] {body} (x : Slice T) (out : alloc.vec.Vec U8) (f : T → Bytes) (n : ℕ) (hf : ∀ a, (f a).length ≤ n)
    (hs : ∀ (i : Usize) it it' (o : alloc.vec.Vec U8) (h : i.val < x.val.length), nextOf it = ok (some i, it') →
      o.val.length ≤ out.val.length + n * x.val.length → body (it, o) ⦃ r => ∃ o', r = cont (it', o') ∧ bytes o'.val = bytes o.val ++ f x.val[i.val] ⦄)
    (hd : ∀ it it' o, nextOf it = ok (none, it') → body (it, o) ⦃ r => r = done o ⦄) :
    loop body (⟨0#usize, x.len⟩, out) ⦃ r => bytes r.val = bytes out.val ++ x.val.flatMap f ∧ r.val.length ≤ out.val.length + n * x.val.length ⦄ := by
  refine index_loop _ (fun k (o : alloc.vec.Vec U8) => bytes o.val = bytes out.val ++ (x.val.take k).flatMap f ∧ o.val.length ≤ out.val.length + n * k)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' o hi e ⟨h1, h2⟩
    have hi' : i.val < x.val.length := by simpa using hi
    refine spec_mono (hs i it it' o hi' e (h2.trans (by gcongr))) ?_
    rintro _ ⟨o', rfl, h⟩
    have := congrArg List.length h
    have := hf x.val[i.val]
    exact ⟨_, rfl, by rw [h, h1, List.take_add_one, List.getElem?_eq_getElem hi', List.flatMap_append]; simp, by
      simp only [bytes_length, List.length_append] at *; rw [Nat.mul_add]; omega⟩
  · rintro it it' o e h
    exact spec_mono (hd it it' o e) fun r k => ⟨o, k, by simpa using h⟩
theorem mem_members {U j : ℕ} : j ∈ members U ↔ j < 32 ∧ U.testBit j := by simp [members]
/-- Bit j, as the code tests it. -/
theorem has_bit {U a b : U32} {j : ℕ} (ha : a.val = U.val >>> j) (hb : b.val = (a &&& 1#u32).val) : b = 1#u32 ↔ U.val.testBit j := by
  rw [← shr_and_one, ← ha, UScalar.eq_equiv, hb, UScalar.val_and]; rfl
theorem one_shl {a : U32} {j : ℕ} (hj : j < 32) (h : a.val = 1 <<< j % U32.size) : a.val = 2 ^ j := by
  have := Nat.pow_lt_pow_right (a := 2) (by norm_num) hj
  rw [h, Nat.one_shiftLeft, Nat.mod_eq_of_lt (by simpa [U32.size, U32.numBits] using this)]
theorem shr_zero {U j : ℕ} : U >>> j = 0 ↔ U < 2 ^ j := by rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_zero_iff_lt (Nat.two_pow_pos j)]
theorem add_of_disjoint (a b : ℕ) (h : a &&& b = 0) : a + b = a ||| b := by
  induction a using Nat.binaryRec generalizing b with
  | zero => simp
  | bit x a ih =>
    cases b using Nat.bitCasesOn with | bit y b =>
    rw [Nat.land_bit, Nat.bit_eq_zero_iff] at h
    rw [Nat.lor_bit, ← ih b h.1, Nat.bit_val, Nat.bit_val, Nat.bit_val]
    revert h; cases x <;> cases y <;> simp <;> omega
/-- The holders of H that are not in a subset S. -/
theorem and_not {H S a b : U32} (ha : a.val = (~~~S).val) (hb : b.val = (H &&& a).val) (h : S.val &&& H.val = S.val) : b.val = H.val - S.val := by
  have e : b.val = H.val.ldiff S.val := Nat.eq_of_testBit_eq fun i => by
    rw [hb, UScalar.val_and, Nat.testBit_and, Nat.testBit_ldiff, ha]
    by_cases c : i < 32
    · rw [show (~~~S).val = 2 ^ 32 - (S.val + 1) from (show (~~~S.bv).toNat = _ from BitVec.toNat_not).trans (by change 2 ^ 32 - 1 - S.val = _; omega),
        Nat.testBit_two_pow_sub_succ (n := 32) S.hBounds]
      simp [c]
    · rw [Nat.testBit_lt_two_pow (H.hBounds.trans_le (Nat.pow_le_pow_right (by norm_num) (by simpa using c)))]; rfl
  have s : H.val.ldiff S.val + S.val = H.val := by
    have d : H.val.ldiff S.val &&& S.val = 0 := Nat.eq_of_testBit_eq fun i => by simp [Nat.testBit_ldiff]
    rw [add_of_disjoint _ _ d]
    exact Nat.eq_of_testBit_eq fun i => by
      have := congrArg (·.testBit i) h
      simp only [Nat.testBit_and] at this
      rw [Nat.testBit_or, Nat.testBit_ldiff]; revert this; cases H.val.testBit i <;> cases S.val.testBit i <;> simp
  omega
theorem slice_bytes {b s : Slice U8} {i j : ℕ} (h : s.val = List.slice i j b.val) : bytes s.val = ((bytes b.val).drop i).take (j - i) := by
  rw [h, List.slice, bytes_take, bytes_drop]

end Refine.SeedEngineFirm.Proof
