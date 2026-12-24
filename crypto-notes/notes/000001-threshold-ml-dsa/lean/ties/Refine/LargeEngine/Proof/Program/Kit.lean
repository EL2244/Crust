import Refine.LargeEngine.Statement.Program
import Refine.LargeEngine.Proof.Calls.Numbers
import Rust.Std.Spec
/-! # Words, vectors and calls of the library as equations -/
noncomputable section
namespace Refine.LargeEngine.Build
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust large_engine Classical Refine.SeedEngine
open large_engine.base (Ring)
open large_engine.program

theorem eq_ok {α : Type} {m : Result α} {a : α} (h : m ⦃ r => r = a ⦄) : m = ok a := by
  obtain ⟨r, e, rfl⟩ := spec_imp_exists h; exact e
theorem of_eq {α : Type} {m : Result α} {a : α} {p : α → Prop} (h : m = ok a) (hp : p a) : m ⦃ p ⦄ := by
  rw [h]; simpa using hp
theorem unc {α β γ : Type} (f : α → β → γ) (p : α × β) : uncurry f p = f p.1 p.2 := rfl
theorem unc' {α β γ : Type} (f : α → β → γ) : uncurry f = fun p => f p.1 p.2 := rfl
theorem bind_eq {α β : Type} {m : Result α} {f : α → Result β} {r : Result β} (a : α) (h : m = ok a) (hr : f a = r) : (m >>= f) = r := by
  rw [h, bind_tc_ok, hr]
@[simp] theorem word_of_val (x : Usize) : word x.val = x := by
  apply UScalar.eq_of_val_eq
  show (BitVec.ofNat _ x.val).toNat = x.val
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt x.bv.isLt
theorem word_eq {x : Usize} {n : ℕ} (h : x.val = n) : x = word n := by rw [← h, word_of_val]
theorem word_small {n : ℕ} (h : n < 2 ^ 32) : (word n).val = n := by
  show (BitVec.ofNat _ n).toNat = n
  rw [BitVec.toNat_ofNat]
  refine Nat.mod_eq_of_lt (h.trans_le (Nat.pow_le_pow_right (by norm_num) ?_))
  rcases System.Platform.numBits_eq with e | e <;> simp [UScalarTy.numBits, e]
@[simp] theorem word_zero : word 0 = 0#usize := (word_eq (by simp)).symm
@[simp] theorem word_one : word 1 = 1#usize := (word_eq (by simp)).symm
@[simp] theorem word_two : word 2 = 2#usize := (word_eq (by simp)).symm
@[simp] theorem vec_of_val {α : Type} (v : alloc.vec.Vec α) : vec v.val = v := by
  apply alloc.vec.Vec.ext
  rw [vec, dif_pos v.property, alloc.vec.Vec.from_val]
theorem vec_eq {α : Type} {v : alloc.vec.Vec α} {l : List α} (h : v.val = l) : v = vec l := by rw [← h, vec_of_val]
theorem len_eq {T : Type} (v : alloc.vec.Vec T) : v.len = word v.val.length := word_eq (by simp)
theorem slen_eq {T : Type} (v : Slice T) : v.len = word v.val.length := word_eq (by simp)
theorem le_most {l : List ℕ} {x : ℕ} (h : x ∈ l) : x ≤ most l := by
  induction l with
  | nil => simp at h
  | cons y l ih =>
    rcases List.mem_cons.1 h with rfl | h
    · exact Nat.le_max_left ..
    · exact (ih h).trans (Nat.le_max_right ..)
theorem most_le {l : List ℕ} {n : ℕ} (h : ∀ x ∈ l, x ≤ n) : most l ≤ n := by
  induction l with
  | nil => simp [most]
  | cons y l ih => exact max_le (h y (by simp)) (ih fun x hx => h x (by simp [hx]))
theorem most_snoc (l : List ℕ) (x : ℕ) : most (l ++ [x]) = max (most l) x := by
  induction l with
  | nil => simp [most]
  | cons y l ih => show max y (most (l ++ [x])) = max (max y (most l)) x; rw [ih, max_assoc]

/-! ## Derived equality and clones -/
theorem ringEq (a b : Ring) : base.Ring.Insts.CoreCmpPartialEqRing.eq a b = ok (decide (a = b)) := by
  unfold base.Ring.Insts.CoreCmpPartialEqRing.eq
  cases a <;> cases b <;> simp [read_discriminant, base.Ring.read_discriminant]
theorem ringNe (a b : Ring) :
    core.cmp.PartialEq.ne.trait_default base.Ring.Insts.CoreCmpPartialEqRing a b = ok (decide (a ≠ b)) := by
  rw [ne_of_eq base.Ring.Insts.CoreCmpPartialEqRing (ringEq a b)]; simp
theorem shapeEq (a b : Shape) : Shape.Insts.CoreCmpPartialEqShape.eq a b = ok (decide (a = b)) := by
  unfold Shape.Insts.CoreCmpPartialEqShape.eq
  cases a <;> cases b <;> simp [read_discriminant, Shape.read_discriminant, Std.lift, core.cmp.impls.PartialEqUsize.eq]
theorem toEq (a b : To) : To.Insts.CoreCmpPartialEqTo.eq a b = ok (decide (a = b)) := by
  unfold To.Insts.CoreCmpPartialEqTo.eq
  cases a <;> cases b <;> simp [read_discriminant, To.read_discriminant, Std.lift, core.cmp.impls.PartialEqUsize.eq, shapeEq]
theorem codeEq (a b : Code) : Code.Insts.CoreCmpPartialEqCode.eq a b = ok (decide (a = b)) := by
  unfold Code.Insts.CoreCmpPartialEqCode.eq
  cases a <;> cases b <;> simp [read_discriminant, Code.read_discriminant, ringEq, shapeEq, core.cmp.impls.PartialEqBool.eq, and_comm]
  all_goals split_ifs <;> simp_all
theorem codeNe (a b : Code) :
    core.cmp.PartialEq.ne.trait_default Code.Insts.CoreCmpPartialEqCode a b = ok (decide (a ≠ b)) := by
  rw [ne_of_eq Code.Insts.CoreCmpPartialEqCode (codeEq a b)]; simp
theorem vecClone {T : Type} (I : core.clone.Clone T) (h : ∀ x, I.clone x = ok x) (v : alloc.vec.Vec T) :
    alloc.vec.CloneVec.clone I v = ok v := by
  obtain ⟨s', e, h⟩ := spec_imp_exists (Slice.clone_spec (clone := I.clone) (s := v.slice) fun x _ => h x)
  simp [alloc.vec.CloneVec.clone, e, ← h]
theorem toVec_eq {T : Type} (I : core.clone.Clone T) (h : ∀ x, I.clone x = ok x) (s : Slice T) :
    alloc.slice.Slice.to_vec I s = ok (vec s.val) := by
  obtain ⟨⟨s'⟩, e, rfl⟩ := spec_imp_exists (alloc.slice.Slice.to_vec_spec I s fun x _ => h x)
  rw [e]; exact congrArg ok (vec_eq (by simp))
theorem opClone (a : Op) : Op.Insts.CoreCloneClone.clone a = ok a := by
  unfold Op.Insts.CoreCloneClone.clone
  cases a <;> simp [Std.lift, Words.Insts.CoreCloneClone.clone, Wire.Insts.CoreCloneClone.clone,
    vecClone (BuiltinClone _) (fun _ => rfl), vecClone Wire.Insts.CoreCloneClone (fun _ => rfl)]
theorem nodeClone (a : Node) : Node.Insts.CoreCloneClone.clone a = ok a := by
  unfold Node.Insts.CoreCloneClone.clone
  simp [Std.lift, opClone, base.Ring.Insts.CoreCloneClone.clone, Shape.Insts.CoreCloneClone.clone]

variable [W : Fact Words64]
theorem umax : Usize.max = 18446744073709551615 := by rw [Usize.max, Usize.numBits, UScalarTy.numBits, W.out]; norm_num
theorem word_val {n : ℕ} (h : n < 2 ^ 64) : (word n).val = n := by
  show (BitVec.ofNat _ n).toNat = n
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by simpa [UScalarTy.numBits, show System.Platform.numBits = 64 from W.out] using h)
theorem vec_val {α : Type} {l : List α} (h : l.length < 2 ^ 64) : (vec l).val = l := by
  rw [vec, dif_pos (by rw [umax]; omega), alloc.vec.Vec.from_val]
theorem snoc_val {α : Type} {v : alloc.vec.Vec α} (x : α) (h : v.val.length < 2 ^ 63) : (snoc v x).val = v.val ++ [x] :=
  vec_val (by simp; omega)
omit W in
theorem idx {T : Type} (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i = ok v.val[i.val] := by
  refine eq_ok ?_
  step as ⟨x, hx⟩
  exact hx
omit W in
theorem sidx {T : Type} (v : Slice T) (i : Usize) (h : i.val < v.val.length) : Slice.index_usize v i = ok v.val[i.val] := by
  refine eq_ok ?_
  step as ⟨x, hx⟩
  exact hx
omit W in
theorem idxMut {T : Type} (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T) v i = ok (v.val[i.val], fun x => vec (v.val.set i.val x)) := by
  refine eq_ok ?_
  step as ⟨x, hx, hy⟩
  refine Prod.ext hx ?_
  rw [hy]; funext x; exact vec_eq (by simp)
omit W in
theorem idx' {T : Type} {v : alloc.vec.Vec T} {i : Usize} {x : T} (h : v.val[i.val]? = some x) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i = ok x := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 h; exact idx _ _ hi
omit W in
theorem idxMut' {T : Type} {v : alloc.vec.Vec T} {i : Usize} {x : T} (h : v.val[i.val]? = some x) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T) v i = ok (x, fun y => vec (v.val.set i.val y)) := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 h; exact idxMut _ _ hi
theorem push_eq {T : Type} (v : alloc.vec.Vec T) (x : T) (h : v.val.length < 2 ^ 63) : v.push x = ok (snoc v x) := by
  refine eq_ok ?_
  have := umax
  step as ⟨y, hy⟩
  exact vec_eq hy
theorem add_eq (a b : Usize) (h : a.val + b.val < 2 ^ 64) : a + b = ok (word (a.val + b.val)) := by
  refine eq_ok ?_
  have := umax
  step as ⟨y, hy⟩
  exact word_eq hy
theorem mul_eq (a b : Usize) (h : a.val * b.val < 2 ^ 64) : a * b = ok (word (a.val * b.val)) := by
  refine eq_ok ?_
  have := umax
  step as ⟨y, hy⟩
  exact word_eq hy
omit W in
theorem sub_eq (a b : Usize) (h : b.val ≤ a.val) : a - b = ok (word (a.val - b.val)) := by
  refine eq_ok ?_
  step as ⟨y, hy⟩
  exact word_eq (by omega)
omit W in
theorem div_eq (a b : Usize) (h : 0 < b.val) : a / b = ok (word (a.val / b.val)) := by
  refine eq_ok ?_
  step as ⟨y, hy⟩
  exact word_eq hy
omit W in
theorem ceil_eq (a b : Usize) (h : 0 < b.val) : core.num.Usize.div_ceil a b = ok (word (upTo a.val b.val)) := by
  refine eq_ok ?_
  step as ⟨y, hy⟩
  exact word_eq hy
omit W in
theorem max_eq (a b : Usize) : core.cmp.Ord.max.trait_default core.cmp.OrdUsize a b = ok (word (max a.val b.val)) := by
  refine eq_ok ?_
  step as ⟨y, hy⟩
  refine word_eq ?_
  rw [hy]; simp
omit W in
theorem empty_eq {T : Type} (v : alloc.vec.Vec T) : alloc.vec.Vec.is_empty Global v = ok (decide (v.val = [])) := by
  refine eq_ok ?_
  step as ⟨y, hy⟩
  rw [hy, Bool.eq_iff_iff]; simp
omit W in
theorem multiple_eq (a b : Usize) (h : 0 < b.val) : core.num.Usize.is_multiple_of a b = ok (decide (b.val ∣ a.val)) := by
  refine eq_ok ?_
  step as ⟨y, hy⟩
  rw [Bool.eq_iff_iff, hy, decide_eq_true_iff, Nat.dvd_iff_mod_eq_zero]
theorem last_eq {T : Type} (v : alloc.vec.Vec T) (x : T) (h : v.val.length < 2 ^ 63) : (snoc v x).len - 1#usize = ok (word v.val.length) := by
  rw [sub_eq _ _ (by simp [snoc_val x h])]
  simp [snoc_val x h]

/-! ## Steps of the builder -/
omit W
theorem bind_run {α β : Type} (x : Makes α) (f : α → Makes β) (c : Program) : (x >>= f) c = f (x c).1 (x c).2 := rfl
theorem pure_run {α : Type} (a : α) (c : Program) : (pure a : Makes α) c = (a, c) := rfl
theorem map_run {α β : Type} (f : α → β) (x : Makes α) (c : Program) : (f <$> x) c = (f (x c).1, (x c).2) := rfl
/-- The program after a rule. -/
def ruled (c : Program) (p : Prop) : Program := (rule p c).2
@[simp] theorem ruled_plan (c : Program) (p : Prop) : (ruled c p).plan = c.plan := rfl
theorem ruled_refused (c : Program) (p : Prop) : (ruled c p).refused = false ↔ c.refused = false ∧ p := by simp [ruled, rule]
theorem ruled_ruled (c : Program) (p q : Prop) : ruled (ruled c p) q = ruled c (p ∧ q) := by
  simp only [ruled, rule]; congr 1; by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]
theorem ruled_congr (c : Program) {p q : Prop} (h : p ↔ q) : ruled c p = ruled c q := by rw [propext h]
theorem ruled_true (c : Program) {p : Prop} (h : p) : ruled c p = c := by simp [ruled, rule, h]
theorem need_eq (c : Program) (b : Bool) : Program.need c b = ok (ruled c (b = true)) := by
  unfold Program.need; simp [ruled, rule]

end Refine.LargeEngine.Build
