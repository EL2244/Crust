import Refine.Ogive.Abs
import Refine.Rime.Proof.Base
import Rust.Std.Spec
/-! # Calls of the standard library, switches and tests of equality -/
noncomputable section
namespace Refine.Ogive
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust ogive
open Common hiding fixed part
open Fips204 (part)
open Refine.Mldsa (Gives read)

/-- Rime's lemmas name a form of its sessions, which the calls used here do not read. -/
instance rimeForm : Rime.Tie.Form := { mode := .plain }

/-! ## The operator ? on results -/
@[simp] theorem branch_ok {T E : Type} (x : T) :
    core.result.Result.Insts.CoreOpsTry.branch (.Ok x : core.result.Result T E) = ok (.Continue x) := rfl
@[simp] theorem branch_err {T E : Type} (e : E) :
    core.result.Result.Insts.CoreOpsTry.branch (.Err e : core.result.Result T E) = ok (.Break (.Err e)) := rfl
@[simp] theorem residual_err (T : Type) {E : Type} (e : E) :
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual T (core.convert.FromSame E) (.Err e) =
      ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
@[simp] theorem gave_ok {α β : Type} (R : α → β → Prop) (a b) : Gave R (.Ok a) (.ok b) = R a b := rfl
@[simp] theorem gave_err {α β : Type} (R : α → β → Prop) (e w) : Gave R (.Err e : Res α) (.error w : Step β) = (why e = w) := rfl
@[simp] theorem gave_ok_err {α β : Type} (R : α → β → Prop) (a w) : Gave R (.Ok a) (.error w : Step β) = False := rfl
@[simp] theorem gave_err_ok {α β : Type} (R : α → β → Prop) (e b) : Gave R (.Err e : Res α) (.ok b) = False := rfl
theorem need_pos {p : Prop} (h : p) (w) : need p w = .ok () := if_pos h
theorem need_neg {p : Prop} (h : ¬ p) (w) : need p w = .error w := if_neg h
@[simp] theorem step_ok {α β : Type} (a : α) (f : α → Step β) : (Except.ok a : Step α) >>= f = f a := rfl
@[simp] theorem step_err {α β : Type} (w : Why) (f : α → Step β) : (Except.error w : Step α) >>= f = .error w := rfl
@[simp] theorem step_pure {α : Type} (a : α) : (pure a : Step α) = .ok a := rfl
theorem Gave.mono {α β : Type} {R S : α → β → Prop} {r s} (h : Gave R r s) (k : ∀ a b, R a b → S a b) : Gave S r s := by
  cases r <;> cases s <;> first | exact k _ _ h | exact h
/-- The two ways in which a result can stand for a step. -/
theorem Gave.cases {α β : Type} {R : α → β → Prop} {r s} (h : Gave R r s) :
    (∃ a b, r = .Ok a ∧ s = .ok b ∧ R a b) ∨ ∃ e, r = .Err e ∧ s = .error (why e) := by
  cases r <;> cases s
  · exact False.elim h
  · exact .inl ⟨_, _, rfl, rfl, h⟩
  · exact .inr ⟨_, rfl, by rw [show why _ = _ from h]⟩
  · exact False.elim h

/-! ## Switches and holders -/
@[simp] theorem kept_eq (r) : switch.kept r = ok true := rfl
@[simp] theorem cheat_eq (a b c s) : switch.cheat a b c s = ok s := rfl
@[simp] theorem wiped_new {T : Type} (i : zeroize.Zeroize T) (x : T) : wipe.Wiped.new i x = ok x := rfl

/-! ## Equality of enums -/
theorem form_inj {a b : params.Form} : form a = form b ↔ a = b := by cases a <;> cases b <;> simp [form]
theorem form_eq (a b : params.Form) : params.Form.Insts.CoreCmpPartialEqForm.eq a b = ok (decide (form a = form b)) := by
  cases a <;> cases b <;> simp [params.Form.Insts.CoreCmpPartialEqForm.eq, read_discriminant, params.Form.read_discriminant, form]
theorem form_ne (a b : params.Form) :
    core.cmp.PartialEq.ne.trait_default params.Form.Insts.CoreCmpPartialEqForm a b = ok (decide (form a ≠ form b)) := by
  rw [ne_of_eq _ (form_eq a b)]; simp
@[simp] theorem form_three : form .Three = .three := rfl
@[simp] theorem form_pairs : form .Pairs = .pairs := rfl
@[simp] theorem form_slots : form .Slots = .slots := rfl
theorem pieces_eq (a b : params.Pieces) : params.Pieces.Insts.CoreCmpPartialEqPieces.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;> simp [params.Pieces.Insts.CoreCmpPartialEqPieces.eq, read_discriminant, params.Pieces.read_discriminant]
theorem why_inj {a b : Abort} : why a = why b ↔ a = b := by
  cases a <;> cases b <;> simp [why, UScalar.eq_equiv]
theorem abort_eq (a b : Abort) : Abort.Insts.CoreCmpPartialEqAbort.eq a b = ok (decide (why a = why b)) := by
  cases a <;> cases b <;>
    simp [Abort.Insts.CoreCmpPartialEqAbort.eq, read_discriminant, Abort.read_discriminant, why, lift, core.cmp.impls.PartialEqU16.eq, UScalar.eq_equiv]
theorem step_eq (a b : list.Step) : list.Step.Insts.CoreCmpPartialEqStep.eq a b = ok (decide (last a = last b)) := by
  cases a <;> cases b <;> simp [list.Step.Insts.CoreCmpPartialEqStep.eq, read_discriminant, list.Step.read_discriminant, last]
theorem step_ne (a b : list.Step) :
    core.cmp.PartialEq.ne.trait_default list.Step.Insts.CoreCmpPartialEqStep a b = ok (decide (last a ≠ last b)) := by
  rw [ne_of_eq _ (step_eq a b)]; simp
theorem awaits_eq (a b : session.Awaits) : session.Awaits.Insts.CoreCmpPartialEqAwaits.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;> simp [session.Awaits.Insts.CoreCmpPartialEqAwaits.eq, read_discriminant, session.Awaits.read_discriminant]
theorem end_eq (a b : session.End) : session.End.Insts.CoreCmpPartialEqEnd.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;> simp [session.End.Insts.CoreCmpPartialEqEnd.eq, read_discriminant, session.End.read_discriminant]
/-- Arrays of bytes are equal, or differ, as their bytes. -/
theorem name_eq {N : Usize} (a b : Array U8 N) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b = ok (decide (bytes a.val = bytes b.val)) := by
  rw [array_eq]; simp only [bytes_inj]; congr 1; exact decide_eq_decide.2 ⟨fun h => by rw [h], fun h => Aeneas.Std.Array.ext _ _ h⟩
theorem name_ne {N : Usize} (a b : Array U8 N) :
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a b = ok (decide (bytes a.val ≠ bytes b.val)) := by
  rw [array_ne]; simp only [ne_eq, bytes_inj]; congr 1; exact decide_eq_decide.2 (not_congr ⟨fun h => by rw [h], fun h => Aeneas.Std.Array.ext _ _ h⟩)

/-! ## Vectors -/
variable {T : Type}
theorem remove_spec [Inhabited T] (A : Type) (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.remove A v i ⦃ x w => x = v.val[i.val]! ∧ w.val = v.val.eraseIdx i.val ⦄ := by
  unfold alloc.vec.Vec.remove
  rw [List.getElem?_eq_getElem h]
  exact (spec_ok _).2 ⟨by rw [getElem!_pos v.val i.val h], by simp⟩
theorem remove_spec' (A : Type) (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.remove A v i ⦃ x w => x = v.val[i.val] ∧ w.val = v.val.eraseIdx i.val ⦄ := by
  unfold alloc.vec.Vec.remove
  rw [List.getElem?_eq_getElem h]
  exact (spec_ok _).2 ⟨rfl, by simp⟩
theorem split_off_spec {A : Type} (c : core.clone.Clone A) (v : alloc.vec.Vec T) (n : Usize) (h : n.val ≤ v.val.length) :
    alloc.vec.Vec.split_off c v n ⦃ a b => a.val = v.val.drop n.val ∧ b.val = v.val.take n.val ⦄ := by
  unfold alloc.vec.Vec.split_off
  rw [if_pos h]
  exact (spec_ok _).2 ⟨by simp [Slice.part, alloc.vec.Vec.val], by simp [Slice.part, alloc.vec.Vec.val]⟩
theorem append_spec (A : Type) (v w : alloc.vec.Vec T) (h : v.val.length + w.val.length ≤ Usize.max) :
    alloc.vec.Vec.append A v w ⦃ a b => a.val = v.val ++ w.val ∧ b.val = [] ⦄ := by
  unfold alloc.vec.Vec.append
  rw [dif_pos (by simpa using h)]
  exact (spec_ok _).2 ⟨by simp, rfl⟩
theorem clear_spec (A : Type) (v : alloc.vec.Vec T) : alloc.vec.Vec.clear A v ⦃ a => a.val = [] ⦄ := (spec_ok _).2 rfl

/-! ## Two accessors of the crate rime, and calls on words -/
@[step] theorem one_spec (x : rime.parts.Vector) : rime.parts.Vector.one x ⦃ s => s.val = (rime.arith.Pair.one x).val ⦄ :=
  (spec_ok _).2 (deref_val _)
@[step] theorem two_spec (x : rime.parts.Vector) : rime.parts.Vector.two x ⦃ s => s.val = (rime.arith.Pair.two x).val ⦄ :=
  (spec_ok _).2 (deref_val _)
@[step] theorem u8_neg_spec (x : U8) : core.num.U8.wrapping_neg x ⦃ r => r.val = (2 ^ 8 - x.val) % 2 ^ 8 ⦄ := by
  simp only [core.num.U8.wrapping_neg, spec_ok]; exact BitVec.toNat_neg x.bv
@[step] theorem i128_from_u64_spec (x : U64) : I128.Insts.CoreConvertFromU64.from x ⦃ r => r.val = x.val ⦄ := by
  have : x.val < 2 ^ 64 := x.hBounds
  rw [I128.Insts.CoreConvertFromU64.from, spec_ok, UScalar.hcast_val_eq]
  exact Int.bmod_eq_of_le (by simp [IScalarTy.numBits]) (by simp [IScalarTy.numBits]; omega)
@[step] theorem i32_from_u8_spec (x : U8) : I32.Insts.CoreConvertFromU8.from x ⦃ r => r.val = x.val ⦄ := by
  have : x.val < 2 ^ 8 := x.hBounds
  rw [I32.Insts.CoreConvertFromU8.from, spec_ok, UScalar.hcast_val_eq]
  exact Int.bmod_eq_of_le (by simp [IScalarTy.numBits]) (by simp [IScalarTy.numBits]; omega)
@[simp] theorem shared_mul (x y : Usize) : Shared0Usize.Insts.CoreOpsArithMulUsizeUsize.mul x y = x * y := rfl
@[step] theorem count_ones_spec (x : Usize) :
    core.num.Usize.count_ones x ⦃ r => r.val = ((List.range System.Platform.numBits).filter x.val.testBit).length ⦄ := by
  rw [core.num.Usize.count_ones, spec_ok]
  refine u32_mk_val _ ((List.length_filter_le ..).trans_lt ?_)
  rcases System.Platform.numBits_eq with e | e <;> simp [e]
end Refine.Ogive
