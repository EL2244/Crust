import Rust.NunatakStatelessKeygen.Funs.KeygenSeeds
import Rust.NunatakStatelessKeygen.Funs.Engine
import Refine.StatelessKeygen.Proof.Base
import Refine.Stateless.Proof.Wipes
/-! # Copies, tests of equality, wiping and constants -/
noncomputable section
namespace Refine.StatelessKeygen
open Aeneas Aeneas.Std Result Common Rust Classical nunatak_stateless Aeneas.Std.WP
open Refine.Stateless (Brief Words64 str8 ascii Gives)

/-! ## Copies -/

/-- A copy is the value itself. -/
class Copies {T : Type} (inst : core.clone.Clone T) : Prop where
  eq : ∀ x, inst.clone x = ok x
theorem eq_ok_of_spec {T : Type} {m : Result T} {a : T} (h : m ⦃ r => a = r ⦄) : m = ok a := by
  obtain ⟨r, e, rfl⟩ := spec_imp_exists h; exact e
@[simp] theorem vec_copy {T : Type} (inst : core.clone.Clone T) [h : Copies inst] (v : alloc.vec.Vec T) :
    alloc.vec.CloneVec.clone inst v = ok v := by
  simp [alloc.vec.CloneVec.clone, eq_ok_of_spec (Slice.clone_spec (s := v.slice) fun x _ => h.eq x)]
@[simp] theorem array_copy {T : Type} {N : Usize} (inst : core.clone.Clone T) [h : Copies inst] (a : Std.Array T N) :
    core.array.CloneArray.clone inst a = ok a :=
  eq_ok_of_spec (core.array.CloneArray.clone_spec inst a fun x _ => h.eq x)
@[simp] theorem option_copy {T : Type} (inst : core.clone.Clone T) [h : Copies inst] (a : Option T) :
    core.option.Option.Insts.CoreCloneClone.clone inst a = ok a := by
  cases a <;> simp [core.option.Option.Insts.CoreCloneClone.clone, h.eq]
instance : Copies core.clone.CloneU8 := ⟨fun _ => rfl⟩
instance : Copies core.clone.CloneU32 := ⟨fun _ => rfl⟩
instance : Copies core.clone.CloneI32 := ⟨fun _ => rfl⟩
instance : Copies core.clone.CloneUsize := ⟨fun _ => rfl⟩
instance : Copies core.clone.CloneBool := ⟨fun _ => rfl⟩
instance (T : Type) : Copies (BuiltinClone T) := ⟨fun _ => rfl⟩
instance {T : Type} (inst : core.clone.Clone T) [Copies inst] : Copies (core.clone.CloneallocvecVec inst) := ⟨vec_copy inst⟩
instance {T : Type} (N : Usize) (inst : core.clone.Clone T) [Copies inst] : Copies (core.clone.CloneArray N inst) :=
  ⟨array_copy inst⟩
@[simp] theorem fq16_copy (x) : extension.Fq16.Insts.CoreCloneClone.clone x = ok x := rfl
instance : Copies extension.Fq16.Insts.CoreCloneClone := ⟨fq16_copy⟩
@[simp] theorem window_copy (x) : engine.Window.Insts.CoreCloneClone.clone x = ok x := rfl
instance : Copies engine.Window.Insts.CoreCloneClone := ⟨window_copy⟩
@[simp] theorem proof_copy (x) : engine.Proof.Insts.CoreCloneClone.clone x = ok x := by
  simp [engine.Proof.Insts.CoreCloneClone.clone]
instance : Copies engine.Proof.Insts.CoreCloneClone := ⟨proof_copy⟩
@[simp] theorem part_copy (x) : keygen.seeds.Part.Insts.CoreCloneClone.clone x = ok x := rfl
@[simp] theorem purpose_copy (x) : keygen.seeds.Purpose.Insts.CoreCloneClone.clone x = ok x := by
  simp [keygen.seeds.Purpose.Insts.CoreCloneClone.clone, lift]
@[simp] theorem certificate_copy (x) : keygen.seeds.Certificate.Insts.CoreCloneClone.clone x = ok x := by
  simp [keygen.seeds.Certificate.Insts.CoreCloneClone.clone]
instance : Copies keygen.seeds.Certificate.Insts.CoreCloneClone := ⟨certificate_copy⟩
@[simp] theorem hello_copy (x) : keygen.seeds.Hello.Insts.CoreCloneClone.clone x = ok x := by
  simp [keygen.seeds.Hello.Insts.CoreCloneClone.clone, lift]
instance : Copies keygen.seeds.Hello.Insts.CoreCloneClone := ⟨hello_copy⟩
@[simp] theorem item_copy (x) : keygen.seeds.Item.Insts.CoreCloneClone.clone x = ok x := by
  simp [keygen.seeds.Item.Insts.CoreCloneClone.clone, lift]
instance : Copies keygen.seeds.Item.Insts.CoreCloneClone := ⟨item_copy⟩
@[simp] theorem header_copy (x) : keygen.seeds.Header.Insts.CoreCloneClone.clone x = ok x := by
  simp [keygen.seeds.Header.Insts.CoreCloneClone.clone, lift]
instance : Copies keygen.seeds.Header.Insts.CoreCloneClone := ⟨header_copy⟩
@[simp] theorem dealing_copy (x) : keygen.seeds.Dealing.Insts.CoreCloneClone.clone x = ok x := by
  simp [keygen.seeds.Dealing.Insts.CoreCloneClone.clone]
@[simp] theorem bytes_copy (x) : keygen.seeds.Bytes.Insts.CoreCloneClone.clone x = ok x := by
  simp [keygen.seeds.Bytes.Insts.CoreCloneClone.clone]
instance : Copies keygen.seeds.Bytes.Insts.CoreCloneClone := ⟨bytes_copy⟩
@[simp] theorem forward_copy (x) : keygen.seeds.Forward.Insts.CoreCloneClone.clone x = ok x := by
  simp [keygen.seeds.Forward.Insts.CoreCloneClone.clone, lift]
instance : Copies keygen.seeds.Forward.Insts.CoreCloneClone := ⟨forward_copy⟩
@[simp] theorem complaint_copy (x) : keygen.seeds.Complaint.Insts.CoreCloneClone.clone x = ok x := by
  simp [keygen.seeds.Complaint.Insts.CoreCloneClone.clone, lift]
@[step] theorem vec_copy_spec {T : Type} (inst : core.clone.Clone T) [Copies inst] (v : alloc.vec.Vec T) :
    alloc.vec.CloneVec.clone inst v ⦃ r => r = v ⦄ := by simp
@[step] theorem array_copy_spec {T : Type} {N : Usize} (inst : core.clone.Clone T) [Copies inst] (v : Std.Array T N) :
    core.array.CloneArray.clone inst v ⦃ r => r = v ⦄ := by simp
@[step] theorem option_copy_spec {T : Type} (inst : core.clone.Clone T) [Copies inst] (v : Option T) :
    core.option.Option.Insts.CoreCloneClone.clone inst v ⦃ r => r = v ⦄ := by simp
@[step] theorem proof_copy_spec (x) : engine.Proof.Insts.CoreCloneClone.clone x ⦃ r => r = x ⦄ := by simp
@[step] theorem certificate_copy_spec (x) : keygen.seeds.Certificate.Insts.CoreCloneClone.clone x ⦃ r => r = x ⦄ := by simp
@[step] theorem hello_copy_spec (x) : keygen.seeds.Hello.Insts.CoreCloneClone.clone x ⦃ r => r = x ⦄ := by simp
@[step] theorem item_copy_spec (x) : keygen.seeds.Item.Insts.CoreCloneClone.clone x ⦃ r => r = x ⦄ := by simp
@[step] theorem header_copy_spec (x) : keygen.seeds.Header.Insts.CoreCloneClone.clone x ⦃ r => r = x ⦄ := by simp
@[step] theorem bytes_copy_spec (x) : keygen.seeds.Bytes.Insts.CoreCloneClone.clone x ⦃ r => r = x ⦄ := by simp
@[step] theorem forward_copy_spec (x) : keygen.seeds.Forward.Insts.CoreCloneClone.clone x ⦃ r => r = x ⦄ := by simp
theorem extend_copy_spec {T : Type} (inst : core.clone.Clone T) [h : Copies inst] (v : alloc.vec.Vec T) (s : Slice T)
    (hl : v.val.length + s.val.length ≤ Usize.max) :
    alloc.vec.Vec.extend_from_slice inst v s ⦃ r => r.val = v.val ++ s.val ⦄ := extend_spec' inst h.eq v s hl

/-! ## Tests of equality -/

/-- The tests decide equality. -/
class Decides {T : Type} (inst : core.cmp.PartialEq T T) : Prop where
  eq : ∀ x y, inst.eq x y = ok (decide (x = y))
  ne : ∀ x y, inst.ne x y = ok (decide (x ≠ y))
theorem allM_zip {T : Type} (f : T × T → Result Bool) (hf : ∀ x y, f (x, y) = ok (decide (x = y))) :
    ∀ a b : List T, a.length = b.length → List.allM f (a.zip b) = ok (decide (a = b))
  | [], [], _ => by simp [pure]
  | x :: a, y :: b, h => by
    by_cases e : x = y
    · simp [List.allM, hf, e, allM_zip f hf a b (by simpa using h)]
    · simp [List.allM, hf, e, pure]
theorem anyM_zip {T : Type} (f : T × T → Result Bool) (hf : ∀ x y, f (x, y) = ok (decide (x ≠ y))) :
    ∀ a b : List T, a.length = b.length → List.anyM f (a.zip b) = ok (decide (a ≠ b))
  | [], [], _ => by simp [pure]
  | x :: a, y :: b, h => by
    by_cases e : x = y
    · simp [List.anyM, hf, e, anyM_zip f hf a b (by simpa using h)]
    · simp [List.anyM, hf, e, pure]
theorem vec_ext {T : Type} {a b : alloc.vec.Vec T} : a = b ↔ a.val = b.val :=
  ⟨fun e => e ▸ rfl, fun e => by ext1; exact e⟩
theorem arr_ext {T : Type} {N : Usize} {a b : Std.Array T N} : a = b ↔ a.val = b.val :=
  ⟨fun e => e ▸ rfl, fun e => by ext1; exact e⟩
@[simp] theorem arrays_eq {T : Type} {N : Usize} (inst : core.cmp.PartialEq T T) [h : Decides inst] (a b : Std.Array T N) :
    core.array.equality.PartialEqArray.eq inst a b = ok (decide (a = b)) := by
  unfold core.array.equality.PartialEqArray.eq
  rw [if_pos (by simp), allM_zip _ (fun x y => by simp [h.ne]) _ _ (by simp)]
  simp [arr_ext]
@[simp] theorem arrays_ne {T : Type} {N : Usize} (inst : core.cmp.PartialEq T T) [h : Decides inst] (a b : Std.Array T N) :
    core.array.equality.PartialEqArray.ne inst a b = ok (decide (a ≠ b)) := by
  simp [core.array.equality.PartialEqArray.ne]
@[simp] theorem vecs_eq {T : Type} (inst : core.cmp.PartialEq T T) [h : Decides inst] (a b : alloc.vec.Vec T) :
    alloc.vec.partial_eq.PartialEqVec.eq inst a b = ok (decide (a = b)) := by
  unfold alloc.vec.partial_eq.PartialEqVec.eq
  split
  · rw [allM_zip _ (fun x y => h.eq x y) _ _ (by assumption)]; simp [vec_ext]
  · rename_i c; rw [decide_eq_false fun e => c (by rw [e])]
@[simp] theorem vecs_ne {T : Type} (inst : core.cmp.PartialEq T T) [h : Decides inst] (a b : alloc.vec.Vec T) :
    alloc.vec.partial_eq.PartialEqVec.ne inst a b = ok (decide (a ≠ b)) := by
  unfold alloc.vec.partial_eq.PartialEqVec.ne
  split
  · rw [anyM_zip _ (fun x y => h.ne x y) _ _ (by assumption)]; simp [vec_ext]
  · rename_i c; have : a ≠ b := fun e => c (by rw [e])
    simp [this]
@[simp] theorem slices_eq {T : Type} (inst : core.cmp.PartialEq T T) [h : Decides inst] (a b : Slice T) :
    core.slice.cmp.PartialEqSlice.eq inst a b = ok (decide (a.val = b.val)) := by
  unfold core.slice.cmp.PartialEqSlice.eq
  split
  · rw [allM_zip _ (fun x y => by simp [h.ne]) _ _ (by assumption)]
  · rename_i c; rw [decide_eq_false fun e => c (by simp [Slice.length, e])]
@[simp] theorem options_eq {T : Type} (inst : core.cmp.PartialEq T T) [h : Decides inst] (a b : Option T) :
    core.option.Option.Insts.CoreCmpPartialEqOption.eq inst a b = ok (decide (a = b)) := by
  cases a <;> cases b <;> simp [core.option.Option.Insts.CoreCmpPartialEqOption.eq, h.eq]
@[simp] theorem contains_mem {T : Type} (inst : core.cmp.PartialEq T T) [h : Decides inst] (s : Slice T) (x : T) :
    core.slice.Slice.contains inst s x = ok (decide (x ∈ s.val)) := by
  convert contains_eq inst (fun x y => by convert h.eq x y) s x
instance : Decides core.cmp.PartialEqU8 :=
  ⟨fun x y => by simp [core.cmp.impls.PartialEqU8.eq, liftFun2], fun x y => by simp [core.cmp.impls.PartialEqU8.ne, liftFun2]⟩
instance : Decides core.cmp.PartialEqU32 :=
  ⟨fun x y => by simp [core.cmp.impls.PartialEqU32.eq, liftFun2], fun x y => by simp [core.cmp.impls.PartialEqU32.ne, liftFun2]⟩
instance : Decides core.cmp.PartialEqUsize :=
  ⟨fun x y => by simp [core.cmp.impls.PartialEqUsize.eq, liftFun2],
    fun x y => by simp [core.cmp.impls.PartialEqUsize.ne, liftFun2]⟩
instance {T : Type} (inst : core.cmp.PartialEq T T) [Decides inst] : Decides (core.cmp.PartialEqVec inst) :=
  ⟨fun x y => by convert vecs_eq inst x y, fun x y => by convert vecs_ne inst x y⟩
instance {T : Type} (N : Usize) (inst : core.cmp.PartialEq T T) [Decides inst] :
    Decides (Array.Insts.CoreCmpPartialEqArray N inst) := 
  ⟨fun x y => by convert arrays_eq inst x y, fun x y => by convert arrays_ne inst x y⟩
theorem Decides.of_eq {T : Type} {inst : core.cmp.PartialEq T T} (h : ∀ x y, inst.eq x y = ok (decide (x = y)))
    (d : inst.ne = core.cmp.PartialEq.ne.trait_default inst) : Decides inst :=
  ⟨h, fun x y => by simp [d, core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, h]⟩
@[simp] theorem fq16_eq (x y) : extension.Fq16.Insts.CoreCmpPartialEqFq16.eq x y = ok (decide (x = y)) := by
  simp [extension.Fq16.Insts.CoreCmpPartialEqFq16.eq]
instance : Decides extension.Fq16.Insts.CoreCmpPartialEqFq16 := .of_eq (fun x y => by convert fq16_eq x y) rfl
@[simp] theorem proof_eq (x y) : engine.Proof.Insts.CoreCmpPartialEqProof.eq x y = ok (decide (x = y)) := by
  cases x; cases y; simp [engine.Proof.Insts.CoreCmpPartialEqProof.eq]; split <;> simp_all
instance : Decides engine.Proof.Insts.CoreCmpPartialEqProof := .of_eq proof_eq rfl
@[simp] theorem item_eq (x y) : keygen.seeds.Item.Insts.CoreCmpPartialEqItem.eq x y = ok (decide (x = y)) := by
  cases x; cases y; simp [keygen.seeds.Item.Insts.CoreCmpPartialEqItem.eq]; split_ifs <;> simp_all
instance : Decides keygen.seeds.Item.Insts.CoreCmpPartialEqItem := .of_eq item_eq rfl
@[simp] theorem hello_eq (x y) : keygen.seeds.Hello.Insts.CoreCmpPartialEqHello.eq x y = ok (decide (x = y)) := by
  cases x; cases y; simp [keygen.seeds.Hello.Insts.CoreCmpPartialEqHello.eq]; split_ifs <;> simp_all
instance : Decides keygen.seeds.Hello.Insts.CoreCmpPartialEqHello := .of_eq hello_eq rfl
@[simp] theorem shared_ne {T : Type} (inst : core.cmp.PartialEq T T) [h : Decides inst] (a b : T) :
    core.cmp.impls.PartialEqShared.ne inst a b = ok (decide (a ≠ b)) := h.ne a b
theorem bytes_arr_inj {N : Usize} {a b : Std.Array U8 N} : bytes a.val = bytes b.val ↔ a = b := by rw [bytes_inj, arr_ext]
theorem bytes_vec_inj {a b : alloc.vec.Vec U8} : bytes a.val = bytes b.val ↔ a = b := by rw [bytes_inj, vec_ext]
theorem strings_inj {N : Usize} {a b : List (Std.Array U8 N)} : strings a = strings b ↔ a = b :=
  List.map_injective_iff.2 (fun _ _ h => bytes_arr_inj.1 h) |>.eq_iff
theorem mem_strings {N : Usize} {l : List (Std.Array U8 N)} {x : Std.Array U8 N} : bytes x.val ∈ strings l ↔ x ∈ l := by
  simp [strings, ← arr_ext]

/-! ## Wiping returns -/

open Refine.Nunatak (Clears) in
instance clearsFq16 : Clears (zeroize.Zeroize.Blanket extension.Fq16.Insts.ZeroizeDefaultIsZeroes) :=
  ⟨fun _ => by
    simp [zeroize.Zeroize.Blanket.zeroize, extension.Fq16.Insts.CoreDefaultDefault.default, core.default.DefaultArray.default]⟩
open Refine.Nunatak (Clears) in
instance clearsPart : Clears (zeroize.Zeroize.Blanket keygen.seeds.Part.Insts.ZeroizeDefaultIsZeroes) :=
  ⟨fun _ => by
    simp [zeroize.Zeroize.Blanket.zeroize, keygen.seeds.Part.Insts.CoreDefaultDefault.default, core.default.DefaultArray.default]⟩
open Refine.Nunatak (Clears) in
instance clearsOption {Z : Type} (inst : zeroize.Zeroize Z) [h : Clears inst] :
    Clears (nunatak_stateless.core.option.Option.Insts.ZeroizeZeroize inst) :=
  ⟨fun x => by
    cases x with
    | none => simp [core.option.Option.Insts.ZeroizeZeroize.zeroize]
    | some x =>
      obtain ⟨m, e, -⟩ := spec_imp_exists (h.returns x)
      simp [core.option.Option.Insts.ZeroizeZeroize.zeroize, e]⟩

/-! ## Constants -/

theorem one_shl (k : I32) (n : ℕ) (x : Usize) (hk : k.val = n) (hn : n < 32) (hx : x.val = 2 ^ n) : 1#usize <<< k = ok x := by
  have hb : 32 ≤ System.Platform.numBits := by cases System.Platform.numBits_eq <;> omega
  have hs : 2 ^ 32 ≤ Usize.size := by rw [Usize.size_def, Usize.numBits_def]; exact Nat.pow_le_pow_right (by norm_num) hb
  refine eq_ok_of_spec ?_
  step as ⟨r, e, _⟩
  have : k.val.toNat = n := by simp [hk]
  have l : 2 ^ n < 2 ^ 32 := Nat.pow_lt_pow_right (by norm_num) hn
  refine UScalar.eq_of_val_eq ?_
  rw [e, hx, this, Nat.one_shiftLeft, Nat.mod_eq_of_lt (by omega)]

@[simp] theorem faults : keygen.seeds.FAULTS = 1#usize := by unfold keygen.seeds.FAULTS; rfl
@[simp] theorem draws : params.DRAWS = 4#u8 := by unfold params.DRAWS; rfl
@[simp] theorem quorum : keygen.seeds.QUORUM = ok 3#usize := by
  unfold keygen.seeds.QUORUM; rw [faults]; exact eq_ok_of_spec (by step*)
@[simp] theorem commits : keygen.seeds.COMMITS = ok 3#usize := by
  unfold keygen.seeds.COMMITS; rw [faults, parties_eq]; exact eq_ok_of_spec (by step*)
@[simp] theorem task_cap : keygen.seeds.TASK_CAP = ok 4096#usize := by
  unfold keygen.seeds.TASK_CAP; exact one_shl _ 12 _ rfl (by norm_num) rfl
@[simp] theorem deal_body_len : keygen.seeds.DEAL_BODY = ok 96#usize := by
  unfold keygen.seeds.DEAL_BODY; exact eq_ok_of_spec (by step*)
@[simp] theorem masked_cap : keygen.seeds.MASKED_CAP = ok 256#usize := by
  unfold keygen.seeds.MASKED_CAP; exact eq_ok_of_spec (by step*)
@[simp] theorem ek_len : ext.EK_LEN = 1568#usize := by unfold ext.EK_LEN; rfl
@[simp] theorem ct_len : ext.CT_LEN = 1568#usize := by unfold ext.CT_LEN; rfl
@[simp] theorem id_pk_len : ext.ID_PK_LEN = 1952#usize := by unfold ext.ID_PK_LEN; rfl
@[simp] theorem id_sig_len : ext.ID_SIG_LEN = 3309#usize := by unfold ext.ID_SIG_LEN; rfl

/-! ## Numbers and places -/

@[simp] theorem n4_cast (x : Usize) : n4 (UScalar.cast .U32 x).val = n4 x.val := by
  rw [UScalar.cast_val_eq]
  simp only [le, UScalarTy.numBits, List.range_succ, List.range_zero, List.nil_append, List.map_append, List.map_cons,
    List.map_nil, List.append_cancel_left_eq, List.cons_append, List.cons.injEq, Fin.ext_iff, Fin.val_ofNat, and_true]
  omega
@[simp] theorem n1_cast (x : Usize) : n1 (UScalar.cast .U8 x).val = n1 x.val := by
  rw [UScalar.cast_val_eq]
  simp [le, UScalarTy.numBits, Fin.ext_iff]
theorem n1_byte (x : U8) : n1 x.val = [Rust.byte x] := by
  have := x.hBounds
  simp [le, Fin.ext_iff]
@[simp] theorem owned_getElem! (l : List (alloc.vec.Vec U8)) (i : ℕ) : (owned l)[i]! = bytes (l[i]!).val := by
  by_cases h : i < l.length
  · simp [owned, h]
  · simp [owned, h]; rfl
theorem strings_getElem! {N : Usize} {l : List (Std.Array U8 N)} {i : ℕ} (h : i < l.length) :
    (strings l)[i]! = bytes (l[i]!).val := by simp [strings, h]
@[simp] theorem strings_length {N : Usize} (l : List (Std.Array U8 N)) : (strings l).length = l.length := by simp [strings]
@[simp] theorem owned_length (l : List (alloc.vec.Vec U8)) : (owned l).length = l.length := by simp [owned]
theorem mem_others {a b l : ℕ} : l ∈ others a b ↔ l < 4 ∧ l ≠ a ∧ l ≠ b := by simp [others]
theorem four_getElem! {α : Type} [Inhabited α] (f : ℕ → α) {i : ℕ} (h : i < 4) : (four f)[i]! = f i := by simp [four, h]
theorem four_ext {α : Type} [Inhabited α] {l : List α} {f : ℕ → α} (hl : l.length = 4) (h : ∀ i < 4, l[i]! = f i) :
    l = four f := List.ext_getElem (by simp [hl]) fun i h1 h2 => by
  have := h i (hl ▸ h1)
  simp only [getElem!_pos l i h1] at this
  simp [four, this]

end Refine.StatelessKeygen
