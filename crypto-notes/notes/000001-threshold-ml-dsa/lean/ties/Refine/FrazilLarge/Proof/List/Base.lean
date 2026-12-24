import Refine.FrazilLarge.Statement.List
import Refine.LargeEngine.Proof.Pointed.Elems
import Refine.SeedEngine.Proof.K
import Refine.SeedEngine.Proof.Hash
import Refine.SeedEngine.Proof.Wire
import Refine.SeedEngine.Proof.Order
/-! # The claims on other files, sizes and small steps -/
noncomputable section
namespace Refine.FrazilLarge.Lists
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_large Refine.SeedEngine Refine.SeedEngine.Proof Refine.LargeEngine Classical
open frazil_large.profile (Profile)
open frazil_large.list (Signer Position)
open frazil_large.stock (Attempt Kit Load)
open seed_engine (Abort)
open Common (Bytes)
open Refine.Mldsa (read Gives)
open Refine.Frazil (Ident Chosen challengeBytes under)

/-- The claims on the calls that a list makes. -/
class Given : Prop where
  words : Words64
  rows : Rows
  parts : Parts
  sets : Sets
  digests : Digests
  weights : Weights
  points : Points
  items : Items
  stocks : Stocks
  derives : Derives
  lawful : Lawful
  onPoints : OnPoints
  copies : LargeEngine.Copies

/-! ## Lists and bytes -/
section
variable {T : Type}
theorem index_eq (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i = ok v.val[i.val] := by
  obtain ⟨x, e, rfl⟩ := spec_imp_exists (alloc.vec.Vec.index_usize_spec v i h)
  rw [alloc.vec.Vec.index_slice_index, e]
theorem index_eq' (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) : v.index_usize i = ok v.val[i.val] := by
  rw [← alloc.vec.Vec.index_slice_index, index_eq v i h]
theorem index_mut_eq (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T) v i = ok (v.val[i.val], v.set i) := by
  obtain ⟨⟨x, y⟩, e, rfl, rfl⟩ := spec_imp_exists (alloc.vec.Vec.index_mut_usize_spec v i h)
  rw [alloc.vec.Vec.index_mut_slice_index, e]
theorem index_mut_eq' (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) : v.index_mut_usize i = ok (v.val[i.val], v.set i) := by
  rw [← alloc.vec.Vec.index_mut_slice_index, index_mut_eq v i h]
theorem slice_index_eq (v : Slice T) (i : Usize) (h : i.val < v.val.length) : Slice.index_usize v i = ok v.val[i.val] := by
  obtain ⟨x, e, rfl⟩ := spec_imp_exists (Slice.index_usize_spec v i h)
  exact e
theorem full_slice {N : Usize} (a : Array T N) : core.array.Array.index (core.ops.index.IndexSlice
    (core.slice.index.SliceIndexRangeFullSlice T)) a () = ok a.to_slice := rfl
theorem set_ne! [Inhabited T] (l : List T) {a b : ℕ} (x : T) (h : a ≠ b) : (l.set a x)[b]! = l[b]! := by
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne h]
theorem set_self! [Inhabited T] (l : List T) {a : ℕ} (x : T) (h : a < l.length) : (l.set a x)[a]! = x := by
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_self h]
theorem flat_length {β : Type} {f : T → List β} {n : ℕ} {l : List T} (h : ∀ x ∈ l, (f x).length = n) :
    (l.flatMap f).length = n * l.length := by
  rw [List.length_flatMap, List.map_congr_left (g := fun _ => n) h]; simp [Nat.mul_comm]
end
theorem nats_inj {ty : UScalarTy} {a b : List (UScalar ty)} (h : nats a = nats b) : a = b :=
  List.map_injective_iff.2 (fun _ _ e => UScalar.eq_of_val_eq e) h
theorem ints_inj {ty : IScalarTy} {a b : List (IScalar ty)} (h : ints a = ints b) : a = b :=
  List.map_injective_iff.2 (fun _ _ e => IScalar.eq_of_val_eq e) h
theorem nats_at {ty : UScalarTy} (l : List (UScalar ty)) {i : ℕ} (h : i < l.length) : (nats l)[i]! = l[i].val := by simp [nats, h]
theorem nats_getD {ty : UScalarTy} (l : List (UScalar ty)) (i : ℕ) : (nats l).getD i 0 = l[i]!.val := by
  by_cases h : i < l.length
  · simp [nats, h]
  · simp [nats, h]
theorem ints_getD {ty : IScalarTy} (l : List (IScalar ty)) {i : ℕ} (h : i < l.length) : (ints l).getD i 0 = l[i].val := by simp [ints, h]
theorem array_inj {N : Usize} {a b : Array U8 N} (e : bytes a.val = bytes b.val) : a = b := Std.Array.ext _ _ (bytes_injective e)
theorem low_byte (x : Usize) : [byte (UScalar.cast .U8 x)] = le 1 x.val := by
  rw [← le_one, UScalar.cast_val_eq, ← le_mod 1 x.val]; rfl
theorem grown {a b : List U8} {x : Bytes} (h : bytes a = bytes b ++ x) : a.length = b.length + x.length := by
  simpa using congrArg List.length h
theorem zero_bytes (N : Usize) : bytes (Array.repeat N 0#u8).val = zeros N.val := by simp [bytes, zeros]; exact .inr rfl
@[simp] theorem short_length (k : Bytes) (s : String) (x : Bytes) : (short k s x).length = 32 := by simp [short, Refine.Mldsa.read]
@[simp] theorem kBytes_length (y : K) : (kBytes y).length = 32 := by simp [kBytes]
@[simp] theorem under_length (t : Tape) (x : Bytes) : (under t x).length = x.length := by simp [under, xorBytes, Refine.Mldsa.read]
@[simp] theorem pointBytes_length (y : Pt .Wide) : (pointBytes y).length = 64 := by simp [pointBytes]
theorem each_turns {s : ℕ} (h : s ≤ 4) : 256 / 2 ^ s * 2 ^ s = 256 := by interval_cases s <;> rfl
theorem one_usize : (UScalar.cast_fromBool .Usize true).val = 1 := by simp
theorem one_u8 : (UScalar.cast_fromBool .U8 true).val = 1 := by simp
theorem times_one {ty : UScalarTy} (x : UScalar ty) : x * UScalar.cast_fromBool ty true = ok x := by
  obtain ⟨y, e, h⟩ := spec_imp_exists (UScalar.mul_spec (x := x) (y := UScalar.cast_fromBool ty true) (by simp only [UScalar.cast_fromBool_val_eq, Bool.toNat_true, mul_one]; scalar_tac))
  rw [e, show y = x from UScalar.eq_of_val_eq (h.trans (by simp))]
theorem point_val : view.POINT.val = 64 := by unfold view.POINT; rfl

/-! ## Values, refusals and dry streams -/
section
variable {α β : Type}
theorem try_inj {a b : Except Abort α} : @Eq (Try α) (some a) (some b) ↔ a = b := Option.some_inj
theorem bind_some {x : Try α} {f : α → Try β} {z : Except Abort β} :
    (x >>= f) = some z ↔ (∃ e, x = some (.error e) ∧ z = .error e) ∨ ∃ a, x = some (.ok a) ∧ f a = some z := by
  rcases x with _ | e | a
  · exact ⟨fun h => (nomatch h), by rintro (⟨_, ⟨⟩, -⟩ | ⟨_, ⟨⟩, -⟩)⟩
  · exact ⟨fun h => .inl ⟨e, rfl, (Option.some.inj h).symm⟩, by rintro (⟨_, ⟨⟩, rfl⟩ | ⟨_, ⟨⟩, -⟩); rfl⟩
  · exact ⟨fun h => .inr ⟨a, rfl, h⟩, by rintro (⟨_, ⟨⟩, -⟩ | ⟨_, ⟨⟩, h⟩); exact h⟩
theorem pure_some {a : α} {z : Except Abort α} : (pure a : Try α) = some z ↔ z = .ok a :=
  ⟨fun h => (Option.some.inj h).symm, fun h => h ▸ rfl⟩
theorem need_pos {c : Prop} (h : c) (e : Abort) (f : Unit → Try β) : (need c e >>= f) = f () := by rw [need, if_pos h]; rfl
theorem need_neg {c : Prop} (h : ¬ c) (e : Abort) (f : Unit → Try β) : (need c e >>= f) = some (.error e) := by rw [need, if_neg h]; rfl
theorem must_some (e : Abort) (a : α) (f : α → Try β) : (must e (some a) >>= f) = f a := rfl
theorem must_none (e : Abort) (f : α → Try β) : (must e none >>= f) = some (.error e) := rfl
end

/-! ## Rules -/
theorem holds_eq (s : Signer) (rule : U64) : Signer.holds s rule = ok true := rfl
theorem rules : rule.COVER = ok 128#u64 ∧ rule.PAIRS = ok 4194304#u64 ∧ rule.MU = ok 2097152#u64 ∧ rule.DIGEST = ok 2048#u64 ∧
    rule.USE = ok 131072#u64 ∧ rule.POSITION = ok 65536#u64 ∧ rule.OWNER = ok 4096#u64 ∧ rule.EACH_BLIND = ok 4#u64 ∧
    rule.CHALLENGE = ok 1048576#u64 ∧ rule.COIN_BLIND = ok 2#u64 ∧ rule.WRAPPED_MACS = ok 8#u64 ∧ rule.GIVEN_MACS = ok 8388608#u64 ∧
    rule.EACH_TRACE = ok 262144#u64 ∧ rule.MACS = ok 16#u64 ∧ rule.NEXT_KEY = ok 8192#u64 ∧ rule.TOLD = ok 524288#u64 ∧
    rule.TRUE = ok 64#u64 ∧ rule.OWN_POINT = ok 32#u64 ∧ rule.SHOWING = ok 32768#u64 := by
  unfold rule.COVER rule.PAIRS rule.MU rule.DIGEST rule.USE rule.POSITION rule.OWNER rule.EACH_BLIND rule.CHALLENGE
    rule.COIN_BLIND rule.WRAPPED_MACS rule.GIVEN_MACS rule.EACH_TRACE rule.MACS rule.NEXT_KEY rule.TOLD rule.TRUE
    rule.OWN_POINT rule.SHOWING
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Sizes -/
theorem row_sizes {p : Profile} (h : Listed p) (few : p.few = false) : 2 ≤ p.terms.f.val ∧ p.terms.f.val ≤ 33 ∧ p.terms.f.val + 1 < p.t.val ∧
    p.t.val ≤ 67 ∧ p.t.val ≤ p.terms.n.val ∧ p.terms.n.val ≤ 100 ∧ 1 ≤ p.terms.slots.val ∧ p.terms.slots.val ≤ 17 := by
  obtain ⟨x, hx, -, e⟩ := h.row
  have s := h.terms.2.2.1
  simp only [few, Bool.false_eq_true, if_false] at e
  rw [Option.mem_def] at hx
  unfold table at hx
  split at hx <;> cases hx <;> omega
variable [G : Given]
theorem umax : Usize.max = 18446744073709551615 := by rw [Usize.max, Usize.numBits, UScalarTy.numBits, G.words]; norm_num
theorem part_self {k : Profile} (h : Listed k) : Part k k := ⟨_, _, ((G.rows G.words).2.2.2.2 k h).1⟩
theorem seated {k : Profile} (h : Listed k) : Seated k := ⟨k, h, part_self h⟩
instance lawsBit : Laws large_engine.base.Bit.Insts.Large_engineBaseBaseU64 .Bit := (G.lawful G.words).1.toLaws
instance lawsSmall : Laws large_engine.base.Small.Insts.Large_engineBaseBaseU32 .Small := (G.lawful G.words).2.1.toLaws
instance lawsWide : Laws large_engine.base.Wide.Insts.Large_engineBaseBaseU64 .Wide := (G.lawful G.words).2.2.1.toLaws
theorem push_at {T : Type} (v : alloc.vec.Vec T) (x : T) (h : v.val.length < 2 ^ 60) :
    alloc.vec.Vec.push v x ⦃ r => r.val = v.val ++ [x] ⦄ := alloc.vec.Vec.push_spec v x (by have := umax; omega)
omit G in
theorem _root_.Refine.FrazilLarge.FitSigner.row {s : Signer} (h : FitSigner s) : Listed s.share.group.profile := h.share.1.group.row
omit G in
theorem _root_.Refine.FrazilLarge.FitSigner.sizes {s : Signer} (h : FitSigner s) :
    2 ≤ s.share.group.profile.terms.f.val ∧ s.share.group.profile.terms.f.val ≤ 33 ∧
      s.share.group.profile.terms.f.val + 1 < s.share.group.profile.t.val ∧ s.share.group.profile.t.val ≤ 67 ∧
      s.share.group.profile.t.val ≤ s.share.group.profile.terms.n.val ∧ s.share.group.profile.terms.n.val ≤ 100 ∧
      1 ≤ s.share.group.profile.terms.slots.val ∧ s.share.group.profile.terms.slots.val ≤ 17 ∧
      s.share.me.val < s.share.group.profile.terms.n.val ∧ s.layer.val.val.length = s.share.group.profile.terms.n.val := by
  have := row_sizes h.row h.share.2
  have := h.share.1.me
  have l := congrArg List.length h.layer
  simp only [keyList, LargeEngine.layerKeys, List.length_map, List.length_range, h.keys.2.1.1] at l
  omega

end Refine.FrazilLarge.Lists
