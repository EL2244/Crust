import Refine.RimeEarned.Proof.Groups.Base
import Refine.Mldsa.Proof.EncodeBase
import Rust.RimeEarnedGroups.Funs
/-! # Tools for results, strings and packed polynomials -/
noncomputable section
namespace Refine.RimeEarned.Groups
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed Under rq ri si vq vi)
open Fips204.Keccak (cshake256 encodeString)
open Rime (ascii xorBytes)
open RimeCappedAny (subsets)
open Basics
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {ρ : Row}
/-! ## Results -/
theorem branch_ok {α ε : Type} (x : α) :
    core.result.Result.Insts.CoreOpsTry.branch (.Ok x : core.result.Result α ε) = ok (.Continue x) := rfl
theorem branch_err {α ε : Type} (e : ε) :
    core.result.Result.Insts.CoreOpsTry.branch (.Err e : core.result.Result α ε) = ok (.Break (.Err e)) := rfl
theorem residual_err {α : Type} (e : Abort) : core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual α
    (core.convert.FromSame Abort) (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
theorem cases_of {α β : Type} {P : α → β → Prop} {r : Res α} {s : Except Why β} (h : Gives P r s) :
    (∃ a b, r = .Ok a ∧ s = .ok b ∧ P a b) ∨ ∃ e, r = .Err e ∧ s = .error (why e) := by
  cases r <;> cases s
  · exact h.elim
  · exact .inl ⟨_, _, rfl, rfl, h⟩
  · exact .inr ⟨_, rfl, congrArg _ (Eq.symm h)⟩
  · exact h.elim
theorem then_ok {α ε β : Type} {a : α} {f : core.ops.control_flow.ControlFlow (core.result.Result core.convert.Infallible ε) α → Result β}
    {post : β → Prop} (h : f (.Continue a) ⦃ post ⦄) :
    (core.result.Result.Insts.CoreOpsTry.branch (.Ok a : core.result.Result α ε) >>= f) ⦃ post ⦄ := by rwa [branch_ok, bind_tc_ok]
theorem then_err {α ε β : Type} {e : ε} {f : core.ops.control_flow.ControlFlow (core.result.Result core.convert.Infallible ε) α → Result β}
    {post : β → Prop} (h : f (.Break (.Err e)) ⦃ post ⦄) :
    (core.result.Result.Insts.CoreOpsTry.branch (.Err e : core.result.Result α ε) >>= f) ⦃ post ⦄ := by rwa [branch_err, bind_tc_ok]
theorem then_leave {β γ : Type} {e : Abort} {g : Res β → Result γ} {post : γ → Prop} (h : g (.Err e) ⦃ post ⦄) :
    (core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual β (core.convert.FromSame Abort) (.Err e) >>= g)
      ⦃ post ⦄ := by rwa [residual_err, bind_tc_ok]
theorem leave_spec {β : Type} {e : Abort} {post : Res β → Prop} (h : post (.Err e)) :
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual β (core.convert.FromSame Abort) (.Err e) ⦃ post ⦄ := by
  rw [residual_err]; exact (spec_ok _).2 h
theorem try_then {α β γ δ : Type} {P : α → β → Prop} {Q : γ → δ → Prop} {r : Res α} {s : Except Why β} (h : Gives P r s)
    {f : core.ops.control_flow.ControlFlow (core.result.Result core.convert.Infallible Abort) α → Result (Res γ)}
    {g : β → Except Why δ} (hb : ∀ e, f (.Break (.Err e)) = ok (.Err e))
    (hc : ∀ a b, s = .ok b → P a b → f (.Continue a) ⦃ (Gives Q · (g b)) ⦄) :
    (core.result.Result.Insts.CoreOpsTry.branch r >>= f) ⦃ (Gives Q · (s >>= g)) ⦄ := by
  rcases cases_of h with ⟨a, b, rfl, rfl, hp⟩ | ⟨e, rfl, rfl⟩
  · rw [branch_ok, bind_tc_ok]; exact hc a b rfl hp
  · rw [branch_err, bind_tc_ok, hb]; exact (spec_ok _).2 rfl
theorem gives_mono {α β : Type} {P Q : α → β → Prop} {r : Res α} {s : Except Why β} (h : Gives P r s)
    (hp : ∀ a b, s = .ok b → P a b → Q a b) : Gives Q r s := by
  rcases cases_of h with ⟨a, b, rfl, rfl, c⟩ | ⟨e, rfl, rfl⟩
  exacts [hp a b rfl c, rfl]
theorem ok_bind {α β : Type} (a : α) (f : α → Except Why β) : (Except.ok a >>= f) = f a := rfl
theorem err_bind {α β : Type} (w : Why) (f : α → Except Why β) : (Except.error w >>= f) = .error w := rfl
theorem pure_ok {α : Type} (a : α) : (pure a : Except Why α) = .ok a := rfl

/-! ## Words and strings -/
theorem identity_val : ext.IDENTITY.val = 2592 := by unfold ext.IDENTITY; rfl
theorem kem_val : ext.KEM.val = 1568 := by unfold ext.KEM; rfl
theorem signature_val : ext.SIGNATURE.val = 4627 := by unfold ext.SIGNATURE; rfl
theorem from16_spec (x : U16) : lift (core.convert.num.FromUsizeU16.from x) ⦃ r => r.val = x.val ⦄ := by simp [lift]
theorem cast16 (a : Usize) (h : a.val < 2 ^ 16) : (UScalar.cast .U16 a).val = a.val := by scalar_tac
theorem length_of {l : List U8} {x : Bytes} (h : bytes l = x) : l.length = x.length := by rw [← h, bytes_length]
theorem arr_bytes {N : Usize} {a : Array U8 N} {x : Bytes} (h : bytes a.val = x) : bytes a.to_slice.val = x := by simpa using h
theorem arr_length {N : Usize} {a : Array U8 N} {x : Bytes} (h : bytes a.val = x) : x.length = N.val := by
  rw [← h, bytes_length]; exact a.property
theorem deref_bytes {w : alloc.vec.Vec U8} {x : Bytes} (h : bytes w.val = x) : bytes (alloc.vec.Vec.deref w).val = x := by
  rw [deref_val, h]
theorem join_bytes {a b : Slice U8} {x y : Bytes} (ha : bytes a.val = x) (hb : bytes b.val = y) (h : x.length + y.length ≤ 2 ^ 31) :
    pack.join a b ⦃ r => bytes r.val = x ++ y ⦄ := by
  have := usize_big; have := length_of ha; have := length_of hb
  exact spec_mono (join_spec a b (by simp only [Slice.length]; omega)) fun r hr => by rw [hr, bytes_append, ha, hb]
theorem extend_bytes {a : alloc.vec.Vec U8} {b : Slice U8} {x y : Bytes} (ha : bytes a.val = x) (hb : bytes b.val = y)
    (h : x.length + y.length ≤ 2 ^ 31) : alloc.vec.Vec.extend_from_slice core.clone.CloneU8 a b ⦃ r => bytes r.val = x ++ y ⦄ := by
  have := usize_big; have := length_of ha; have := length_of hb
  exact spec_mono (extend_spec a b (by omega)) fun r hr => by rw [hr, bytes_append, ha, hb]
theorem vec_bytes {s : Slice U8} {x : Bytes} (h : bytes s.val = x) :
    alloc.slice.Slice.to_vec core.clone.CloneU8 s ⦃ r => bytes r.val = x ⦄ := spec_mono (to_vec_spec s) fun r hr => by rw [hr, h]
theorem same_bytes {a b : Slice U8} {x y : Bytes} (ha : bytes a.val = x) (hb : bytes b.val = y) :
    wipe.same a b ⦃ r => (r = true ↔ x = y) ⦄ := spec_mono (same_spec a b) fun r hr => by rw [hr, ← ha, ← hb, bytes_inj]
theorem slice_to {s : Slice U8} {x : Bytes} (h : bytes s.val = x) (e : Usize) (he : e.val ≤ x.length) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) s { «end» := e } ⦃ r => bytes r.val = x.take e.val ⦄ := by
  have := length_of h
  step as ⟨r, hr⟩
  rw [hr, ← h, ← bytes_take]; simp [List.slice]
theorem slice_from {s : Slice U8} {x : Bytes} (h : bytes s.val = x) (a : Usize) (ha : a.val ≤ x.length) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) s { start := a } ⦃ r => bytes r.val = x.drop a.val ⦄ := by
  have := length_of h
  step as ⟨r, hr⟩
  rw [hr, ← h, ← bytes_drop]
theorem slice_part {s : Slice U8} {x : Bytes} (h : bytes s.val = x) (a e : Usize) {n : ℕ} (hn : e.val = a.val + n) (he : e.val ≤ x.length) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) s { start := a, «end» := e }
      ⦃ r => bytes r.val = part x a.val n ⦄ := by
  have := length_of h
  step as ⟨r, hr⟩
  rw [hr, ← h, part, ← bytes_drop, ← bytes_take]; simp [List.slice, hn]
theorem owned_length (v : List (alloc.vec.Vec U8)) : (owned v).length = v.length := by simp [owned]
theorem owned_get (v : List (alloc.vec.Vec U8)) {k : ℕ} (hk : k < v.length) : bytes v[k].val = (owned v)[k]! := by
  rw [getElem!_pos _ _ (by simpa [owned])]; simp [owned]
theorem same_list (l m : List U8) : core.cmp.sameList core.cmp.PartialEqU8 l m = ok (decide (l = m)) := by
  unfold core.cmp.sameList
  split
  · exact core.cmp.listEq_lawful _ (fun x y => by simp) l m
  · next h => rw [decide_eq_false fun e => h (by rw [e])]
theorem slice_array_eq {N : Usize} (s : Slice U8) (b : Array U8 N) :
    Slice.Insts.CoreCmpPartialEqArray.eq core.cmp.PartialEqU8 s b = ok (decide (s.val = b.val)) := same_list _ _
theorem slice_array_ne {N : Usize} (s : Slice U8) (b : Array U8 N) :
    Slice.Insts.CoreCmpPartialEqArray.ne core.cmp.PartialEqU8 s b = ok (decide (s.val ≠ b.val)) := by
  unfold Slice.Insts.CoreCmpPartialEqArray.ne; rw [same_list, map_eq_pure_bind, bind_tc_ok]; simp [pure]
/-- A test that refuses at c, where the text needs p. -/
theorem gate {γ δ : Type} {Q : γ → δ → Prop} {c p : Prop} [Decidable c] {e : Abort} {w : Why} {k : Result (Res γ)}
    {g : Unit → Except Why δ} (hc : c ↔ ¬ p) (hw : why e = w) (hk : p → k ⦃ (Gives Q · (g ())) ⦄) :
    (if c then ok (.Err e) else k) ⦃ (Gives Q · (need p w >>= g)) ⦄ := by
  split_ifs with h
  · rw [need_neg (hc.1 h)]; exact (spec_ok _).2 hw
  · have : p := by by_contra q; exact h (hc.2 q)
    rw [need_pos this]; exact hk this
/-- A test that goes on at c. -/
theorem gate' {γ δ : Type} {Q : γ → δ → Prop} {c p : Prop} [Decidable c] {e : Abort} {w : Why} {k : Result (Res γ)}
    {g : Unit → Except Why δ} (hc : c ↔ p) (hw : why e = w) (hk : p → k ⦃ (Gives Q · (g ())) ⦄) :
    (if c then k else ok (.Err e)) ⦃ (Gives Q · (need p w >>= g)) ⦄ := by
  split_ifs with h
  · rw [need_pos (hc.1 h)]; exact hk (hc.1 h)
  · rw [need_neg fun q => h (hc.2 q)]; exact (spec_ok _).2 hw
theorem ne_len (s : Slice U8) (n : Usize) : ((Slice.len s != n) = true) ↔ ¬ (bytes s.val).length = n.val := by
  simp [UScalar.eq_equiv]
theorem vec_part {s : alloc.vec.Vec U8} {x : Bytes} (h : bytes s.val = x) (a e : Usize) {n : ℕ} (hn : e.val = a.val + n)
    (he : e.val ≤ x.length) : alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice U8) s { start := a, «end» := e }
      ⦃ r => bytes r.val = part x a.val n ⦄ := by
  have := length_of h
  step as ⟨r, hr⟩
  rw [hr, ← h, part, ← bytes_drop, ← bytes_take]; simp [List.slice, hn]
theorem part_length {α : Type} (x : List α) {i n : ℕ} (h : i + n ≤ x.length) : (part x i n).length = n := by
  simp [part]; omega
theorem copy_into {N : Usize} (a : Array U8 N) {s : Slice U8} {x : Bytes} (h : bytes s.val = x) (hl : x.length = N.val) :
    core.slice.Slice.copy_from_slice core.marker.CopyU8 a.to_slice s ⦃ r => bytes (a.from_slice r).val = x ⦄ := by
  have := length_of h
  step as ⟨r, hr⟩
  rw [hr, Array.from_slice_val _ _ (by omega), h]
theorem le_two (i : Usize) (h : i.val < 2 ^ 16) : bytes (core.num.U16.to_le_bytes (UScalar.cast .U16 i)).val = le 2 i.val := by
  rw [u16_to_le, cast16 i h]
theorem zeros_bytes (N : Usize) : bytes (Array.repeat N 0#u8).val = zeros N.val := by simp [zeros, bytes, byte]
/-- Polynomial l of the string from place a on. -/
theorem unpack_at {b : Slice U8} {x : Bytes} (h : bytes b.val = x) (i : Usize) (e : U32) (he : 1 ≤ e.val ∧ e.val ≤ 32) {a l : ℕ}
    (hi : i.val = a + 32 * e.val * l) (hl : i.val + 32 * e.val ≤ x.length) : mldsa.encode.unpack b i e
      ⦃ w => Under (2 ^ e.val) w ∧ ∀ c < 256, ((w.val[c]!).val : ℤ) = unpacked e.val (x.drop a) (256 * l + c) ⦄ := by
  have := length_of h
  refine spec_mono (Mldsa.unpack_spec b i e he.1 he.2 (by omega)) fun w ⟨h1, h2⟩ => ⟨h1, fun c hc => ?_⟩
  rw [← unpack_entry _ _ _ _ he.1 hc, ← Mldsa.ri_getElem _ _ hc, h2, h, hi, co, getElem!_pos _ c hc, part, part, List.drop_drop]
theorem unpacked_range (e : ℕ) (x : Bytes) (p : ℕ) : 0 ≤ unpacked e x p ∧ unpacked e x p < 2 ^ e := by
  rw [unpacked, bitsToInteger_part]
  exact ⟨Int.natCast_nonneg _, by exact_mod_cast Nat.mod_lt _ (Nat.two_pow_pos e)⟩
theorem Words.at {n v X} (h : Words n v X) {l c : ℕ} (hl : l < n) (hc : c < 256) : (((v[l]!).val[c]!).val : ℤ) = X (256 * l + c) := by
  have := h.2 (256 * l + c) (by omega)
  rwa [show (256 * l + c) / 256 = l by omega, show (256 * l + c) % 256 = c by omega] at this
theorem Words.of_at {n} {v : List Poly} {X : ℕ → ℤ} (hl : v.length = n)
    (h : ∀ l < n, ∀ c < 256, (((v[l]!).val[c]!).val : ℤ) = X (256 * l + c)) : Words n v X :=
  ⟨hl, fun p hp => by rw [h _ (by omega) _ (by omega), Nat.div_add_mod]⟩
theorem packed_succ (e n : ℕ) (X : ℕ → ℤ) :
    packed e (n + 1) X = packed e n X ++ simpleBitPack (.ofFn fun c => X (256 * n + c)) (2 ^ e - 1) := by
  simp [packed, polys, Vector.toList_ofFn, List.ofFn_succ_last, -List.ofFn_succ]
/-- One more polynomial after n packed ones. -/
theorem pack_next {y : List U8} {z : Slice U8} {a n : ℕ} {X : ℕ → ℤ} (e : U32) (he : 1 ≤ e.val ∧ e.val ≤ 32)
    (hw : Mldsa.Written z.val y a (packed e.val n X)) (w : Poly) (hu : Under (2 ^ e.val) w)
    (hx : ∀ c < 256, ((w.val[c]!).val : ℤ) = X (256 * n + c)) (i : Usize) (hi : i.val = a + 32 * e.val * n)
    (hl : i.val + 32 * e.val ≤ y.length) : mldsa.encode.pack w e z i ⦃ r => Mldsa.Written r.val y a (packed e.val (n + 1) X) ⦄ := by
  refine spec_mono (Mldsa.pack_spec w e z i he.1 he.2 hu (by rw [hw.length]; exact hl)) fun r hr => ?_
  have er : ri w = .ofFn fun c => X (256 * n + c) := Mldsa.ri_ext fun j hj => by rw [Vector.getElem_ofFn]; exact hx j hj
  rw [packed_succ, ← er]
  exact hw.append hr (by rw [packed_length _ _ _ he.1, hi])
/-- Packing what was unpacked gives the string back. -/
theorem packed_unpacked {e : ℕ} (he : 0 < e) (x : Bytes) : ∀ n, 32 * e * n ≤ x.length → packed e n (unpacked e x) = x.take (32 * e * n)
  | 0, _ => by simp [packed, polys]
  | n + 1, h => by
    rw [Nat.mul_succ] at h
    have : (Vector.ofFn fun c : Fin 256 => unpacked e x (256 * n + c)) = simpleBitUnpack (part x (32 * e * n) (32 * e)) (2 ^ e - 1) :=
      Vector.ext fun j hj => by rw [Vector.getElem_ofFn, ← unpack_entry _ _ _ _ he hj, co, getElem!_pos _ j hj]
    rw [packed_succ, packed_unpacked he x n (by omega), this,
      pack_simpleBitUnpack _ _ (by rw [Mldsa.bitlen_mask, part_length _ h]), Nat.mul_succ, List.take_add, part]
end Refine.RimeEarned.Groups
