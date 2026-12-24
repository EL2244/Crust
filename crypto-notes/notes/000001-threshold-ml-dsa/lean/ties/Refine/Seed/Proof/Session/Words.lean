import Refine.Seed.Proof.Session.Layout
import Rust.Seed.Funs.Session

/-! # Words that hold values, and the calls on them -/

namespace Refine.Seed.Session.Proof

open Aeneas Aeneas.Std Aeneas.Std.WP varve Refine.Seed Refine.Seed.Session Classical
open Finset Refine.Seed.Proof Rust Result ControlFlow
open _root_.Seed (through hankel)
open _root_.Seed.Session (Member Point Pairs dom members dealers missing nodes runOf)

/-! ## Steps that change nothing -/

theorem deref_eq {T : Type} (v : alloc.vec.Vec T) : v.deref = v.slice := by
  exact Slice.ext _ _ (Rust.deref_val v)
@[simp] theorem slice_val {T : Type} (v : alloc.vec.Vec T) : v.slice.val = v.val := rfl
@[simp] theorem mk_val {T : Type} (s : Slice T) : (alloc.vec.Vec.mk s).val = s.val := rfl
theorem new_val (T : Type) : (alloc.vec.Vec.new T).val = [] := rfl

/-- The calls that only wrap, borrow or branch. -/
theorem wraps :
    (∀ {Z : Type} (i : zeroize.Zeroize Z) x, zeroize.Zeroizing.new i x = ok ⟨x⟩) ∧
    (∀ {Z : Type} (i : zeroize.Zeroize Z) x, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref i x = ok x.val) ∧
    (∀ {Z : Type} (i : zeroize.Zeroize Z) x,
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut i x = ok (x.val, fun y => ⟨y⟩)) ∧
    (∀ {T : Type} (v : alloc.vec.Vec T), alloc.vec.Vec.deref_mut v = (v.slice, fun s => ⟨s⟩)) ∧
    (∀ {T : Type} (v : alloc.vec.Vec T), v.deref = v.slice) ∧ (∀ {T : Type} (x : T), lift x = ok x) ∧
    (∀ {T : Type} (i : core.marker.Copy T) x, ct.open i x = ok x) ∧
    (∀ {T : Type} (x : T), core.option.Option.Insts.CoreOpsTry_traitTry.branch (some x) = ok (.Continue x)) ∧
    (∀ {T : Type}, core.option.Option.Insts.CoreOpsTry_traitTry.branch (none : Option T) = ok (.Break none)) ∧
    (∀ {T E : Type} (x : T), core.result.Result.Insts.CoreOpsTry.branch (E := E) (.Ok x) = ok (.Continue x)) ∧
    (∀ {T E : Type} (e : E), core.result.Result.Insts.CoreOpsTry.branch (T := T) (.Err e) = ok (.Break (.Err e))) ∧
    (∀ (T : Type) x, core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual T x = ok none) ∧
    (∀ (T : Type) {E : Type} (e : E), core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual T
      (core.convert.FromSame E) (.Err e) = ok (.Err e)) ∧
    (∀ {T : Type} (o : Option T), core.option.Option.as_ref o = ok o) ∧
    (∀ {T : Type} (o : Option T), core.option.Option.take o = (o, none)) ∧
    (∀ {T : Type} (x : T), session.need (some x) = ok (.Ok x)) ∧ (∀ {T : Type}, session.need (none : Option T) = ok (.Err .TooFew)) ∧
    (∀ (T : Type) n, alloc.vec.Vec.with_capacity T n = alloc.vec.Vec.new T) ∧
    (∀ {T : Type} x, core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault T) x = ok (x, alloc.vec.Vec.new T)) ∧
    (∀ {T : Type} (A : Type) (v : alloc.vec.Vec T), alloc.vec.Vec.is_empty A v = ok v.val.isEmpty) ∧
    (∀ {T : Type} (o : Option T), core.option.Option.is_none o = o.isNone) ∧
    ∀ {T : Type} (o : Option T), core.option.Option.is_some o = o.isSome := by
  refine ⟨?_, ?_, ?_, ?_, deref_eq, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
    first
      | rfl
      | simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from,
          core.mem.take, alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_tc_ok]

theorem ret {α : Type} {x : α} {p : α → Prop} (h : p x) : (ok x : Result α) ⦃ p ⦄ := (spec_ok x).2 h

theorem extend16 (v : alloc.vec.Vec U16) (s : Slice U16) (h : v.val.length + s.val.length ≤ Usize.max) :
    alloc.vec.Vec.extend_from_slice core.clone.CloneU16 v s ⦃ r => r.val = v.val ++ s.val ⦄ :=
  extend_spec' core.clone.CloneU16 (fun _ => rfl) v s h

theorem to_vec16 (s : Slice U16) : alloc.slice.Slice.to_vec core.clone.CloneU16 s ⦃ r => r.val = s.val ⦄ := by
  obtain ⟨s', e, rfl⟩ := spec_imp_exists (Slice.clone_spec (clone := core.clone.CloneU16.clone) (s := s) fun _ _ => rfl)
  simp [alloc.slice.Slice.to_vec, e]

theorem small_fits {n : ℕ} (h : n < 2 ^ 32) : n ≤ Usize.max := by have := usize_big; omega

theorem cast8' {ty : UScalarTy} (x : UScalar ty) (h : x.val < 256) : (UScalar.cast .U8 x).val = x.val := by
  simp; omega
theorem castSize (x : U16) : (UScalar.cast .Usize x).val = x.val := by simp

/-! ## Words that hold values -/

/-- The words v hold the values l. -/
def Is (v : List U16) (l : List F) : Prop := nats v = residues l

theorem is_iff {v : List U16} {l : List F} : Is v l ↔ Reduced v ∧ fvs v = l := by
  constructor
  · intro h
    refine ⟨fun x hx => ?_, ?_⟩
    · have : x.val ∈ residues l := h ▸ List.mem_map_of_mem hx
      obtain ⟨y, -, hy⟩ := List.mem_map.1 this
      exact hy ▸ ZMod.val_lt y
    · have := congrArg (List.map fun n : ℕ => (n : F)) h
      simp [nats, residues, List.map_map, Function.comp_def] at this
      exact this
  · rintro ⟨h, rfl⟩
    simp only [Is, nats, residues, fvs, List.map_map]
    exact List.map_congr_left fun x hx => (val_cast (h x hx)).symm

namespace Is
variable {v w : List U16} {l m : List F}
theorem red (h : Is v l) : Reduced v := (is_iff.1 h).1
theorem eq (h : Is v l) : fvs v = l := (is_iff.1 h).2
theorem len (h : Is v l) : v.length = l.length := by simpa [nats, residues] using congrArg List.length h
theorem nil : Is [] [] := rfl
theorem append (h : Is v l) (g : Is w m) : Is (v ++ w) (l ++ m) := by
  simp only [Is, nats, residues, List.map_append] at *; rw [h, g]
theorem take (h : Is v l) (n : ℕ) : Is (v.take n) (l.take n) := by
  simp only [Is, nats, residues, List.map_take] at *; rw [h]
theorem drop (h : Is v l) (n : ℕ) : Is (v.drop n) (l.drop n) := by
  simp only [Is, nats, residues, List.map_drop] at *; rw [h]
theorem slice (h : Is v l) (a b : ℕ) : Is (List.slice a b v) ((l.drop a).take (b - a)) := (h.drop a).take _
theorem small (h : Is v l) : ∀ x ∈ v, x.val < 4096 := fun x hx => by have := h.red x hx; omega
theorem getD (h : Is v l) (c : ℕ) : fv v[c]! = l.getD c 0 := by
  rw [← h.eq]
  by_cases h : c < v.length
  · simp [fvs, List.getD_eq_getElem?_getD, h]
  · rw [getElem!_neg v c h, List.getD_eq_default _ _ (by simpa [fvs] using h)]; rfl
theorem inj (h : Is v l) (g : Is w l) : v = w := nats_injective (h.trans g.symm)
theorem of_numbers {M : Finset F} (h : nats v = numbers M) : Is v (rising M) := h
end Is

/-- Rows of words that hold rows of values. -/
def Are (v : List (alloc.vec.Vec U16)) (l : List (List F)) : Prop := v.map words = l.map residues

theorem Are.len {v l} (h : Are v l) : v.length = l.length := by simpa using congrArg List.length h
theorem Are.at {v l} (h : Are v l) (k : ℕ) (hk : k < v.length) : Is v[k].val (l[k]'(h.len ▸ hk)) := by
  have := List.getElem_of_eq h (i := k) (by simpa using hk)
  rwa [List.getElem_map, List.getElem_map] at this
theorem Are.getD {v l} (h : Are v l) (k : ℕ) (hk : k < v.length) : Is v[k].val (l.getD k []) := by
  rw [List.getD_eq_getElem _ _ (h.len ▸ hk)]; exact h.at k hk
theorem Are.concat {v l x y} (h : Are v l) (g : Is x.val y) : Are (v ++ [x]) (l ++ [y]) := by
  simp only [Are, List.map_append, List.map_singleton] at *; rw [h, words, g]
theorem Are.slice {v l} (h : Are v l) (a b : ℕ) : Are (List.slice a b v) ((l.drop a).take (b - a)) := by
  simp only [Are, List.slice, List.map_take, List.map_drop] at *; rw [h]

theorem add_is (a b : Slice U16) {l m : List F} (ha : Is a.val l) (hb : Is b.val m) (h : l.length ≤ m.length) :
    field.add_assign a b ⦃ r => Is r.val (List.zipWith (· + ·) l m) ⦄ :=
  spec_mono (add_assign_spec a b (by rw [Slice.length, Slice.length, ha.len, hb.len]; exact h)) fun r hr =>
    is_iff.2 (by rwa [ha.eq, hb.eq] at hr)
theorem sub_is (a b : Slice U16) {l m : List F} (ha : Is a.val l) (hb : Is b.val m) (h : l.length ≤ m.length) :
    field.sub_assign a b ⦃ r => Is r.val (List.zipWith (· - ·) l m) ⦄ :=
  spec_mono (sub_assign_spec a b (by rw [Slice.length, Slice.length, ha.len, hb.len]; exact h) hb.red) fun r hr =>
    is_iff.2 (by rwa [ha.eq, hb.eq] at hr)

theorem mix_length (w : List F) (ys : List (List F)) (n : ℕ) : (mix w ys n).length = n := by simp [mix]

/-- The sum of the first k rows under weights, from place s on. -/
theorem combine_is (w : Slice U16) (rows : Slice (alloc.vec.Vec U16)) (which : Slice Usize) (s n : Usize)
    {lw : List F} {ys : List (List F)} {k : ℕ} (hw : Is w.val lw) (hr : Are rows.val ys)
    (hf : which.val.map (·.val) = List.range k) (hk : k ≤ 387) (h1 : k ≤ lw.length) (h2 : k ≤ ys.length)
    (h3 : ∀ y ∈ ys.take k, s.val + n.val ≤ y.length) (h4 : s.val + n.val ≤ Usize.max) :
    field.combine w rows which s n ⦃ r => Is r.val (mix lw ((ys.take k).map (·.drop s.val)) n.val) ⦄ := by
  have lf : which.val.length = k := by simpa using congrArg List.length hf
  have vf : ∀ c (h : c < which.val.length), which.val[c].val = c := fun c h => by
    have := List.getElem_of_eq hf (i := c) (by simpa using h)
    rwa [List.getElem_map, List.getElem_range] at this
  have lr := hr.len
  have lw' := hw.len
  refine spec_mono (combine_spec w rows which s n (by show which.val.length ≤ _; omega)
    (by show which.val.length ≤ w.val.length; omega) hw.red h4 fun c => ?_) ?_
  · have hc : c.val < which.val.length := c.isLt
    have e : which.val[c].val = c.val := vf c.val hc
    have hc' : c.val < rows.val.length := by omega
    have g := hr.at _ hc'
    rw [e, getElem!_pos rows.val c.val hc']
    refine ⟨hc', ?_, fun i _ => Reduced.at g.red _⟩
    have := h3 (ys[c.val]'(by omega)) (List.mem_take_iff_getElem.2 ⟨c.val, by omega, rfl⟩)
    rw [← g.len] at this; exact this
  · rintro r ⟨r1, r2, r3⟩
    refine is_iff.2 ⟨r2, List.ext_getElem (by rw [mix_length, fvs, List.length_map]; exact r1) fun i h4 h5 => ?_⟩
    have h6 : i < r.length := by rwa [fvs, List.length_map] at h4
    simp only [mix, List.getElem_ofFn]
    refine Eq.trans (List.getElem_map _) ((r3 ⟨i, h6⟩).trans ?_)
    refine Fintype.sum_equiv (finCongr (by simp only [Slice.length, List.length_map, List.length_take]; omega)) _ _ fun c => ?_
    have hc : c.val < which.val.length := c.isLt
    have e : which.val[c].val = c.val := vf c.val hc
    have hc' : c.val < rows.val.length := by omega
    rw [e, getElem!_pos rows.val c.val hc', (hr.at _ hc').getD]
    simp only [Fin.getElem_fin, List.getElem_map, finCongr_apply, Fin.val_cast, List.getElem_take, getD_drop]
    congr 1
    exact hw.getD c.val

theorem lagrange_length (xs : List F) (x : F) : (lagrange xs x).length = xs.length := by simp [lagrange]

theorem weights_is (xs : Slice U16) (x : U16) {lx : List F} (hx : Is xs.val lx) :
    field.weights xs x ⦃ r => Is r.val (lagrange lx (fv x)) ⦄ :=
  spec_mono (weights_spec xs x hx.red) fun r hr => is_iff.2 (by rwa [hx.eq] at hr)

theorem through_is (xs : Slice U16) (rows : Slice (alloc.vec.Vec U16)) (n : Usize) (x : U16) {lx : List F}
    {ys : List (List F)} (hx : Is xs.val lx) (hr : Are rows.val ys) (hk : lx.length ≤ 387) (h2 : lx.length ≤ ys.length)
    (h3 : ∀ y ∈ ys.take lx.length, n.val ≤ y.length) :
    field.through xs rows n x ⦃ r => Is r.val (mix (lagrange lx (fv x)) (ys.take lx.length) n.val) ⦄ := by
  unfold field.through
  (try dsimp only); refine spec_bind (weights_is xs x hx) ?_; rintro w hw
  (try dsimp only); refine spec_bind (first_spec _) ?_; rintro f hf
  have := combine_is w.deref rows f.deref 0#usize n (k := lx.length) (by rw [deref_eq]; exact hw) hr
    (by rw [deref_eq, slice_val, hf, ← hx.len]; simp) hk (lagrange_length ..).ge h2 (by simpa using h3) (by scalar_tac)
  simpa using this

theorem packF_length (l : List F) : (packF l).length = packedLen l.length := by simp [packF, pack12_length, residues]

theorem pack_is (a : Slice U16) (out : alloc.vec.Vec U8) {l : List F} (ha : Is a.val l)
    (ho : out.val.length + packedLen l.length ≤ Usize.max) :
    field.pack a out ⦃ r => nats r.val = nats out.val ++ packF l ⦄ :=
  spec_mono (pack_spec a out ha.small (by rw [Slice.length, ha.len]; exact ho)) fun r hr => by rw [hr, packF, ← ha]
theorem packed_is (a : Slice U16) {l : List F} (ha : Is a.val l) (ho : packedLen l.length ≤ Usize.max) :
    open.packed a ⦃ r => nats r.val = packF l ⦄ :=
  spec_mono (packed_spec a ha.small (by rw [Slice.length, ha.len]; exact ho)) fun r hr => by rw [hr, packF, ← ha]

theorem residues_cast {v : List ℕ} (h : ∀ x ∈ v, x < 3329) : residues (v.map (Nat.cast : ℕ → F)) = v := by
  rw [residues, List.map_map]
  conv_rhs => rw [← List.map_id v]
  exact List.map_congr_left fun x hx => val_cast (h x hx)
theorem cast_residues (l : List F) : (residues l).map (Nat.cast : ℕ → F) = l := by
  simp [residues, List.map_map, Function.comp_def]
theorem unpack12_lt {b v : List ℕ} {n : ℕ} (h : unpack12 b n = some v) :
    b.length = packedLen n ∧ v.length = n ∧ ∀ x ∈ v, x < 3329 := by
  unfold unpack12 at h
  split_ifs at h with c
  obtain rfl := Option.some.inj h
  exact ⟨c.1, cands_length b n, c.2⟩
theorem unpackF_map (b : List ℕ) (n : ℕ) : (unpackF b n).map residues = unpack12 b n := by
  unfold unpackF
  cases h : unpack12 b n with
  | none => rfl
  | some v => simp [residues_cast (unpack12_lt h).2.2]
theorem unpackF_some {b : List ℕ} {n : ℕ} {l : List F} (h : unpackF b n = some l) :
    b.length = packedLen n ∧ l.length = n ∧ ((∀ x ∈ b, x < 256) → packF l = b) := by
  obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨a1, a2, a3⟩ := unpack12_lt hv
  exact ⟨a1, by simpa using a2, fun hb => by rw [packF, residues_cast a3]; exact (unpack12_some hb hv).1⟩
theorem unpackF_packF (l : List F) : unpackF (packF l) l.length = some l := by
  have := unpack12_pack12 (residues l) fun x hx => by
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx; exact ZMod.val_lt y
  rw [residues, List.length_map, ← residues] at this
  rw [unpackF, packF, this, Option.map_some, cast_residues]

theorem unpack_is (s : Slice U8) (n : Usize) (hn : packedLen n.val ≤ Usize.max) :
    field.unpack s n ⦃ r => match unpackF (nats s.val) n.val with
      | none => r = none
      | some l => ∃ v, r = some v ∧ Is v.val l ⦄ :=
  spec_mono (unpack_spec s n hn) fun r hr => by
    rw [← unpackF_map] at hr
    cases h : unpackF (nats s.val) n.val <;> cases r <;> simp_all [Is]

theorem nats_lt (l : List U8) : ∀ x ∈ nats l, x < 256 := fun x hx => by
  obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx; scalar_tac
theorem nats_append {ty : UScalarTy} (l m : List (UScalar ty)) : nats (l ++ m) = nats l ++ nats m := List.map_append
theorem nats_take {ty : UScalarTy} (l : List (UScalar ty)) (n : ℕ) : nats (l.take n) = (nats l).take n := List.map_take
theorem nats_drop {ty : UScalarTy} (l : List (UScalar ty)) (n : ℕ) : nats (l.drop n) = (nats l).drop n := List.map_drop
theorem nats_slice {ty : UScalarTy} (l : List (UScalar ty)) (a b : ℕ) :
    nats (List.slice a b l) = ((nats l).drop a).take (b - a) := by simp [List.slice, nats, List.map_take, List.map_drop]

theorem bytesOf_dig (a : Std.Array U8 48#usize) : Log.bytesOf (dig a) = nats a.val := by
  apply List.ext_getElem (by simp [Log.bytesOf, nats])
  intro i h1 h2
  have : i < a.val.length := by simpa [nats] using h2
  simp only [Log.bytesOf, nats, dig, Rust.byte, List.getElem_ofFn, List.getElem_map, getElem!_pos a.val i this]
theorem keyBytes_key (a : Std.Array U8 32#usize) : keyBytes (key a) = nats a.val := by
  apply List.ext_getElem (by simp [keyBytes, nats])
  intro i h1 h2
  have : i < a.val.length := by simpa [nats] using h2
  simp only [keyBytes, nats, key, Rust.byte, List.getElem_ofFn, List.getElem_map, getElem!_pos a.val i this]
theorem bytesOf_length (d : Dig) : (Log.bytesOf d).length = 48 := by simp [Log.bytesOf]
theorem bytesOf_inj {d e : Dig} (h : Log.bytesOf d = Log.bytesOf e) : d = e :=
  funext fun i => Fin.ext (congrFun (List.ofFn_injective h) i)
theorem dig_inj {a b : Std.Array U8 48#usize} (h : dig a = dig b) : a = b :=
  Std.Array.ext _ _ (nats_injective (by rw [← bytesOf_dig, ← bytesOf_dig, h]))
theorem dig_zero : dig (Array.repeat 48#usize 0#u8) = 0 := by
  funext i; unfold dig; rw [Array.repeat_val, getElem!_pos _ _ (by simp), List.getElem_replicate]; rfl
theorem key_zero : key (Array.repeat 32#usize 0#u8) = 0 := by
  funext i; unfold key; rw [Array.repeat_val, getElem!_pos _ _ (by simp), List.getElem_replicate]; rfl

end Refine.Seed.Session.Proof
