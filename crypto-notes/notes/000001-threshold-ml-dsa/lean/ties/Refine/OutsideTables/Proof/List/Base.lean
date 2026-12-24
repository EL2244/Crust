import Refine.OutsideTables.Statement.List
import Refine.OutsideTables.Proof.Calls.Shares
import Refine.Frazil.Proof.View
import Refine.SeedEngine.Proof.Large
import Refine.SeedEngine.Proof.Wire
/-! # Sums, vectors and loans for the steps of a list -/
noncomputable section
namespace Refine.OutsideTables.Proof.Sign
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust outside_tables Refine.SeedEngine Refine.SeedEngine.Proof Classical
open outside_tables.profile (Profile)
open outside_tables.forms (Both)
open outside_tables.list (Lasting Attempt Step)
open seed_engine (Abort)
open Common (Bytes)
open Refine.Mldsa (Gives read)
open Refine.SeedEngine.Large (P Fp)
open Refine.Frazil (signed residues chunk Chosen Try must drawn Sized)

/-! ## Sums of values that may be missing -/
theorem total_some {α R : Type} [AddCommMonoid R] {l : List α} {f : α → Option R} {r : R} (h : total l f = some r) :
    (∀ a ∈ l, f a = some ((f a).getD 0)) ∧ r = (l.map fun a => (f a).getD 0).sum := by
  induction l generalizing r with
  | nil => simpa [total, eq_comm] using h
  | cons a l ih =>
    simp only [total, List.mapM_cons, Option.pure_def, Option.bind_eq_bind, Option.map_eq_some_iff, Option.bind_eq_some_iff] at h
    obtain ⟨_, ⟨x, ex, t, et, e⟩, rfl⟩ := h
    cases e
    obtain ⟨h1, h2⟩ := ih (r := t.sum) (by simp [total, et])
    exact ⟨by simpa [ex] using h1, by simp [ex, h2]⟩
theorem total_fun {α R : Type} [AddCommMonoid R] {l : List α} {f : α → Option R} {r : R} (h : total l f = some r) :
    ∃ g : α → R, (∀ a ∈ l, f a = some (g a)) ∧ r = (l.map g).sum := ⟨_, total_some h⟩
theorem total_isSome {α R : Type} [AddCommMonoid R] {l : List α} {f : α → Option R} (h : ∀ a ∈ l, (f a).isSome) : (total l f).isSome := by
  induction l with
  | nil => simp [total]
  | cons a l ih =>
    obtain ⟨x, ex⟩ := Option.isSome_iff_exists.1 (h a (by simp))
    obtain ⟨t, et⟩ := Option.isSome_iff_exists.1 (ih fun b hb => h b (by simp [hb]))
    obtain ⟨u, eu, -⟩ := Option.map_eq_some_iff.1 et
    simp [total, ex, eu]
theorem sum_take_succ {α R : Type} [AddCommMonoid R] (l : List α) (g : α → R) {k : ℕ} (h : k < l.length) :
    ((l.take (k + 1)).map g).sum = ((l.take k).map g).sum + g l[k] := by
  rw [List.take_add_one, List.getElem?_eq_getElem h, List.map_append, List.sum_append]; simp

theorem splice {α : Type} (f g : ℕ → α) {n a c : ℕ} (h : a + c ≤ n) :
    ((List.range n).map f).take a ++ (List.range c).map g ++ ((List.range n).map f).drop (a + c) =
      (List.range n).map fun i => if a ≤ i ∧ i < a + c then g (i - a) else f i := by
  refine List.ext_getElem (by simp; omega) fun j h1 h2 => ?_
  simp only [List.getElem_append, List.length_append, List.length_take, List.length_map, List.length_range, List.getElem_take,
    List.getElem_map, List.getElem_range, List.getElem_drop, show min a n = a by omega]
  split
  · split
    · rw [if_neg (by omega)]
    · rw [if_pos (by omega)]
  · rw [if_neg (by omega)]; congr 1; omega
theorem window {α : Type} (f : ℕ → α) {n a c : ℕ} (h : a + c ≤ n) :
    (((List.range n).map f).drop a).take c = (List.range c).map fun i => f (a + i) :=
  List.ext_getElem (by simp; omega) fun j _ _ => by simp

/-! ## Vectors -/
theorem holds_length {ty m n} {l : List (UScalar ty)} {x : ℕ → ZMod m} (h : Holds n l x) : l.length = n := by
  simpa [residues] using congrArg List.length h
theorem holds_congr {ty m n} {l : List (UScalar ty)} {x y : ℕ → ZMod m} (h : Holds n l x) (e : ∀ i < n, x i = y i) : Holds n l y :=
  h.trans (List.map_congr_left fun i hi => by rw [e i (List.mem_range.1 hi)])
theorem has_p {l x v} (h : Has l x v) : x.p.val.length = l.1 := holds_length h.1
theorem has_k {l x v} (h : Has l x v) : x.k.val.length = l.2 := by simpa [elsK] using congrArg List.length h.2
theorem has_congr {l x v w} (h : Has l x v) (a : ∀ i < l.1, v.1 i = w.1 i) (b : ∀ i < l.2, v.2 i = w.2 i) : Has l x w :=
  ⟨holds_congr h.1 a, h.2.trans (List.map_congr_left fun i hi => b i (List.mem_range.1 hi))⟩
theorem neg_k (x : K) : -x = x := by
  have : (2 : K) = 0 := by
    have h : ((2 : ℕ) : K) = AdjoinRoot.of _ ((2 : ℕ) : ZMod 2) := (map_natCast _ 2).symm
    simpa using h.trans (by rw [show ((2 : ℕ) : ZMod 2) = 0 from rfl, map_zero])
  rw [neg_eq_iff_add_eq_zero, ← two_mul, this, zero_mul]
theorem default_spec : forms.Both.Insts.CoreDefaultDefault.default ⦃ r => Has (0, 0) r 0 ⦄ := by
  simp [forms.Both.Insts.CoreDefaultDefault.default, alloc.vec.Vec.Insts.CoreDefaultDefault.default, Has, residues, nats, elsK]
theorem lens_make (a b : Usize) : IsLens (Array.make 2#usize [a, b]) (a.val, b.val) := by simp [IsLens, nats, Array.make]

/-! ## Loans and reads -/
theorem lend {T : Type} (v : alloc.vec.Vec T) : lift (alloc.vec.Vec.deref_mut v) ⦃ s back => s.val = v.val ∧ ∀ t, (back t).val = t.val ⦄ :=
  (spec_ok _).2 ⟨rfl, fun _ => rfl⟩
theorem lend_range {T : Type} (v : alloc.vec.Vec T) (a b : Usize) (hab : a.val ≤ b.val) (hb : b.val ≤ v.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice T) v ⟨a, b⟩ ⦃ s back =>
      s.val = (v.val.drop a.val).take (b.val - a.val) ∧ ∀ s' : Slice T, s'.val.length = b.val - a.val →
        (back s').val = v.val.take a.val ++ s'.val ++ v.val.drop b.val ⦄ := by
  unfold alloc.vec.Vec.index_mut
  refine spec_bind (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec ⟨a, b⟩ v.slice hab hb) ?_
  rintro ⟨s, back⟩ ⟨e, l, eb⟩
  refine (spec_ok _).2 ⟨e, fun s' ls => ?_⟩
  have : (⟨back s'⟩ : alloc.vec.Vec T).val = v.val.setSlice! a.val s'.val := by rw [vec_mk_val, eb]; simp; rfl
  dsimp only
  rw [this, List.setSlice!, ls, min_eq_left (by omega), List.take_of_length_le (l := s'.val) (by omega), Nat.add_sub_cancel' hab]
theorem vec_range (v : alloc.vec.Vec U8) (a b : Usize) {len : ℕ} (e : b.val = a.val + len) (h : a.val + len ≤ v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice U8) v { start := a, «end» := b }
      ⦃ s => bytes s.val = ((bytes v.val).drop a.val).take len ∧ s.val.length = len ⦄ := by
  simp only [alloc.vec.Vec.index]
  refine spec_mono (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec ⟨a, b⟩ _ (by simp; omega)
    (by show b.val ≤ v.val.length; omega)) fun s ⟨hs, ls⟩ => ?_
  have hs : s.val = List.slice a.val b.val v.val := hs
  have ls : s.val.length = b.val - a.val := ls
  exact ⟨by rw [hs, List.slice, bytes_take, bytes_drop, e, Nat.add_sub_cancel_left], by omega⟩
theorem slice_range (v : Slice U8) (a b : Usize) {len : ℕ} (e : b.val = a.val + len) (h : a.val + len ≤ v.val.length) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) v { start := a, «end» := b }
      ⦃ s => bytes s.val = ((bytes v.val).drop a.val).take len ∧ s.val.length = len ⦄ := by
  refine spec_mono (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec ⟨a, b⟩ v (by simp; omega)
    (by show b.val ≤ v.val.length; omega)) fun s ⟨hs, ls⟩ => ?_
  have hs : s.val = List.slice a.val b.val v.val := hs
  have ls : s.val.length = b.val - a.val := ls
  exact ⟨by rw [hs, List.slice, bytes_take, bytes_drop, e, Nat.add_sub_cancel_left], by omega⟩
theorem vec_from (v : alloc.vec.Vec U8) (a : Usize) (h : a.val ≤ v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) v { start := a } ⦃ s => s.val = v.val.drop a.val ⦄ := by
  simp only [alloc.vec.Vec.index]
  exact spec_mono (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec ⟨a⟩ _ h) fun s hs => hs.1
theorem add_ok (a b : Usize) (h : a.val + b.val < 2 ^ 32) : a + b ⦃ r => r.val = a.val + b.val ⦄ := by
  have := usize_big
  step as ⟨r, hr⟩; exact hr
theorem nats_at {ty} {v : List (UScalar ty)} {l : List ℕ} (e : nats v = l) {i : ℕ} (h : i < v.length) : v[i].val = l[i]! := by
  subst e; simp [nats, h]
theorem key_at (v : alloc.vec.Vec (Array U8 32#usize)) (a : Usize) (h : a.val < v.val.length) :
    alloc.vec.Vec.index_usize v a ⦃ r => bytes r.val = (keyList v)[a.val]! ⦄ := by
  step as ⟨r, hr⟩
  rw [hr, keyList, getElem!_pos _ _ (by simpa using h)]; simp
theorem lift_spec {T : Type} (x : T) : lift x ⦃ r => r = x ⦄ := (spec_ok _).2 rfl
theorem full_range {T : Type} (v : alloc.vec.Vec T) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice T) v () ⦃ r => r.val = v.val ⦄ := (spec_ok _).2 rfl
theorem passed_on (T : Type) (e : Abort) : core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual T
    (core.convert.FromSame Abort) (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
theorem low_byte (x : Usize) : [byte (UScalar.cast .U8 x)] = le 1 x.val := by
  rw [← le_one, UScalar.cast_val_eq, ← le_mod 1 x.val]; rfl
theorem step_eq (a b : Step) : list.Step.Insts.CoreCmpPartialEqStep.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;> simp [list.Step.Insts.CoreCmpPartialEqStep.eq, read_discriminant, list.Step.read_discriminant]
theorem step_ne (a b : Step) : core.cmp.PartialEq.ne.trait_default list.Step.Insts.CoreCmpPartialEqStep a b = ok (!decide (a = b)) :=
  ne_of_eq _ (step_eq a b)
theorem lasting_holds (s : Lasting) (r : U64) : Lasting.holds s r = ok true := holds_eq _ _
theorem wraps_eq : rule.WRAPS = ok 1024#u64 := by unfold rule.WRAPS; rfl
theorem digest_eq : rule.DIGEST = ok 524288#u64 := by unfold rule.DIGEST; rfl
theorem passed_eq : rule.PASSED = ok 262144#u64 := by unfold rule.PASSED; rfl
theorem order_eq : rule.ORDER = ok 32#u64 := by unfold rule.ORDER; rfl
theorem respond_after_eq : rule.RESPOND_AFTER = ok 8#u64 := by unfold rule.RESPOND_AFTER; rfl
theorem showing_eq : rule.SHOWING = ok 128#u64 := by unfold rule.SHOWING; rfl
theorem closing_eq : rule.CLOSING = ok 4#u64 := by unfold rule.CLOSING; rfl
theorem live_eq : rule.LIVE = ok 16#u64 := by unfold rule.LIVE; rfl
theorem final_eq : rule.FINAL = ok 64#u64 := by unfold rule.FINAL; rfl
theorem kit_mark_eq : rule.KIT_MARK = ok 32768#u64 := by unfold rule.KIT_MARK; rfl
theorem distinct_eq : rule.DISTINCT = ok 131072#u64 := by unfold rule.DISTINCT; rfl

end Refine.OutsideTables.Proof.Sign
