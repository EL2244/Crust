import Refine.RimeEarned.Witness.Prime.Draw
import Refine.RimeEarned.Proof.Groups.Rests.Sums
/-! # A source whose weights are zero forms a rest of zero for each set -/
noncomputable section
namespace Refine.RimeEarned.Prime
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped RimeCapped Fips204
open Refine.Mldsa (Poly SignedPoly)
open Basics Groups Signed
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable [rime_earned.Ext]

/-- A polynomial of zeros. Nil says that a list holds fifteen of them. -/
abbrev nil : Array I64 256#usize := Array.repeat 256#usize 0#i64
def Nil (v : List (Array I64 256#usize)) : Prop := v = List.replicate 15 nil
/-- The class has 19 parties, groups of one party and weights of zero. -/
structure Lone (c : groups.class.Class) : Prop where
  (n : c.row.n = 19#usize) (h : c.row.h = 1#usize) (t : c.row.t = 19#usize) (l : groups.class.Class.l c = ok 7#usize)
  (polys : groups.class.Class.polys c = ok 15#usize)
  (weights : c.weights = Array.repeat 2#usize (Array.repeat 9#usize (Array.repeat 3#usize 0#i64)))
omit [rime_earned.Ext] in
theorem Nil.at {v} (h : Nil v) {l : ℕ} (hl : l < 15) : v[l]! = nil := by rw [h, getElem!_pos _ l (by simpa using hl), List.getElem_replicate]
omit [rime_earned.Ext] in
theorem Nil.length {v} (h : Nil v) : v.length = 15 := by rw [h, List.length_replicate]
/-- A write of zero leaves the zeros. -/
theorem Nil.write {s : Slice (Array I64 256#usize)} (h : Nil s.val) (l c : Usize) (hl : l.val < 15) (hc : c.val < 256) {w : I64} (hw : w.val = 0) :
    Slice.index_mut_usize s l ⦃ a back => Array.update a c w ⦃ a' => Nil (back a').val ⦄ ⦄ := by
  have := h.length
  obtain rfl : w = 0#i64 := IScalar.eq_of_val_eq hw
  step as ⟨a, back, ha, hback⟩
  step as ⟨a', ha'⟩
  have e : a' = nil := Aeneas.Std.Array.ext _ _ (by
    rw [ha', Array.set_val_eq, ha, ← getElem!_pos s.val _ (by omega), h.at hl, Array.repeat_val, List.set_replicate_self])
  rw [hback, Slice.set_val_eq, e, Nil, h, List.set_replicate_self]
theorem Nil.read {s : Slice (Array I64 256#usize)} (h : Nil s.val) (l c : Usize) (hl : l.val < 15) (hc : c.val < 256)
    {β : Type} {k : I64 → Result β} {Q : β → Prop} (hk : k 0#i64 ⦃ Q ⦄) :
    (do let a ← Slice.index_usize s l; let x ← Array.index_usize a c; k x) ⦃ Q ⦄ := by
  refine spec_bind (slice_read s l (by rw [h.length]; exact hl)) fun a ha => spec_bind (array_index a c hc) fun x hx => ?_
  rwa [hx, ha, h.at hl, Gauss.repeat_at _ _ _ hc]
theorem add_nil (s : Slice (Array I64 256#usize)) (hs : Nil s.val) (y : Slice SignedPoly) (hy : y.val.length = 15) :
    groups.rests.add s 0#i64 y ⦃ r => Nil r.val ⦄ := by
  have ls : s.len.val = 15 := by simpa using hs.length
  unfold groups.rests.add groups.rests.add_loop0
  refine index_loop _ (fun _ (r : Slice (Array I64 256#usize)) => Nil r.val) _ _ _ _ (by simp) hs ?_ ?_
  · intro l it it' z hl en hz
    simp only [groups.rests.add_loop0.body, en, bind_tc_ok, uncurry_apply_pair]
    unfold groups.rests.add_loop0_loop0
    refine spec_bind (index_loop _ (fun _ (r : Slice (Array I64 256#usize)) => Nil r.val) (fun r => Nil r.val) _ _ _ (by simp) hz ?_ ?_)
      fun r hr => (spec_ok _).2 ⟨_, rfl, hr⟩
    · intro c it it' t hc en ht
      simp only [groups.rests.add_loop0_loop0.body, en, bind_tc_ok, uncurry_apply_pair, lift]
      refine ht.read l c (by omega) hc (spec_bind (slice_read y l (by omega)) fun a _ => spec_bind (array_index a c hc) fun d _ => ?_)
      refine spec_bind (ht.write l c (by omega) hc ?_) fun ⟨_, _⟩ q => spec_bind q fun u hu => (spec_ok _).2 ⟨_, rfl, hu⟩
      rw [core.num.I64.wrapping_add_val_eq, core.num.I64.wrapping_mul_val_eq]; simp
    · intro it it' t en ht
      simp only [groups.rests.add_loop0_loop0.body, en, bind_tc_ok, uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, ht⟩
  · intro it it' z en hz
    simp only [groups.rests.add_loop0.body, en, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, hz⟩
variable {c : groups.class.Class}
theorem Lone.bar (h : Lone c) : groups.class.Class.kappa_bar c ⦃ b => b = 1#i64 ⦄ := by
  unfold groups.class.Class.kappa_bar groups.class.Class.m params.Row.holders groups.class.Class.kappa_bar_loop
  rw [h.n, h.t]
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step as ⟨e, he⟩
  refine index_loop _ (fun k (r : I64) => 1 ≤ k ∧ r = 1#i64) _ _ _ _ (by simp; omega) ⟨le_rfl, rfl⟩ ?_ ?_
  · rintro z it it' r hz en ⟨h1, rfl⟩
    have k : groups.class.Class.kappa c z = ok 1#i64 := by
      unfold groups.class.Class.kappa groups.class.Class.h
      rw [h.h, bind_tc_ok, if_pos (by scalar_tac)]
    simp only [groups.class.Class.kappa_bar_loop.body, en, bind_tc_ok, uncurry_apply_pair, k, lift]
    step as ⟨p, hp⟩
    refine spec_bind (gcd_spec _ _) fun g hg => ?_
    obtain rfl : g = 1#usize := UScalar.eq_of_val_eq (hg.trans (by
      rw [show (IScalar.hcast .Usize 1#i64).val = 1 by cases System.Platform.numBits_eq <;> simp [IScalar.hcast_val_eq, *]]; rfl))
    have e : UScalar.hcast .I64 1#usize = 1#i64 := IScalar.eq_of_val_eq (by simp [UScalar.hcast_val_eq])
    rw [e]
    step as ⟨q, hq⟩
    exact ⟨_, rfl, by omega, IScalar.eq_of_val_eq (by rw [hq, hp]; rfl)⟩
  · rintro it it' r en ⟨-, e⟩
    simp only [groups.class.Class.kappa_bar_loop.body, en, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, e⟩
theorem round_nil {x : groups.copies.Source} (h : Lone x.class) (s : Slice (Array I64 256#usize)) (hs : Nil s.val) :
    groups.rests.Source.round x s 19#u32 ⦃ r => Nil r.val ⦄ := by
  have ls : s.len.val = 15 := by simpa using hs.length
  unfold groups.rests.Source.round
  refine spec_bind h.bar fun b hb => ?_
  have e1 : (1#u128 <<< 64#i32 : Result U128) = ok 18446744073709551616#u128 := by rfl
  have e2 : core.num.U128.div_ceil 18446744073709551616#u128 (IScalar.hcast .U128 1#i64) = ok 18446744073709551616#u128 := by rfl
  have e3 : (1#i64 <<< 36#i32 : Result I64) = ok 68719476736#i64 := by rfl
  have e4 : (19#u32 - 1#u32 : Result U32) = ok 18#u32 := by rfl
  have e5 : (1#i64 <<< 18#u32 : Result I64) = ok 262144#i64 := by rfl
  have e6 : (core.num.I64.wrapping_add 0#i64 262144#i64 >>> 19#u32 : Result I64) = ok 0#i64 := by rfl
  have e7 : (core.num.U128.wrapping_mul (core.convert.num.FromU128U64.from (IScalar.hcast .U64 (core.num.I64.wrapping_add 0#i64 68719476736#i64)))
    18446744073709551616#u128 >>> 64#i32 : Result U128) = ok 68719476736#u128 := by rfl
  simp only [hb, e1, e2, e3, lift, bind_tc_ok]
  unfold groups.rests.Source.round_loop0
  refine index_loop _ (fun _ (r : Slice (Array I64 256#usize)) => Nil r.val) _ _ _ _ (by simp) hs ?_ ?_
  · intro l it it' z hl en hz
    simp only [groups.rests.Source.round_loop0.body, en, bind_tc_ok, uncurry_apply_pair]
    unfold groups.rests.Source.round_loop0_loop0
    refine spec_bind (index_loop _ (fun _ (r : Slice (Array I64 256#usize)) => Nil r.val) (fun r => Nil r.val) _ _ _ (by simp) hz ?_ ?_)
      fun r hr => (spec_ok _).2 ⟨_, rfl, hr⟩
    · intro c it it' t hc en ht
      simp only [groups.rests.Source.round_loop0_loop0.body, en, bind_tc_ok, uncurry_apply_pair, lift]
      refine ht.read l c (by omega) hc ?_
      simp only [e3, e4, e5, e6, e7, bind_tc_ok]
      exact spec_bind (ht.write l c (by omega) hc (by decide +kernel)) fun ⟨_, _⟩ q => spec_bind q fun u hu => (spec_ok _).2 ⟨_, rfl, hu⟩
    · intro it it' t en ht
      simp only [groups.rests.Source.round_loop0_loop0.body, en, bind_tc_ok, uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, ht⟩
  · intro it it' z en hz
    simp only [groups.rests.Source.round_loop0.body, en, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, hz⟩
theorem Lone.zero (h : Lone c) (n : Usize) :
    groups.class.Class.impl.weights c n ⦃ w => w = Array.repeat 9#usize (Array.repeat 3#usize 0#i64) ⦄ := by
  unfold groups.class.Class.impl.weights groups.class.Class.t
  simp only [lift, bind_tc_ok]
  have two : (core.convert.num.FromUsizeBool.from (n != c.row.t)).val < 2 := by cases (n != c.row.t) <;> decide
  exact spec_mono (array_index _ _ two) fun w hw => by rw [hw, h.weights, Gauss.repeat_at _ _ _ two]
theorem Lone.small (h : Lone c) : groups.class.Class.small c = ok 1#usize := by
  unfold groups.class.Class.small groups.class.Class.h
  rw [h.h, bind_tc_ok, if_pos (by scalar_tac)]
/-- u is the set that holds the party i alone, among 19 parties. -/
structure Bit (i : Usize) (u : U32) : Prop where
  (shl : (1#u32 <<< i : Result U32) = ok u) (val : u.val = 2 ^ i.val) (lt : i.val < 19) (one : size u.val = 1)
  (others : size (524287 ^^^ u.val) ≤ 25) (none : ordered (524287 ^^^ u.val) 0 = [0])
theorem bit_of (i : Usize) (hi : i.val < 19) : ∃ u, Bit i u := by
  obtain ⟨u, e, h⟩ := spec_imp_exists (one_shl i (by omega))
  have f : ∀ i < 19, size (2 ^ i) = 1 ∧ size (524287 ^^^ 2 ^ i) ≤ 25 ∧ ordered (524287 ^^^ 2 ^ i) 0 = [0] := by decide +kernel
  obtain ⟨f1, f3, f4⟩ := f _ hi
  exact ⟨u, e, h, hi, h ▸ f1, h ▸ f3, h ▸ f4⟩
omit [rime_earned.Ext] in
theorem Bit.inside {i u} (hu : Bit i u) {S : ℕ} (h : S.testBit i.val = true) : size (u.val &&& S) = 1 := by
  rw [show u.val &&& S = u.val from Nat.eq_of_testBit_eq fun p => by
    rw [Nat.testBit_and, hu.val, Nat.testBit_two_pow]
    by_cases c : i.val = p
    · rw [← c, h, Bool.and_true]
    · simp [c], hu.one]
theorem spread_nil {x : groups.copies.Source} (h : Lone x.class) {i u} (hu : Bit i u) (y : Slice SignedPoly) (hy : y.val.length = 15)
    {sets : Slice U32} {S} (hw : sets.val = [S]) (hb : S.val.testBit i.val = true) (s : Slice (Array I64 256#usize)) (hs : Nil s.val) :
    groups.rests.Source.spread x u y sets s ⦃ r => Nil r.val ⦄ := by
  have big := @usize_big
  have ly : (Slice.len y).val = 15 := by simpa using hy
  have lw : sets.len.val = 1 := by simp [hw]
  unfold groups.rests.Source.spread
  refine spec_bind (Groups.ones_spec _) fun o ⟨_, eo⟩ => ?_
  replace eo := eo.trans hu.one
  simp only [lift, bind_tc_ok]
  unfold groups.rests.Source.spread_loop
  refine index_loop _ (fun _ (r : Slice (Array I64 256#usize)) => Nil r.val) _ _ _ _ (by simp) hs ?_ ?_
  · intro a it it' r ha en hr
    have a0 : a.val = 0 := by omega
    have lr := hr.length
    simp only [groups.rests.Source.spread_loop.body, en, bind_tc_ok, uncurry_apply_pair, lift]
    refine spec_bind (slice_read sets a (by simpa using ha)) fun S hS => spec_bind (Groups.ones_spec S) fun c1 _ => ?_
    refine spec_bind (h.zero _) fun w ew => spec_bind (slice_read sets a (by simpa using ha)) fun S' hS' => ?_
    refine spec_bind (Groups.ones_spec _) fun c2 ⟨_, e2⟩ => ?_
    rw [hS', hw, a0] at e2
    replace e2 := e2.trans (show _ = 1 by rw [UScalar.val_and]; exact hu.inside hb)
    step as ⟨i6, e6⟩
    step as ⟨i7, e7⟩
    step as ⟨i8, e8⟩
    rw [ly, a0] at e6
    rw [ly, e7, a0] at e8
    refine spec_bind (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec ⟨i6, i8⟩ r (by show i6.val ≤ i8.val; omega)
      (by show i8.val ≤ r.val.length; omega)) ?_
    rintro ⟨t, back⟩ ⟨t1, t2, t3⟩
    dsimp only at t1 t2 t3
    step as ⟨i9, e9⟩
    step as ⟨i10, e10⟩
    refine spec_bind (array_index w i9 (by simp; omega)) fun a1 ha1 => spec_bind (array_index a1 i10 (by simp; omega)) fun d hd => ?_
    rw [ha1, ew, Gauss.repeat_at _ _ _ (by simp; omega), Gauss.repeat_at _ _ _ (by simp; omega)] at hd
    rw [e6, e8] at t1
    rw [hd]
    refine spec_bind (add_nil t (by rw [t1, Nil, show r.val = _ from hr]; rfl) y hy) fun t' q => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [t3, Slice.setSlice!_val, e6, show r.val = _ from hr, show t'.val = _ from q]; rfl
  · intro it it' r en hr
    simp only [groups.rests.Source.spread_loop.body, en, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, hr⟩
/-- The copies of party i, whose set is u, on the window u draw for all sets of at most nine among the 19 parties. -/
def Draws (x : groups.copies.Source) (i : Usize) (u : U32) (k : groups.copies.Seeds) : Prop := ∀ z : U32, z.val < 2 ^ 19 →
  1 ≤ size z.val ∧ size z.val ≤ 9 → ∀ out : Slice SignedPoly, out.val.length = 15 →
    groups.copies.Source.copy x i k z u out ⦃ good r => good = true ∧ r.val.length = 15 ⦄
theorem draws (h : Lone c) {i u} (hu : Bit i u) (sid salt) (k : groups.copies.Seeds) : ∃ v, Draws ⟨c, sid, salt, v⟩ i u k := by
  obtain ⟨s, hs⟩ := good_shape fun z => Hx "copy" [bytes salt.val, le 8 z, le 8 u.val, first (Hx "root" [bytes sid.val, le 8 u.val, bytes k.own.val]) 64]
  refine ⟨.from (List.replicate 9 s) (by simp; scalar_tac), fun z hz sz out ho => ?_⟩
  unfold groups.copies.Source.copy groups.copies.Source.root
  simp only [lift, bind_tc_ok, whole_index, h.l, hu.shl, if_true, bind_assoc]
  refine spec_bind (hx_spec _ "root" (by decide) (by decide)) fun x0 h0 => spec_bind (h0.part _ (by simp)) fun x1 h1 => ?_
  refine spec_bind (named_le u) fun a ha => spec_bind (h1.part _ (by simp)) fun x2 h2 => ?_
  refine spec_bind (h2.part _ (by simp)) fun x3 h3 => spec_bind (h3.secret _) fun root hr => ?_
  refine spec_bind (hx_spec _ "copy" (by decide) (by decide)) fun x0 h0 => spec_bind (h0.part _ (by simp)) fun x1 h1 => ?_
  refine spec_bind (named_le z) fun b hb => spec_bind (h1.part _ (by simp)) fun x2 h2 => spec_bind (named_le u) fun b' hb' => ?_
  refine spec_bind (h2.part _ (by simp)) fun x3 h3 => spec_bind (h3.part _ (by simp)) fun x4 h4 => ?_
  simp only [to_slice_val, ha, List.nil_append, List.cons_append] at hr
  simp only [to_slice_val, hr, hb, hb', List.nil_append, List.cons_append] at h4
  refine spec_bind h4.stream fun d hd => spec_bind (Groups.ones_spec _) fun o ⟨_, eo⟩ => ?_
  step as ⟨i8, e8⟩
  have i9 : i8.val < 9 := by omega
  step as ⟨t, ht⟩
  obtain rfl : t = s := List.eq_of_mem_replicate (n := 9) (ht ▸ List.getElem_mem _)
  refine spec_bind (hs z.val hz d hd out ho) ?_
  rintro ⟨b, r⟩ ⟨rfl, b2⟩
  simp only [groups.copies.Source.draws, if_true, bind_tc_ok, uncurry_apply_pair]
  exact (spec_ok _).2 ⟨rfl, b2⟩
omit [rime_earned.Ext] in
theorem Bit.window {i u} (hu : Bit i u) {Z H : ℕ} (hZ : 2 ≤ size Z) (hH : H ∈ windows 1 Z) (hb : H.testBit i.val = true) : H = u.val := by
  simp only [windows, if_neg (show ¬ size Z ≤ 1 by omega), List.mem_map, List.range_one, List.map_cons, List.map_nil, mask, List.foldl_cons,
    List.foldl_nil, Nat.zero_or] at hH
  obtain ⟨w, -, rfl⟩ := hH
  rw [Nat.testBit_two_pow, decide_eq_true_iff] at hb
  rw [hb, hu.val]
theorem windows_nil {x : groups.copies.Source} (h : Lone x.class) {i u k} (hu : Bit i u) (hd : Draws x i u k) (Z : U32) (hZ : Z.val < 2 ^ 19)
    (sz : 2 ≤ size Z.val ∧ size Z.val ≤ 9) (s : Slice (Array I64 256#usize)) (hs : Nil s.val) :
    groups.rests.Source.add_windows x i k Z s ⦃ good r => good = true ∧ Nil r.val ⦄ := by
  have := hu.lt
  unfold groups.rests.Source.add_windows
  simp only [groups.class.Class.h, groups.class.Class.t, h.h, bind_tc_ok, lift]
  refine spec_bind (windows_spec Z 1#usize (by simp)) fun list hL => spec_bind (h.zero _) fun a ha => spec_bind (Groups.ones_spec Z) fun c ⟨_, ec⟩ => ?_
  step as ⟨i5, e5⟩
  refine spec_bind (array_index a i5 (by simp; omega)) fun a1 ha1 => spec_bind (array_index a1 0#usize (by simp)) fun w hw => ?_
  rw [ha1, ha, Gauss.repeat_at _ _ _ (by simp; omega), Gauss.repeat_at _ _ _ (by simp)] at hw
  refine spec_bind (rows_spec _ (fun _ => rfl) _ _) fun v hv => ?_
  simp only [wipe.Wiped.new, bind_tc_ok, hw]
  unfold groups.rests.Source.add_windows_loop
  refine index_loop _ (fun _ (y : Slice (Array I64 256#usize) × Bool × alloc.vec.Vec SignedPoly) => Nil y.1.val ∧ y.2.2.val.length = 15 ∧ y.2.1 = true)
    _ _ _ _ (by simp) ⟨hs, by rw [hv]; simpa using hs.length, rfl⟩ ?_ ?_
  · rintro j it it' ⟨r, good, y⟩ hj en ⟨r1, r2, r3⟩
    have hj : j.val < list.val.length := by simpa using hj
    dsimp only at r1 r2 r3
    simp only [groups.rests.Source.add_windows_loop.body, en, bind_tc_ok, uncurry_apply_pair, lift, alloc.vec.Vec.deref_mut]
    refine spec_bind (vec_read list j hj) fun H hH => spec_bind (bit_one H i (by omega)) fun o ho => ?_
    have eH : (nats list.val)[j.val]! = H.val := by rw [word_get, hH]
    split_ifs with c
    · refine spec_bind (vec_read list j hj) fun H' hH' => ?_
      obtain rfl : H = H' := hH.trans hH'.symm
      obtain rfl : H = u := UScalar.eq_of_val_eq (hu.window sz.1 (by
        have := eH ▸ get_mem (l := nats list.val) (by simpa using hj); rwa [hL] at this) (ho.1 c))
      refine spec_bind (hd Z hZ ⟨by omega, sz.2⟩ _ r2) fun ⟨b, t⟩ ⟨b1, b2⟩ => ?_
      exact spec_bind (add_nil r r1 _ (by rw [deref_val]; exact b2)) fun r' q => (spec_ok _).2 ⟨_, rfl, q, b2, by dsimp only at b1 ⊢; rw [r3, b1]; rfl⟩
    · exact (spec_ok _).2 ⟨_, rfl, r1, r2, r3⟩
  · rintro it it' ⟨r, good, y⟩ en ⟨r1, -, r3⟩
    simp only [groups.rests.Source.add_windows_loop.body, en, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, r3, r1⟩
/-- Each part of the idle parties lacks i, and has at most eight members among the 19. -/
def Idle (i : Usize) (Y : ℕ) : Prop := ∀ a, a &&& Y = a → 1 ≤ size a → a ||| 2 ^ i.val < 2 ^ 19 ∧ size (a ||| 2 ^ i.val) = size a + 1 ∧ size a ≤ 8
theorem large_nil {x : groups.copies.Source} (h : Lone x.class) {i u k} (hu : Bit i u) (hd : Draws x i u k) (Y : U32) (hY : Idle i Y.val)
    (s : Slice (Array I64 256#usize)) (hs : Nil s.val) : groups.rests.Source.add_large x i k Y s ⦃ good r => good = true ∧ Nil r.val ⦄ := by
  unfold groups.rests.Source.add_large groups.rests.Source.add_large_loop
  refine loop.spec_decr_nat (fun y : Slice (Array I64 256#usize) × U32 × Bool => y.2.1.val)
    (fun y => Nil y.1.val ∧ y.2.1.val &&& Y.val = y.2.1.val ∧ y.2.2 = true) _ _ _ ?_ ⟨hs, Nat.and_self _, rfl⟩
  rintro ⟨r, a, good⟩ ⟨r1, r2, r3⟩
  dsimp only at r1 r2 r3
  show groups.rests.Source.add_large_loop.body x i k Y r a good ⦃ _ ⦄
  unfold groups.rests.Source.add_large_loop.body
  by_cases z : a.val = 0
  · rw [if_neg (by simpa [UScalar.eq_equiv] using z)]
    exact (spec_ok _).2 ⟨r3, r1⟩
  rw [if_pos (by simpa [UScalar.eq_equiv] using z)]
  refine spec_bind (Groups.ones_spec a) fun c ⟨_, ec⟩ => ?_
  simp only [lift, bind_tc_ok, h.small, hu.shl]
  have mid : (if UScalar.cast .Usize c ≥ 1#usize then do
      let (b, sum2) ← groups.rests.Source.add_windows x i k (a ||| u) r
      ok (sum2, good && b) else ok (r, good)) ⦃ r' good' => Nil r'.val ∧ good' = true ⦄ := by
    split_ifs with c1
    · obtain ⟨p1, p2, p3⟩ := hY a.val r2 (by scalar_tac)
      have eZ : (a ||| u).val = a.val ||| 2 ^ i.val := by rw [UScalar.val_or, hu.val]
      have one : 1 ≤ size a.val := by scalar_tac
      refine spec_bind (windows_nil h hu hd _ (eZ ▸ p1) (by rw [eZ]; omega) r r1) ?_
      rintro ⟨g, r'⟩ ⟨y1, y2⟩
      exact (spec_ok _).2 ⟨y2, by rw [r3, show g = true from y1]; rfl⟩
    · exact (spec_ok _).2 ⟨r1, r3⟩
  refine spec_bind mid ?_
  rintro ⟨r', good'⟩ ⟨q1, q2⟩
  simp only [uncurry_apply_pair]
  step as ⟨b, eb⟩
  have le : b.val &&& Y.val ≤ b.val := Nat.and_le_left
  exact ⟨q1, by rw [UScalar.val_and, Nat.and_assoc, Nat.and_self], q2, by rw [UScalar.val_and]; omega⟩
theorem sums_nil {x : groups.copies.Source} (h : Lone x.class) {i u k} (hu : Bit i u) (hd : Draws x i u k) {sets : Slice U32} {S}
    (hw : sets.val = [S]) (hb : S.val.testBit i.val = true) (hY : Idle i (524287 ^^^ S.val)) :
    groups.rests.Source.sums x i k sets ⦃ o => ∃ v, o = some v ∧ Nil v.val ⦄ := by
  have big := @usize_big
  have lw : sets.len.val = 1 := by simp [hw]
  obtain ⟨w, ew, hall⟩ := spec_imp_exists (all_spec 19#usize (by simp))
  obtain rfl : w = 524287#u32 := UScalar.eq_of_val_eq hall
  have small := h.small
  have one (z : Usize) (hz : z.val = 1) (s : Slice (Array I64 256#usize)) (hs : Nil s.val) :
      groups.rests.Source.add_small x i k z sets s ⦃ good r => good = true ∧ Nil r.val ⦄ := by
    unfold groups.rests.Source.add_small
    simp only [groups.class.Class.n, h.n, ew, hu.shl, h.polys, lift, bind_tc_ok]
    step as ⟨i5, e5⟩
    refine spec_bind (subsets_spec _ i5 (by rw [UScalar.val_xor]; exact hu.others)) fun more hm => ?_
    rw [show i5.val = 0 by omega] at hm
    replace hm := hm.trans (show _ = [0] by rw [UScalar.val_xor]; exact hu.none)
    have em : more.val = [0#u32] := by
      obtain ⟨d, e, ed⟩ := List.map_eq_singleton_iff.1 hm
      rw [e, show d = 0#u32 from UScalar.eq_of_val_eq ed]
    refine spec_bind (rows_spec _ (fun _ => rfl) _ _) fun v hv => ?_
    simp only [wipe.Wiped.new, bind_tc_ok]
    unfold groups.rests.Source.add_small_loop
    refine index_loop _ (fun _ (y : Slice (Array I64 256#usize) × alloc.vec.Vec SignedPoly × Bool) =>
      Nil y.1.val ∧ y.2.1.val.length = 15 ∧ y.2.2 = true) _ _ _ _ (by simp) ⟨hs, hv, rfl⟩ ?_ ?_
    · rintro j it it' ⟨r, y, good⟩ hj en ⟨r1, r2, r3⟩
      have hj : j.val < more.val.length := by simpa using hj
      dsimp only at r1 r2 r3
      simp only [groups.rests.Source.add_small_loop.body, en, bind_tc_ok, uncurry_apply_pair, lift, alloc.vec.Vec.deref_mut, hu.shl]
      refine spec_bind (vec_index more j hj) fun d hd' => ?_
      rw [em] at hj hd'
      rw [hd', show j.val = 0 by simpa using hj, show ([0#u32][0]! ||| u) = u from UScalar.eq_of_val_eq (by
        rw [UScalar.val_or]; exact Nat.zero_or _)]
      refine spec_bind (hd u (hu.val ▸ Nat.pow_lt_pow_right (by norm_num) hu.lt) (by rw [hu.one]; omega) _ r2) fun ⟨b, t⟩ ⟨b1, b2⟩ => ?_
      exact spec_bind (spread_nil h hu _ (by rw [deref_val]; exact b2) hw hb r r1) fun r' q => (spec_ok _).2 ⟨_, rfl, q, b2, by rw [r3, b1]; rfl⟩
    · rintro it it' ⟨r, y, good⟩ en ⟨r1, -, r3⟩
      simp only [groups.rests.Source.add_small_loop.body, en, bind_tc_ok, uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, r3, r1⟩
  unfold groups.rests.Source.sums
  simp only [groups.class.Class.n, h.n, ew, h.polys, small, bind_tc_ok]
  step as ⟨i3, e3⟩
  obtain ⟨a', ea, ea'⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneI64 nil fun _ _ => rfl)
  refine spec_bind (alloc.vec.from_elem_spec _ nil i3 (by rw [← ea'] at ea; exact ea)) fun v ⟨hv, _⟩ => ?_
  have nv : Nil v.val := by rw [hv, e3, lw]; rfl
  simp only [wipe.Wiped.new, bind_tc_ok]
  step as ⟨i5, e5⟩
  unfold groups.rests.Source.sums_loop0 groups.rests.Source.sums_loop1
  refine spec_bind (index_loop _ (fun j (y : alloc.vec.Vec (Array I64 256#usize) × Bool) => 1 ≤ j ∧ Nil y.1.val ∧ y.2 = true)
    (fun y : alloc.vec.Vec (Array I64 256#usize) × Bool => Nil y.1.val ∧ y.2 = true) _ _ _ (by simp; omega) ⟨le_rfl, nv, rfl⟩ ?_ ?_)
    fun ⟨o1, g1⟩ ⟨n1, t1⟩ => spec_bind (index_loop _ (fun _ (y : alloc.vec.Vec (Array I64 256#usize) × Bool) => Nil y.1.val ∧ y.2 = true)
    (fun y : alloc.vec.Vec (Array I64 256#usize) × Bool => Nil y.1.val ∧ y.2 = true) _ _ _ (by simp) (And.intro n1 t1) ?_ ?_) fun ⟨o2, g2⟩ ⟨n2, t2⟩ => ?_
  · rintro z it it' ⟨r, good⟩ hz en ⟨r0, r1, r2⟩
    simp only [groups.rests.Source.sums_loop0.body, en, bind_tc_ok, uncurry_apply_pair, lift, alloc.vec.Vec.deref_mut]
    refine spec_bind (one z (by omega) _ r1) ?_
    rintro ⟨b, t⟩ ⟨b1, b2⟩
    exact (spec_ok _).2 ⟨_, rfl, by omega, b2, by dsimp only at r2 b1 ⊢; rw [r2, b1]; rfl⟩
  · rintro it it' ⟨r, good⟩ en ⟨-, r1⟩
    simp only [groups.rests.Source.sums_loop0.body, en, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, r1⟩
  · rintro a it it' ⟨r, good⟩ ha en ⟨r1, r2⟩
    have a0 : a.val = 0 := by omega
    have lr := r1.length
    dsimp only at r1 r2 lr
    simp only [groups.rests.Source.sums_loop1.body, en, bind_tc_ok, uncurry_apply_pair, lift]
    refine spec_bind (slice_read sets a (by simpa using ha)) fun S' hS => ?_
    obtain rfl : S = S' := by rw [hS, hw, a0]; rfl
    step as ⟨i6, e6⟩
    step as ⟨i7, e7⟩
    step as ⟨i8, e8⟩
    step as ⟨t, back, t1, t2, t3⟩
    rw [show i6.val = 0 by omega, show i8.val = 15 by omega, show r.val = _ from r1] at t1
    refine spec_bind (large_nil (x := ⟨x.class, x.sid, x.salt, x.shapes⟩) h hu hd _ (by rw [UScalar.val_xor]; exact hY) t (by rw [t1]; rfl)) ?_
    rintro ⟨g, t'⟩ ⟨g1, g2⟩
    refine (spec_ok _).2 ⟨_, rfl, ?_, by dsimp only at g1 ⊢; rw [r2, g1]; rfl⟩
    show Nil (back t').val
    rw [t3, show i6.val = 0 by omega]
    rw [show (alloc.vec.Vec.setSlice! r 0 t'.val).val = r.val.setSlice! 0 t'.val by simp [alloc.vec.Vec.setSlice!]; rfl, show t'.val = _ from g2,
      show r.val = _ from r1]; rfl
  · rintro it it' ⟨r, good⟩ en r1
    simp only [groups.rests.Source.sums_loop1.body, en, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, r1⟩
  · dsimp only at t2 n2
    simp only [t2, if_true]
    exact (spec_ok _).2 ⟨_, rfl, n2⟩
end Refine.RimeEarned.Prime
