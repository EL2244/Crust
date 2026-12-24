import Refine.GlazeLasting.Statement.Arith
import Refine.MoulinUnaided.Proof.Ring.Int192
import Rust.Std.Spec
/-! # The laws of the arithmetic as steps, the constants, and facts on readings -/
noncomputable section
namespace Refine.GlazeLasting
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Classical
open MoulinUnaided.Ring (big)

section
variable [L : Arith.Laws]
@[step] theorem Arith.modulus_spec : type_of% (@Arith.Laws.modulus L) := @Arith.Laws.modulus L
@[step] theorem Arith.add_spec : type_of% (@Arith.Laws.add L) := @Arith.Laws.add L
@[step] theorem Arith.sub_spec : type_of% (@Arith.Laws.sub L) := @Arith.Laws.sub L
@[step] theorem Arith.neg_spec : type_of% (@Arith.Laws.neg L) := @Arith.Laws.neg L
@[step] theorem Arith.mul_spec : type_of% (@Arith.Laws.mul L) := @Arith.Laws.mul L
@[step] theorem Arith.add_assign_spec : type_of% (@Arith.Laws.add_assign L) := @Arith.Laws.add_assign L
@[step] theorem Arith.sub_assign_spec : type_of% (@Arith.Laws.sub_assign L) := @Arith.Laws.sub_assign L
@[step] theorem Arith.from_u64_spec : type_of% (@Arith.Laws.from_u64 L) := @Arith.Laws.from_u64 L
@[step] theorem Arith.from_words_spec : type_of% (@Arith.Laws.from_words L) := @Arith.Laws.from_words L
@[step] theorem Arith.from_big_spec : type_of% (@Arith.Laws.from_big L) := @Arith.Laws.from_big L
@[step] theorem Arith.from_i128_spec : type_of% (@Arith.Laws.from_i128 L) := @Arith.Laws.from_i128 L
@[step] theorem Arith.from_i64_spec : type_of% (@Arith.Laws.from_i64 L) := @Arith.Laws.from_i64 L
@[step] theorem Arith.value_spec : type_of% (@Arith.Laws.value L) := @Arith.Laws.value L
@[step] theorem Arith.centred_spec : type_of% (@Arith.Laws.centred L) := @Arith.Laws.centred L
@[step] theorem Arith.any_spec : type_of% (@Arith.Laws.any L) := @Arith.Laws.any L
@[step] theorem Arith.pow_spec : type_of% (@Arith.Laws.pow L) := @Arith.Laws.pow L
@[step] theorem Arith.inverse_spec : type_of% (@Arith.Laws.inverse L) := @Arith.Laws.inverse L
@[step] theorem Arith.add_product_spec : type_of% (@Arith.Laws.add_product L) := @Arith.Laws.add_product L
@[step] theorem Arith.add_small_spec : type_of% (@Arith.Laws.add_small L) := @Arith.Laws.add_small L
@[step] theorem Arith.reduce_spec : type_of% (@Arith.Laws.reduce L) := @Arith.Laws.reduce L
@[step] theorem Arith.dot_spec : type_of% (@Arith.Laws.dot L) := @Arith.Laws.dot L
@[step] theorem Arith.lagrange_spec : type_of% (@Arith.Laws.lagrange L) := @Arith.Laws.lagrange L
@[step] theorem Arith.size_spec : type_of% (@Arith.Laws.size L) := @Arith.Laws.size L
@[step] theorem Arith.pack_spec : type_of% (@Arith.Laws.pack L) := @Arith.Laws.pack L
@[step] theorem Arith.unpack_masked_spec : type_of% (@Arith.Laws.unpack_masked L) := @Arith.Laws.unpack_masked L
@[step] theorem Arith.unpack_spec : type_of% (@Arith.Laws.unpack L) := @Arith.Laws.unpack L
@[step] theorem Arith.keep_spec : type_of% (@Arith.Laws.keep L) := @Arith.Laws.keep L
theorem isZ_zero : IsZ zq.Zq.ZERO 0 := L.zero
theorem isZ_one : IsZ zq.Zq.ONE 1 := L.one
end
section
variable [L : Quad.Laws]
@[step] theorem Quad.of_spec : type_of% (@Quad.Laws.of L) := @Quad.Laws.of L
@[step] theorem Quad.part_spec : type_of% (@Quad.Laws.part L) := @Quad.Laws.part L
@[step] theorem Quad.gather_spec : type_of% (@Quad.Laws.gather L) := @Quad.Laws.gather L
@[step] theorem Quad.residues_spec : type_of% (@Quad.Laws.residues L) := @Quad.Laws.residues L
@[step] theorem Quad.scatter_spec : type_of% (@Quad.Laws.scatter L) := @Quad.Laws.scatter L
@[step] theorem Quad.twice_spec : type_of% (@Quad.Laws.twice L) := @Quad.Laws.twice L
@[step] theorem Quad.times_spec : type_of% (@Quad.Laws.times L) := @Quad.Laws.times L
@[step] theorem Quad.both_spec : type_of% (@Quad.Laws.both L) := @Quad.Laws.both L
@[step] theorem Quad.add_product_spec : type_of% (@Quad.Laws.add_product L) := @Quad.Laws.add_product L
@[step] theorem Quad.add_small_spec : type_of% (@Quad.Laws.add_small L) := @Quad.Laws.add_small L
@[step] theorem Quad.reduce_spec : type_of% (@Quad.Laws.reduce L) := @Quad.Laws.reduce L
@[step] theorem Quad.group_spec : type_of% (@Quad.Laws.group L) := @Quad.Laws.group L
@[step] theorem Quad.products_spec : type_of% (@Quad.Laws.products L) := @Quad.Laws.products L
@[step] theorem Quad.dot_spec : type_of% (@Quad.Laws.dot L) := @Quad.Laws.dot L
end

/-! ## Readings -/
theorem Q_eq : Q = 5444517870735015415413993718908291373057 := by norm_num [Q]
theorem val_lt (v : ZQ) : v.val < Q := ZMod.val_lt v
theorem IsZ.unique {x u v} (h : IsZ x u) (h' : IsZ x v) : u = v := ZMod.val_injective _ (h.2.symm.trans h'.2)
theorem IsZ.congr {x u v} (h : IsZ x u) (e : u = v) : IsZ x v := e ▸ h
theorem AreZ.empty : AreZ [] [] := List.Forall₂.nil
theorem AreZ.length {x v} (h : AreZ x v) : x.length = v.length := List.Forall₂.length_eq h
theorem AreZ.congr {x u v} (h : AreZ x u) (e : u = v) : AreZ x v := e ▸ h
theorem AreZ.get {x v} (h : AreZ x v) {i} (hi : i < x.length) : IsZ x[i] v[i]! := by
  have := h.length
  rw [getElem!_pos v i (by omega)]; exact List.Forall₂.get h hi (by omega)
theorem AreZ.get! {x v} (h : AreZ x v) {i} (hi : i < x.length) : IsZ x[i]! v[i]! := by rw [getElem!_pos x i hi]; exact h.get hi
theorem AreZ.of_get {x v} (e : x.length = v.length) (h : ∀ i < x.length, IsZ x[i]! v[i]!) : AreZ x v :=
  List.forall₂_of_length_eq_of_get e fun i h1 h2 => by have := h i h1; rwa [getElem!_pos x i h1, getElem!_pos v i h2] at this
theorem AreZ.of_fun {x n} {f : ℕ → ZQ} (e : x.length = n) (h : ∀ i < n, IsZ x[i]! (f i)) : AreZ x ((List.range n).map f) :=
  .of_get (by simp [e]) fun i hi => by rw [getElem!_pos (List.map f _) i (by simp; omega)]; simpa using h i (by omega)
theorem AreZ.append {x y u v} (h : AreZ x u) (h' : AreZ y v) : AreZ (x ++ y) (u ++ v) := List.rel_append h h'
theorem AreZ.push {x y u v} (h : AreZ x u) (h' : IsZ y v) : AreZ (x ++ [y]) (u ++ [v]) := h.append (.cons h' .nil)
theorem AreZ.take {x v} (h : AreZ x v) (n) : AreZ (x.take n) (v.take n) := List.forall₂_take n h
theorem AreZ.drop {x v} (h : AreZ x v) (n) : AreZ (x.drop n) (v.drop n) := List.forall₂_drop n h
theorem AreZ.set {x v y u} (h : AreZ x v) (h' : IsZ y u) (i) : AreZ (x.set i y) (v.set i u) := by
  induction h generalizing i with
  | nil => exact .nil
  | cons a b ih => cases i with
    | zero => exact .cons h' b
    | succ i => exact .cons a (ih i)
theorem AreZ.replicate {y u} (h : IsZ y u) (n) : AreZ (List.replicate n y) (List.replicate n u) := by
  induction n with
  | zero => exact .nil
  | succ n ih => exact .cons h ih
theorem AreZ.unique {x u v} (h : AreZ x u) (h' : AreZ x v) : u = v := by
  induction h generalizing v with
  | nil => cases h'; rfl
  | cons a _ ih => cases h' with | cons a' b' => rw [a.unique a', ih b']
theorem IsFour.mono {b b' x v} (h : IsFour b x v) (e : b ≤ b') : IsFour b' x v :=
  fun l hl => ⟨fun i hi => ((h l hl).1 i hi).trans_le e, (h l hl).2⟩
theorem IsFour.congr {b x u v} (h : IsFour b x u) (e : ∀ l < 4, u l = v l) : IsFour b x v := fun l hl => ⟨(h l hl).1, (h l hl).2.trans (e l hl)⟩
theorem IsSums.mono {b b' x v} (h : IsSums b x v) (e : b ≤ b') : IsSums b' x v :=
  fun l hl => ⟨fun i hi => ((h l hl).1 i hi).trans e, (h l hl).2⟩
theorem IsSums.congr {b x u v} (h : IsSums b x u) (e : ∀ l < 4, u l = v l) : IsSums b x v := fun l hl => ⟨(h l hl).1, (h l hl).2.trans (e l hl)⟩
theorem IsSum.congr {n s u v} (h : IsSum n s u) (e : u = v) : IsSum n s v := e ▸ h
theorem IsSum.mono {n m s u} (h : IsSum n s u) (e : n ≤ m) : IsSum m s u :=
  ⟨fun i hi => (h.1 i hi).trans (Nat.mul_le_mul_right _ e), h.2⟩
@[simp] theorem packZ_length (v : List ZQ) : (packZ v).length = (132 * v.length + 7) / 8 := by simp [packZ]
theorem unpackZ_length {n b v} (h : v ∈ unpackZ n b) : v.length = n ∧ b.length = (132 * n + 7) / 8 := by
  unfold unpackZ at h; split at h
  · next c => cases h; exact ⟨by simp [wordsZ], c.1⟩
  · cases h
@[step] theorem zq_clone (x) : zq.Zq.Insts.CoreCloneClone.clone x ⦃ r => r = x ⦄ := by simp [zq.Zq.Insts.CoreCloneClone.clone]
@[step] theorem four_clone (x) : zq.four.Four.Insts.CoreCloneClone.clone x ⦃ r => r = x ⦄ := by simp [zq.four.Four.Insts.CoreCloneClone.clone]

/-! ## Refusals -/
@[step] theorem check_spec (e : error.Abort) (b : Bool) : error.check e b ⦃ r => r = if b then .Ok () else .Err e ⦄ := by
  unfold error.check; cases b <;> simp [ct.open]
theorem check_eq (e : error.Abort) (b : Bool) : error.check e b = ok (if b then .Ok () else .Err e) := by
  unfold error.check; cases b <;> simp [ct.open]
@[step] theorem abort_from (e) : error.Abort.Insts.CoreConvertFromAbort.from e ⦃ r => r = .Engine e ⦄ := by
  simp [error.Abort.Insts.CoreConvertFromAbort.from]

/-! ## Constants -/
@[simp] theorem fold_val : zq.FOLD.val = 10239 := by simp [zq.FOLD]
@[simp] theorem degree_val : params.DEGREE.val = 256 := by simp [params.DEGREE]
@[simp] theorem width_val : params.WIDTH.val = 12 := by simp [params.WIDTH]
@[simp] theorem columns_val : params.COLUMNS.val = 31 := by simp [params.COLUMNS]
@[simp] theorem most_slots_val : params.MOST_SLOTS.val = 16384 := by simp [params.MOST_SLOTS]
@[simp] theorem most_groups_val : params.MOST_GROUPS.val = 64 := by simp [params.MOST_GROUPS]
@[simp] theorem most_parties_val : params.MOST_PARTIES.val = 32 := by simp [params.MOST_PARTIES]
@[simp] theorem masks_val : params.MASKS.val = 48 := by simp [params.MASKS]
@[simp] theorem cut_val : params.CUT.val = 57 := by simp [params.CUT]
@[simp] theorem z_bits_val : params.Z_BITS.val = 73 := by simp [params.Z_BITS]
@[simp] theorem lanes_val : zq.four.LANES.val = 4 := by simp [zq.four.LANES]
@[step] theorem opened_spec : params.OPENED ⦃ r => r.val = 23 ⦄ := by unfold params.OPENED; have := width_val; step*
@[step] theorem free_spec : params.FREE ⦃ r => r.val = 22 ⦄ := by unfold params.FREE; step*
@[step] theorem gaps_spec : params.GAPS ⦃ r => r.val = 9 ⦄ := by unfold params.GAPS; have := columns_val; step*
@[step] theorem sample_bits_spec : params.SAMPLE_BITS ⦃ r => r.val = 75 ⦄ := by unfold params.SAMPLE_BITS; have := cut_val; step*
theorem times_spec (x : U64) (k : U32) (h : k.val ≤ 140) (hx : x.val < 2 ^ 8) : params.times x k ⦃ r => big r = x.val * 2 ^ k.val ⦄ := by
  unfold params.times
  refine spec_bind (MoulinUnaided.Ring.pow2_spec k (by omega)) fun a ha => spec_mono (MoulinUnaided.Ring.mul_u64_spec a x) fun r hr => ?_
  have : (2 : ℤ) ^ k.val ≤ 2 ^ 140 := pow_le_pow_right₀ (by norm_num) h
  have p : (0 : ℤ) < 2 ^ k.val := by positivity
  have hx' : (x.val : ℤ) < 2 ^ 8 := by exact_mod_cast hx
  have q : (0 : ℤ) ≤ x.val := Int.natCast_nonneg _
  have b : (2 : ℤ) ^ k.val * x.val ≤ 2 ^ 140 * 2 ^ 8 := mul_le_mul this hx'.le q (by norm_num)
  rw [hr, ha, MoulinUnaided.Ring.wrap_eq (by rw [abs_of_nonneg (mul_nonneg p.le q)]; exact b.trans_lt (by norm_num)), mul_comm]
@[step] theorem noise_spec : params.NOISE ⦃ r => r.draws.val = 18 ∧ big r.extra = 185 * 2 ^ 42 ⦄ := by
  unfold params.NOISE; exact spec_bind (times_spec _ _ (by simp) (by simp)) fun a ha => (spec_ok _).2 ⟨rfl, ha⟩
@[step] theorem projection_spec : params.PROJECTION ⦃ r => r.draws.val = 23 ∧ big r.extra = 185 * 2 ^ 56 ⦄ := by
  unfold params.PROJECTION; exact spec_bind (times_spec _ _ (by simp) (by simp)) fun a ha => (spec_ok _).2 ⟨rfl, ha⟩
@[step] theorem product_spec : params.PRODUCT ⦃ r => r.draws.val = 44 ∧ big r.extra = 190 * 2 ^ 114 ⦄ := by
  unfold params.PRODUCT; exact spec_bind (times_spec _ _ (by simp) (by simp)) fun a ha => (spec_ok _).2 ⟨rfl, ha⟩
@[step] theorem lane_spec : params.LANE ⦃ r => r.draws.val = 39 ∧ big r.extra = 208 * 2 ^ 99 ⦄ := by
  unfold params.LANE; exact spec_bind (times_spec _ _ (by simp) (by simp)) fun a ha => (spec_ok _).2 ⟨rfl, ha⟩
@[step] theorem beta_z_spec : params.BETA_Z ⦃ r => big r = 36 * 2 ^ 140 ⦄ := by unfold params.BETA_Z; exact times_spec _ _ (by simp) (by simp)
@[step] theorem lane_bound_spec : params.LANE_BOUND ⦃ r => big r = 2 ^ 114 ⦄ := by
  unfold params.LANE_BOUND; exact spec_mono (times_spec _ _ (by simp) (by simp)) fun r h => by simpa using h
@[step] theorem product_bits_spec (s : Usize) (h : 0 < s.val) (h' : s.val ≤ 2 ^ 16) : params.product_bits s ⦃ r =>
    r.val = 41 + Nat.log2 (15 * s.val) + if s.val = 2 ∨ s.val = 4 then 1 else 0 ⦄ := by
  unfold params.product_bits
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  have : j.val < 32 := by rw [hj, Nat.log2_lt (by omega)]; omega
  have c (p : Bool) : (UScalar.cast_fromBool .U32 p).val = if p then 1 else 0 := by cases p <;> rfl
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  simp only [lift, bind_tc_ok]
  have e2 := c (decide (s = 2#usize)); have e4 := c (decide (s = 4#usize))
  have f2 : s = 2#usize ↔ s.val = 2 := by constructor <;> intro h <;> scalar_tac
  have f4 : s = 4#usize ↔ s.val = 4 := by constructor <;> intro h <;> scalar_tac
  simp only [decide_eq_true_eq] at e2 e4
  generalize UScalar.cast_fromBool .U32 (decide (s = 2#usize)) = u at *
  generalize UScalar.cast_fromBool .U32 (decide (s = 4#usize)) = w at *
  simp only [f2, f4] at e2 e4
  step as ⟨d, hd⟩
  · split_ifs at e2 <;> scalar_tac
  step as ⟨e, he⟩
  · split_ifs at e2 e4 <;> scalar_tac
  rw [he, hd, hb, ha, hj, hi, e2, e4]; split_ifs <;> omega
theorem sameList_u8 (a b : List U8) : core.cmp.sameList core.cmp.PartialEqU8 a b = ok (decide (a = b)) := by
  unfold core.cmp.sameList
  split
  · next h =>
    induction a generalizing b with
    | nil => cases b <;> simp_all [core.cmp.listEq]
    | cons x a ih => cases b with
      | nil => cases h
      | cons y b =>
        rw [core.cmp.listEq]
        by_cases e : x = y <;> simp [e, core.cmp.impls.PartialEqU8.eq, ih b (by simpa using h)]
  · next h => rw [decide_eq_false fun e => h (by rw [e])]
theorem late_eq : params.Form.LATE = ⟨1#u8, 32#usize, 11#usize⟩ := by unfold params.Form.LATE; rfl
@[step] theorem rank_spec (f) : params.Form.impl.rank f ⦃ r => r = f.rank ⦄ := by simp [params.Form.impl.rank]
@[step] theorem digit_spec (f) : params.Form.impl.digit f ⦃ r => r = f.digit ⦄ := by simp [params.Form.impl.digit]
@[step] theorem keyed_spec : params.Form.keyed params.Form.LATE ⦃ r => r.val = 8192 ⦄ := by
  rw [late_eq]; unfold params.Form.keyed; have := degree_val; step*
@[step] theorem dealt_spec : params.Form.dealt params.Form.LATE ⦃ r => r.val = 143360 ⦄ := by
  rw [late_eq]; unfold params.Form.dealt; have := degree_val; step*
@[step] theorem rows_spec : params.Form.rows params.Form.LATE ⦃ r => r.val = 683 ⦄ := by
  unfold params.Form.rows; have := width_val; step*; simp_all
@[step] theorem form_bytes_spec : params.Form.bytes params.Form.LATE ⦃ r => r.val = [1#u8, 32#u8, 11#u8] ⦄ := by
  rw [late_eq]; unfold params.Form.bytes; simp only [lift, bind_tc_ok, spec_ok, Array.make_val]
  have c (x : Usize) (y : U8) (h : x.val = y.val) : UScalar.cast .U8 x = y := by scalar_tac
  rw [c _ 32#u8 rfl, c _ 11#u8 rfl]
@[step] theorem form_read_spec (b : Slice U8) : params.Form.read b ⦃ r => r = if b.val = [1#u8, 32#u8, 11#u8] then some params.Form.LATE else none ⦄ := by
  unfold params.Form.read
  step as ⟨a, ha⟩
  have e : Slice.Insts.CoreCmpPartialEqArray.eq core.cmp.PartialEqU8 b a = ok (decide (b.val = a.val)) := by
    unfold Slice.Insts.CoreCmpPartialEqArray.eq; exact sameList_u8 _ _
  rw [e, ha]; by_cases h : b.val = [1#u8, 32#u8, 11#u8] <;> simp [h]
@[step] theorem form_eq_spec (a b) : params.Form.Insts.CoreCmpPartialEqForm.eq a b ⦃ r => r = true ↔ a = b ⦄ := by
  unfold params.Form.Insts.CoreCmpPartialEqForm.eq
  cases a; cases b; split_ifs <;> simp_all
@[step] theorem form_clone (x) : params.Form.Insts.CoreCloneClone.clone x ⦃ r => r = x ⦄ := by simp [params.Form.Insts.CoreCloneClone.clone]
end Refine.GlazeLasting
