-- Copied by test/flat-copies.py. Do not edit.
import Refine.FlatRegistered.Proof.Same.RegAbs
import Refine.FlatRegistered.Proof.Same.Place
import Refine.Flat203.Proof.Math.Pair
import Refine.Flat.Proof.Scalars
import Rust.FlatVerifyRegistered.Funs.RegisteredOpened
/-! # The fields of an opened row -/
noncomputable section
namespace Refine.FlatRegistered.Code
open Aeneas Aeneas.Std Result Finset Aggregate.Iop Refine.Aggregate Refine.Flat Rust aggregate_flat_verify_registered
open Aggregate.Registered (field)
open Refine.Flat203 (field_pair field_lt field_congr)

/-- The first bit and the count of bits of column c. -/
def columnBit (c : ℕ) : ℕ := if c < 148 then 23 * c else 3404 + 41 * (c - 148)
@[inherit_doc columnBit]
def columnBits (c : ℕ) : ℕ := if c < 148 then 23 else 41
theorem RING_COLUMNS_val : registered.RING_COLUMNS.val = 148 := by simp [registered.RING_COLUMNS]
theorem DIGEST_COLUMNS_val : registered.DIGEST_COLUMNS.val = 128 := by simp [registered.DIGEST_COLUMNS]
theorem LEAF_WORDS_val : registered.LEAF_WORDS.val = 136 := by simp [registered.LEAF_WORDS]
theorem RING_BITS_val : registered.RING_BITS.val = 23 := by simp [registered.RING_BITS]
theorem DIGEST_BITS_spec : registered.DIGEST_BITS ⦃ r => r.val = 41 ⦄ := by
  unfold registered.DIGEST_BITS
  refine (WP.spec_ok _).2 ?_
  rw [UScalar.cast_val_eq, BITS_val]
  cases System.Platform.numBits_eq <;> simp [*]

theorem column_field_spec (c : Usize) (hc : c.val ≤ 276) : registered.field c ⦃ r => r.1.val = columnBit c.val ∧ r.2.val = columnBits c.val ⦄ := by
  have h1 := RING_COLUMNS_val
  have h2 := RING_BITS_val
  unfold registered.field
  split
  · rename_i h
    have h' : c.val < 148 := by scalar_tac
    step as ⟨i, hi⟩
    simp [columnBit, columnBits, h', hi, h2]
  · rename_i h
    have h' : ¬ c.val < 148 := by scalar_tac
    step as ⟨b, hb⟩
    step as ⟨i, hi⟩
    step with DIGEST_BITS_spec as ⟨d, hd⟩
    step as ⟨j, hj⟩
    step as ⟨k, hk⟩
    step with DIGEST_BITS_spec as ⟨d', hd'⟩
    simp only [columnBit, columnBits, if_neg h']
    exact ⟨by rw [hk, hb, hj, hd, hi, h1, h2], hd'⟩

theorem column_value_spec (w : Slice U64) (first c : Usize) (hc : c.val < 276) (hw : first.val + 136 ≤ w.length) :
    registered.value w first c ⦃ r => r.val = field (fun j => w.val[first.val + j]!.val) (columnBit c.val) (columnBits c.val) ⦄ := by
  unfold registered.value
  step with column_field_spec c hc.le as ⟨a, bits, ha, hb⟩
  have h1 : a.val / 64 + 1 < 136 := by rw [ha, columnBit]; split <;> omega
  have h2 : bits.val ≤ 41 := by rw [hb, columnBits]; split <;> omega
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨lo, hlo⟩
  step as ⟨lo', hlo'⟩
  step as ⟨i4, hi4⟩
  step as ⟨i5, hi5⟩
  step as ⟨i6, hi6⟩
  step as ⟨hi, hhi⟩
  step as ⟨hi', hhi'⟩
  step as ⟨up, hup, _⟩
  step as ⟨pair, hpair, _⟩
  step as ⟨s, hs⟩
  step as ⟨x, hx, _⟩
  step as ⟨y, hy⟩
  step as ⟨o, ho, _⟩
  have h3 : 2 ^ bits.val ≤ 2 ^ 41 := Nat.pow_le_pow_right (by norm_num) h2
  have ho' : o.val = 2 ^ bits.val := by rw [ho, Nat.one_shiftLeft, size64, Nat.mod_eq_of_lt (by omega)]
  have h4 : 0 < 2 ^ bits.val := Nat.two_pow_pos _
  step as ⟨m, hm⟩
  have e1 : lo.val = w.val[first.val + a.val / 64]!.val := by
    rw [hlo, getElem!_pos _ _ (by scalar_tac)]; congr 2; omega
  have e2 : hi.val = w.val[first.val + (a.val / 64 + 1)]!.val := by
    rw [hhi, getElem!_pos _ _ (by scalar_tac)]; congr 2; omega
  have b1 : lo.val < 2 ^ 64 := lo.hBounds
  have b2 : hi.val < 2 ^ 64 := hi.hBounds
  have e3 : pair.val = lo.val + 2 ^ 64 * hi.val := by
    rw [hpair, UScalar.val_or, hlo', hup, hhi', cast128_val, cast128_val, size128, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega), Nat.or_comm, Nat.add_comm, Nat.mul_comm]
    exact (Nat.two_pow_add_eq_or_of_lt b1 _).symm
  rw [UScalar.val_and, hm, ho', hy, cast64_val, hx, hs, e3, Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega)), ← ha, ← hb,
    field_pair _ (fun j => (w.val[first.val + j]!).hBounds) _ _ (by omega), ← e1, ← e2, Nat.shiftRight_eq_div_pow]

/-- The leaf holds the fields of the row w, reduced. -/
def LeafOf (l : registered.Leaf) (w : ℕ → ℕ) : Prop :=
  (∀ c < 148, l.ring.val[c]!.val = field w (23 * c) 23 % 8380417) ∧
    ∀ c < 128, l.digest.val[c]!.val = field w (3404 + 41 * c) 41 % Aggregate.Flat.p

theorem leaf_at_spec (w : Slice U64) (first : Usize) (hw : first.val + 136 ≤ w.length) :
    registered.Leaf.at w first ⦃ l => LeafOf l fun j => w.val[first.val + j]!.val ⦄ := by
  have h1 := RING_COLUMNS_val
  have h2 := DIGEST_COLUMNS_val
  unfold registered.Leaf.at registered.ring_fields registered.ring_fields_loop registered.digest_fields
    registered.digest_fields_loop
  refine WP.spec_bind (fill_packed id _ (fun c (v : U32) => v.val = field (fun j => w.val[first.val + j]!.val) (23 * c) 23 % 8380417)
    _ _ (by simp [h1]) ?_ ?_) fun a ha => ?_
  · intro i it it' x hi e
    simp only [registered.ring_fields_loop.body, e, bind_tc_ok, id]
    step with column_value_spec w first i (by omega) hw as ⟨v, hv⟩
    rw [columnBit, columnBits, if_pos (by omega), if_pos (by omega)] at hv
    have := field_lt (fun j => w.val[first.val + j]!.val) (23 * i.val) 23
    have hq := Q_val
    step as ⟨v', hv'⟩
    step as ⟨z, hz⟩
    step as ⟨b, hb⟩
    refine ⟨z, ?_, by rw [hb]⟩
    rw [hz, hq, hv', UScalar.cast_val_eq, hv, Nat.mod_eq_of_lt (a := field _ _ _) (by simp only [UScalarTy.U32_numBits_eq]; omega)]
  · intro it it' x e
    simp [registered.ring_fields_loop.body, e]
  refine WP.spec_bind (fill_packed id _
    (fun c (v : U64) => v.val = field (fun j => w.val[first.val + j]!.val) (3404 + 41 * c) 41 % Aggregate.Flat.p)
    _ _ (by simp [h2]) ?_ ?_) fun b hb => ?_
  · intro i it it' x hi e
    simp only [registered.digest_fields_loop.body, e, bind_tc_ok, id]
    step as ⟨c, hc⟩
    step with column_value_spec w first c (by omega) hw as ⟨v, hv⟩
    rw [columnBit, columnBits, if_neg (by omega), if_neg (by omega), show c.val - 148 = i.val by omega] at hv
    step with P_spec as ⟨q, hq⟩
    have h0 : q.val ≠ 0 := by rw [hq, p_val]; omega
    generalize Aggregate.Flat.p = N at hq ⊢
    step as ⟨z, hz⟩
    step as ⟨b, hb⟩
    exact ⟨z, by rw [hz, hq, hv], by rw [hb]⟩
  · intro it it' x e
    simp [registered.digest_fields_loop.body, e]
  exact (WP.spec_ok _).2 ⟨fun c hc => ha c (by omega), fun c hc => hb c (by omega)⟩

theorem LeafOf.congr {l : registered.Leaf} {w w' : ℕ → ℕ} (h : LeafOf l w) (e : ∀ j < 136, w j = w' j) : LeafOf l w' :=
  ⟨fun c hc => by rw [h.1 c hc, field_congr fun j hj => e j (by omega)],
    fun c hc => by rw [h.2 c hc, field_congr fun j hj => e j (by omega)]⟩

theorem key_leaves_spec {x : registered.Opened} {tq : ℕ} {q : Flat203.Reg.Queried Fq Fp} (h : KeyRowsIs x tq q) :
    x.leaves ⦃ r => r.length = tq ∧ ∀ i (hi : i < r.val.length), LeafOf r.val[i] (q.row i) ⦄ := by
  have hl : x.queries.val.length = tq := by rw [← h.queries.2.1, ← h.queries.1, List.length_map]
  have hd : x.distinct.val.length = (Flat203.distinct q.xs).length := by rw [← h.distinct, List.length_map]
  have hr : x.rows.val.length = (Flat203.distinct q.xs).length * 136 := by rw [← h.rows.2, ← h.rows.1, wds_length]
  have hw := LEAF_WORDS_val
  unfold registered.Opened.leaves registered.Opened.leaves_loop
  refine index_loop _ (fun k (v : alloc.vec.Vec registered.Leaf) => v.val.length = k ∧ ∀ i (hi : i < v.val.length),
    LeafOf v.val[i] (q.row i)) _ _ _ _ (by simp) ⟨by simp [alloc.vec.Vec.with_capacity], by simp [alloc.vec.Vec.with_capacity]⟩ ?_ ?_
  · rintro i it it' v hi e ⟨hv, hv'⟩
    have hi' : i.val < x.queries.val.length := by simpa using hi
    simp only [registered.Opened.leaves_loop.body, e, bind_tc_ok]
    step as ⟨y, hy⟩
    have ey : y.val = q.xs.getD i.val 0 := by
      rw [← h.queries.1, List.getD_eq_getElem _ _ (by simpa using hi'), List.getElem_map, hy]
    have hm : y.val ∈ Flat203.distinct q.xs := by
      rw [Flat203.distinct, Finset.mem_sort, List.mem_toFinset, ← h.queries.1, hy]
      exact List.mem_map_of_mem (List.getElem_mem _)
    refine WP.spec_bind (rising_place_spec x.distinct.deref y (by
      rw [deref_val, h.distinct]; exact (Finset.sortedLT_sort _).pairwise) (by rwa [deref_val, h.distinct])) fun k hk => ?_
    have hk1 : k.val = (Flat203.distinct q.xs).idxOf (q.xs.getD i.val 0) := by
      rw [hk.1, ← ey, deref_val, h.distinct]
    have hk2 : k.val < (Flat203.distinct q.xs).length := by simpa [← hd, Slice.length] using hk.2
    have := x.rows.property
    step as ⟨a, ha⟩
    rw [hw] at ha
    refine WP.spec_bind (leaf_at_spec x.rows.deref a (by rw [Slice.length, deref_val]; omega)) fun l hlf => ?_
    step as ⟨v', hp⟩
    refine ⟨v', rfl, by simp [hp, hv], fun j hj => ?_⟩
    simp only [hp] at hj ⊢
    by_cases c : j < v.val.length
    · rw [List.getElem_append_left c]; exact hv' j c
    · have : j = i.val := by simp at hj; omega
      subst this
      rw [List.getElem_append_right (by omega), List.getElem_singleton]
      refine hlf.congr fun j hj => ?_
      show x.rows.deref.val[a.val + j]!.val = _
      rw [deref_val, Flat203.Reg.Queried.row, ← hk1, ← h.rows.1, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_take,
        List.getElem_drop, getElem!_pos _ _ (by omega)]
      simp only [wds, List.getElem_map, wd_val, ha]
  · rintro it it' v e ⟨hv, hv'⟩
    simp only [registered.Opened.leaves_loop.body, e, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨v, rfl, by simpa [hl] using hv, hv'⟩

end Refine.FlatRegistered.Code
