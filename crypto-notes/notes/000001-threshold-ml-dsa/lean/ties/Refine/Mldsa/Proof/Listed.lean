import Refine.Mldsa.Statement.Listed
import Refine.Mldsa.Proof.Encode
import Rust.MldsaListed.Funs
/-! # listed.rs computes the test on listed keys -/
namespace Refine.Mldsa
open Aeneas Aeneas.Std Aeneas.Std.WP Result mldsa Fips204 Rust

theorem ends_ri (a : Poly) : ends (ri a) = a.val.countP fun v => v.val = 0 ∨ v.val = 1023 := by
  have hl : a.val.length = 256 := a.property
  have : (ri a).toList = a.val.map fun v => (v.val : ℤ) :=
    List.ext_getElem (by simp) fun i h1 h2 => by
      simp [ri]
  rw [ends, this, List.countP_map]
  exact List.countP_congr fun v _ => by simp; omega
@[step] theorem ends_spec (a : Poly) : listed.ends a ⦃ n => n.val = ends (ri a) ∧ n.val ≤ 256 ⦄ := by
  unfold listed.ends listed.ends_loop
  have hl : a.val.length = 256 := a.property
  refine index_loop _ (fun k (n : U32) => n.val = (a.val.take k).countP (fun v => v.val = 0 ∨ v.val = 1023) ∧ n.val ≤ k)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' n hi e ⟨hn, hk⟩
    have hi : i.val < 256 := hi
    simp only [listed.ends_loop.body, e, bind_tc_ok]
    step as ⟨b, eb⟩
    rw [List.take_succ_eq_append_getElem (by omega), List.countP_append, ← eb, ← hn]
    split
    · rename_i c
      step as ⟨m, hm⟩
      exact ⟨_, rfl, by simp [hm, c], by omega⟩
    rename_i c
    step as ⟨b', eb'⟩
    obtain rfl : b' = b := eb'.trans eb.symm
    split
    · rename_i c'
      step as ⟨m, hm⟩
      exact ⟨_, rfl, by simp [hm, c'], by omega⟩
    · rename_i c'
      have c : b'.val ≠ 0 := fun h => c (UScalar.eq_of_val_eq h)
      have c' : b'.val ≠ 1023 := fun h => c' (UScalar.eq_of_val_eq h)
      exact (spec_ok _).2 ⟨_, rfl, by simp [c, c'], by omega⟩
  · intro it it' n e ⟨hn, hk⟩
    simp only [listed.ends_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, by rw [hn, List.take_of_length_le (by simp), ends_ri], hk⟩
@[step] theorem filled_spec (set : params.Set) (pk : Slice U8) :
    listed.filled set pk ⦃ b => b = decide (Filled (par set) (bytes pk.val)) ⦄ := by
  have len : (par set).pkLen = 32 + 320 * (par set).k ∧ (par set).k ≤ 8 := by cases set <;> decide
  unfold listed.filled listed.filled_loop
  step as ⟨l, hl⟩
  split
  · rename_i c
    exact (spec_ok _).2 (decide_eq_false fun h => by have := h.1; rw [bytes_length] at this; scalar_tac).symm
  rename_i c
  have hp : pk.val.length = (par set).pkLen := by scalar_tac
  step as ⟨p, hpar⟩
  have hk := hpar.k
  refine spec_bind (index_loop _ (fun i (n : U32) => n.val = (((pkDecode (par set) (bytes pk.val)).2.toList.take i).map ends).sum ∧
    n.val ≤ 256 * i) (fun n : U32 => n.val = ((pkDecode (par set) (bytes pk.val)).2.toList.map ends).sum) _ _ _ (by simp) (by simp)
    (fun r it it' n hr e ⟨h1, h2⟩ => ?_) fun it it' n e ⟨h1, _⟩ => ?_) fun n hn => ?_
  · have : 320 * (r.val + 1) ≤ 320 * (par set).k := by omega
    simp only [listed.filled_loop.body, e, bind_tc_ok]
    step as ⟨i, hi⟩
    step as ⟨j, hj⟩
    step as ⟨a, _, ha⟩
    step as ⟨w, hw, hw'⟩
    step as ⟨m, hm⟩
    refine ⟨_, rfl, ?_, by omega⟩
    rw [hj, hi] at ha
    rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega), hm, h1, hw, ha]
    simp only [pkDecode, Option.toList_some, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      Vector.getElem_toList, Vector.getElem_ofFn]
    rfl
  · simp only [listed.filled_loop.body, e, bind_tc_ok]
    rw [List.take_of_length_le (by simp; omega)] at h1
    exact ⟨_, rfl, h1⟩
  · refine (spec_ok _).2 (decide_eq_decide.2 ?_)
    rw [Filled, bytes_length, and_iff_right hp, ← hn, UScalar.le_equiv, listed.MOST]
    rfl

/-- The count on the number that the bytes of a row spell, which the kernel evaluates fast. -/
def endsOf (x : ℕ) : ℕ := (List.range 256).countP fun i => x / 2 ^ (i * 10) % 2 ^ 10 = 0 ∨ x / 2 ^ (i * 10) % 2 ^ 10 = 1023
theorem ends_unpack (v : Bytes) : ends (simpleBitUnpack v (2 ^ 10 - 1)) = endsOf (Pack.number v) := by
  have : (simpleBitUnpack v (2 ^ 10 - 1)).toList = (List.range 256).map fun i => ((Pack.number v / 2 ^ (i * 10) % 2 ^ 10 : ℕ) : ℤ) :=
    List.ext_getElem (by simp) fun i h1 h2 => by
      simp only [simpleBitUnpack, bitlen_mask, bitsToInteger_part, Vector.getElem_toList, Vector.getElem_ofFn, List.getElem_map,
        List.getElem_range]
  rw [ends, this, List.countP_map]
  exact List.countP_congr fun i _ => by simp only [Function.comp, decide_eq_true_eq]; omega
theorem filled_iff (p : Params) (pk : Bytes) : Filled p pk ↔ pk.length = p.pkLen ∧
    ((List.range p.k).map fun r => endsOf (Pack.number (part pk (32 + 320 * r) 320))).sum ≤ 96 := by
  have : (pkDecode p pk).2.toList.map ends = (List.range p.k).map fun r => endsOf (Pack.number (part pk (32 + 320 * r) 320)) :=
    List.ext_getElem (by simp) fun i h1 h2 => by
      simp only [pkDecode, List.getElem_map, Vector.getElem_toList, Vector.getElem_ofFn, List.getElem_range, ← ends_unpack]
      rfl
  rw [Filled, this]
/-- A key whose bytes are all equal passes unless they are 0 or 255. -/
theorem filled_fill (set : params.Set) (b : Fin 256) : Filled (par set) (.replicate (par set).pkLen b) ↔ b ≠ 0 ∧ b ≠ 255 := by
  have len : (par set).pkLen = 32 + 320 * (par set).k ∧ 4 ≤ (par set).k := by cases set <;> decide
  have row : ∀ b : Fin 256, endsOf (Pack.number (.replicate 320 b)) = if b ≠ 0 ∧ b ≠ 255 then 0 else 256 := by decide +kernel
  have cut (r) (hr : r ∈ List.range (par set).k) : part (List.replicate (par set).pkLen b) (32 + 320 * r) 320 = .replicate 320 b := by
    have := List.mem_range.1 hr
    rw [part, List.drop_replicate, List.take_replicate, Nat.min_eq_left (by omega)]
  rw [filled_iff, List.map_congr_left fun r hr => by rw [cut r hr, row], List.map_const', List.sum_replicate_nat,
    List.length_range, List.length_replicate]
  split
  · exact iff_of_true ⟨rfl, by omega⟩ ‹_›
  · exact iff_of_false (by omega) ‹_›

end Refine.Mldsa
