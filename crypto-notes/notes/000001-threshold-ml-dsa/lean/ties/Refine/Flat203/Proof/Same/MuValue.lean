-- Copied by test/flat-copies.py. Do not edit.
import Refine.Flat203.Proof.Same.Diagram
import Refine.Aggregate.Proof.FramesBytes
/-! # The value of link 1 -/
noncomputable section
namespace Refine.Flat203.Code
open Aeneas Aeneas.Std Result Finset Aggregate.Iop Refine.Aggregate Refine.Flat aggregate_flat_verify_203
open Rust (range_loop usize_big deref_val)
open Aggregate.Iop.Fields (K)
open Aggregate.Reader (wordsOf)

theorem word_bytes (d : Array U8 64#usize) {i : ℕ} (hi : i < 8) : ((wordsOf (bytes d.val)).getD i 0).val =
    d.val[8 * i]!.val + 256 * d.val[8 * i + 1]!.val + 65536 * d.val[8 * i + 2]!.val + 16777216 * d.val[8 * i + 3]!.val +
      2 ^ 32 * (d.val[8 * i + 4]!.val + 256 * d.val[8 * i + 4 + 1]!.val + 65536 * d.val[8 * i + 4 + 2]!.val +
        16777216 * d.val[8 * i + 4 + 3]!.val) := by
  have b (k : ℕ) (hk : k < 8) := wordAt_byte d hi hk
  have h : (wordAt d i).val < 2 ^ 64 := (wordAt d i).isLt
  have b0 := b 0 (by omega)
  have b1 := b 1 (by omega)
  have b2 := b 2 (by omega)
  have b3 := b 3 (by omega)
  have b4 := b 4 (by omega)
  have b5 := b 5 (by omega)
  have b6 := b 6 (by omega)
  have b7 := b 7 (by omega)
  change (wordAt d i).val = _
  simp only [Nat.add_zero, Nat.add_assoc, Nat.reduceAdd, Nat.reducePow] at *
  omega

theorem mu_words_spec {t : ℕ → L} (d : Array U8 64#usize) (ws : Slice e.E) (hw : Pt IsL ws.val 16 t) :
    boolean.plain.mu_words d ws ⦃ r =>
      toL r = ∑ i ∈ range 8, t i * algebraMap K L (Fields.word ((wordsOf (bytes d.val)).getD i 0)) ⦄ := by
  unfold boolean.plain.mu_words boolean.plain.mu_words_loop
  have := usize_big
  step as ⟨s0, h0⟩
  refine WP.spec_bind (range_loop _ 8 (fun k y => accL y =
    ∑ i ∈ range k, t i * algebraMap K L (Fields.word ((wordsOf (bytes d.val)).getD i 0)))
    (fun y => accL y = ∑ i ∈ range 8, t i * algebraMap K L (Fields.word ((wordsOf (bytes d.val)).getD i 0)))
    _ _ rfl (by simp) (by simp [h0]) ?_ ?_) ?_
  · intro k it it' y hk h hy
    simp only [boolean.plain.mu_words_loop.body, h, bind_tc_ok, lift]
    step as ⟨i1, e1⟩
    step with four_spec d.to_slice i1 (by simp; omega) as ⟨lo, hlo⟩
    step as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    step with four_spec d.to_slice i5 (by simp; omega) as ⟨hi, hhi⟩
    step as ⟨sh, hsh⟩
    step with slice_get hw k (by omega) as ⟨x, hx⟩
    step as ⟨z, hz⟩
    refine ⟨z, rfl, ?_⟩
    have l1 : lo.val < 2 ^ 32 := lo.hBounds
    have l2 : hi.val < 2 ^ 32 := hi.hBounds
    have c1 : (UScalar.cast .U64 lo).val = lo.val := by scalar_tac
    have c2 : (UScalar.cast .U64 hi).val = hi.val := by scalar_tac
    have e : (UScalar.cast .U64 lo ||| sh).val = lo.val + 2 ^ 32 * hi.val := by
      rw [UScalar.val_or, c1, hsh, c2, Nat.shiftLeft_eq, size64, Nat.mod_eq_of_lt (by omega), Nat.or_comm, Nat.mul_comm,
        ← Nat.two_pow_add_eq_or_of_lt l1, Nat.add_comm]
    rw [sum_range_succ, hz, hy, hx, toK, e, word_bytes d hk, hlo, hhi, e5, e4, e1, Rust.to_slice_val]
  · intro it y h hy
    simp only [boolean.plain.mu_words_loop.body, h, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨y, rfl, hy⟩
  · intro y hy
    step as ⟨r, hr⟩
    rw [hr, hy]

theorem mu_value_spec {n : ℕ} {cs cw : ℕ → L} {w : ℕ → Fin 8 → Word} (mu : Slice (Array U8 64#usize)) (slot word : Slice e.E)
    (hn : n ≤ 31) (hl : mu.length ≤ 2 ^ n)
    (hm : ∀ j (hj : j < mu.val.length) (i : Fin 8), (wordsOf (bytes mu.val[j].val)).getD i 0 = w j i)
    (hs : Pt IsL slot.val n cs) (hw : Pt IsL word.val 4 cw) : boolean.plain.mu_value mu slot word ⦃ r =>
      toL r = ∑ j ∈ range mu.length, eqv n cs j * ∑ i : Fin 8, eqv 4 cw i * algebraMap K L (Fields.word (w j i)) ⦄ := by
  unfold boolean.plain.mu_value boolean.plain.mu_value_loop
  step with eq_table_spec slot hs hn as ⟨ts, hts⟩
  step with eq_table_spec word hw (by norm_num) as ⟨tw, htw⟩
  replace htw : Pt IsL (alloc.vec.Vec.deref tw).val 16 (eqv 4 cw) := by rw [deref_val]; exact htw
  step as ⟨s0, h0⟩
  refine WP.spec_bind (range_loop _ mu.length (fun k y => accL y =
    ∑ j ∈ range k, eqv n cs j * ∑ i : Fin 8, eqv 4 cw i * algebraMap K L (Fields.word (w j i)))
    (fun y => accL y = ∑ j ∈ range mu.length, eqv n cs j * ∑ i : Fin 8, eqv 4 cw i * algebraMap K L (Fields.word (w j i)))
    _ _ (by simp) (by simp) (by simp [h0]) ?_ ?_) ?_
  · intro k it it' y hk h hy
    have hk' : k.val < mu.val.length := hk
    have := hts.1
    simp only [boolean.plain.mu_value_loop.body, h, bind_tc_ok]
    step as ⟨x, hx⟩
    step as ⟨d, hd⟩
    step with mu_words_spec d _ htw as ⟨v, hv⟩
    step as ⟨z, hz⟩
    refine ⟨z, rfl, ?_⟩
    have e : toL v = ∑ i : Fin 8, eqv 4 cw i * algebraMap K L (Fields.word (w k.val i)) := by
      rw [hv, sum_range]
      exact sum_congr rfl fun i _ => by rw [← hm k.val hk' i, hd]
    rw [sum_range_succ, hz, hy, e, hx, hts.get (by omega)]
  · intro it y h hy
    simp only [boolean.plain.mu_value_loop.body, h, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨y, rfl, hy⟩
  · intro y hy
    step as ⟨r, hr⟩
    rw [hr, hy]

end Refine.Flat203.Code
