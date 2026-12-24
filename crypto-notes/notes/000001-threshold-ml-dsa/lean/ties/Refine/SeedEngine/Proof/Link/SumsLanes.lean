import Refine.SeedEngine.Proof.Link.Factors
/-! # Numbers, factors and their products in one word of lanes -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Link
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Finset Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof hiding cell
open _root_.SeedEngine (slack leaf claimed gammaWeight Stage parts indexOf)
open Common (Bytes)
open Rust.Scalar (Mask)
variable {P : Plan} {y : Linked} {s : store.Store} {x : Mem} {st : link.State}

theorem size64 : UScalar.size .U64 = 18446744073709551616 := Refine.Mldsa.size64

theorem weighed_sum_spec (first : U64) (factors : Array U32 64#usize) (v : Array U64 64#usize) (h0 : first.val < 2 ^ 40)
    (hf : ∀ a < 64, (factors.val[a]!).val < 2 ^ 23) (hv : ∀ a < 64, (v.val[a]!).val < 2 ^ 23) :
    link.weighed_sum first factors v ⦃ r => r.val = first.val + ∑ a ∈ range 64, (factors.val[a]!).val * (v.val[a]!).val ∧
      r.val < 2 ^ 53 ⦄ := by
  unfold link.weighed_sum link.weighed_sum_loop
  refine index_loop _ (fun n (r : U64) => r.val = first.val + ∑ a ∈ range n, (factors.val[a]!).val * (v.val[a]!).val ∧
    r.val ≤ first.val + n * 2 ^ 46) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro a it it' r ha e ⟨g1, g2⟩
    rw [lanes_val] at ha
    simp only [link.weighed_sum_loop.body, e, bind_tc_ok, lift]
    step with Residue.at_spec factors a (by simpa using ha) as ⟨i, hi⟩
    step with Residue.at_spec v a (by simpa using ha) as ⟨j, hj⟩
    have b1 := hf _ ha
    have b2 := hv _ ha
    rw [← hi] at b1
    rw [← hj] at b2
    have e1 : (UScalar.cast .U64 i).val = i.val := by scalar_tac
    have e2 : (UScalar.cast .U64 (UScalar.cast .U32 j)).val = j.val := by
      rw [U32.cast_U64_val_eq, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
    have b3 : i.val * j.val < 2 ^ 46 := by nlinarith
    refine ⟨_, rfl, ?_⟩
    simp only [core.num.U64.wrapping_add, core.num.U64.wrapping_mul, UScalar.wrapping_add_val_eq, UScalar.wrapping_mul_val_eq, size64, e1, e2,
      sum_range_succ, ← hi, ← hj]
    omega
  · rintro it it' r e ⟨g1, g2⟩
    rw [lanes_val] at g1 g2
    simp only [link.weighed_sum_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, g1, by omega⟩

theorem add_masked_spec (v : Array U64 64#usize) (w : U64) (mask : Array U64 64#usize) (c : ℕ → Bool)
    (hm : ∀ a < 64, Mask (mask.val[a]!) (c a = true)) (hv : ∀ a < 64, (v.val[a]!).val + w.val < 2 ^ 64) :
    link.add_masked v w mask ⦃ r => ∀ a < 64, (r.val[a]!).val = (v.val[a]!).val + if c a then w.val else 0 ⦄ := by
  unfold link.add_masked link.add_masked_loop
  refine spec_mono (fill_loop _ (fun a (z : U64) => z.val = (v.val[a]!).val + if c a then w.val else 0) _ _ _ (by simp)
    (by simp [lanes_val]) ?_ ?_) fun r hr a ha => hr.1 a (by simp) (by rw [lanes_val]; exact ha)
  · intro a it it' z _ ha e _ g
    rw [lanes_val] at ha
    simp only [link.add_masked_loop.body, e, bind_tc_ok, lift]
    step with Residue.at_spec z a (by simpa using ha) as ⟨i, hi⟩
    step with Residue.at_spec mask a (by simpa using ha) as ⟨j, hj⟩
    step as ⟨z', hz⟩
    refine ⟨_, ?_, by rw [hz]⟩
    have := hv _ ha
    rw [core.num.U64.wrapping_add, UScalar.wrapping_add_val_eq, size64, hj, (hm _ ha).and_right, hi, g _ (.inr le_rfl)]
    split_ifs <;> omega
  · intro it it' z e
    simp only [link.add_masked_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 rfl

/-- The part of number i that its first b wires give. -/
def numberUp (P : Plan) (x : Mem) (n b i : ℕ) : ℕ :=
  (((numbersAt P n).bits.val.take b).map fun b => if (x.values b.1.val).ks.getD i 0 = 1 then b.2.val else 0).sum
theorem numbers_spec (h : Linking P s x) {n : ℕ} (hn : n < P.numbers.val.length) (word : Usize) (hw : word.val < wordsN P n)
    (t : ∀ i < bitsN P n, (x.values (wireN P n i)).There) :
    link.numbers (numbersAt P n) s word ⦃ r => ∀ a < 64, (r.val[a]!).val = numberAt P x n (64 * word.val + a) ⦄ := by
  unfold link.numbers link.numbers_loop
  refine index_loop _ (fun b (z : Array U64 64#usize × Array U64 64#usize) =>
    ∀ a < 64, (z.1.val[a]!).val = numberUp P x n b (64 * word.val + a)) _ _ _ _ (by simp) (fun a ha => ?_) ?_ ?_
  · simp only [Array.repeat_val]; exact Residue.replicate_zero rfl _ _
  · rintro i it it' ⟨v, mask⟩ hi e g
    have hi : i.val < (numbersAt P n).bits.val.length := by simpa using hi
    dsimp only at g
    simp only [link.numbers_loop.body, e, bind_tc_ok, lift]
    step as ⟨w, u, hb⟩
    have ew : w.val = wireN P n i.val := by rw [wireN, getElem!_pos (numbersAt P n).bits.val _ hi, ← hb]
    step with value_bits h.stands w (ew ▸ wireN_is h.link hn hi) (ew ▸ t _ hi) as ⟨d, d1, d2, d3⟩
    step as ⟨ws, hs⟩
    have hl : word.val < ws.val.length := by rw [hs, d1]; exact hw
    step as ⟨z, hz⟩
    step with masks_spec h.words z mask as ⟨m, hm⟩
    step as ⟨w', u', hb'⟩
    have eu : u' = u := (Prod.ext_iff.1 (hb'.trans hb.symm)).2
    subst eu
    have up : ∀ j, numberUp P x n (i.val + 1) j = numberUp P x n i.val j + if bit (wordsOf d) j then u'.val else 0 := fun j => by
      rw [numberUp, sum_take_succ _ _ hi, ← hb, numberUp]
      dsimp only
      rw [d3]
      cases bit (wordsOf d) j <;> simp
    have le : ∀ j, numberUp P x n i.val j < 2 ^ 23 := fun j => (sum_take_le _ _ _).trans_lt (numberAt_lt (x := x) h.link hn j)
    have e1 : (UScalar.cast .U64 u').val = u'.val := by scalar_tac
    step with add_masked_spec v (UScalar.cast .U64 u') m (fun a => z.val.testBit a) hm (fun a ha => by
      have := le (64 * word.val + a)
      have := u'.hBounds
      simp only [UScalarTy.numBits] at this
      rw [g a ha, e1]; omega) as ⟨r, hr⟩
    refine ⟨_, rfl, fun a ha => ?_⟩
    rw [hr a ha, g a ha, up, e1, hz, ← hs, ← Copy.bit_at _ _ _ hl ha]
  · rintro it it' ⟨v, mask⟩ e g
    simp only [link.numbers_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, fun a ha => ?_⟩
    rw [g a ha, numberUp, List.take_of_length_le (by simp), numberAt]

end Refine.SeedEngine.Batch.Proof.Link
