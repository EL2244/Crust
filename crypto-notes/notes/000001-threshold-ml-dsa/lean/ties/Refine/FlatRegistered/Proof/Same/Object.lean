-- Copied by test/flat-copies.py. Do not edit.
import Refine.FlatRegistered.Proof.Same.Run
import Refine.FlatRegistered.Proof.Same.Words
import Refine.Flat.Proof.Math.Words
import Rust.FlatVerifyRegistered.Funs.Object
/-! # The parts of an object -/
noncomputable section
namespace Refine.FlatRegistered.Code
open Classical Aeneas Aeneas.Std Result Refine.Aggregate Refine.Flat aggregate_flat_verify_registered
open Rust (index_loop as_chunks_spec)
open Aggregate.Reader (wordsOf)

theorem set_spec (o : Slice U8) (j : Usize) (h : j.val / 8 < o.length) :
    object.set o j ⦃ b => b = true ↔ IsSet (bytes o.val) j.val ⦄ := by
  unfold object.set
  step*
  have h1 : j.val / 8 < o.val.length := h
  rw [isSet_iff, Math.Check.getD_bytes, List.getD_eq_getElem _ _ h1, decide_eq_true_iff, Nat.testBit_eq_decide_div_mod_eq,
    decide_eq_true_iff, ← Nat.shiftRight_eq_div_pow, UScalar.eq_equiv, i4_post, i3_post, i1_post, i2_post]
  simp [i_post]
theorem set_between_spec (o : Slice U8) (a b : Usize) (hab : a.val ≤ b.val) (hb : b.val ≤ 8 * o.length) :
    object.set_between o a b ⦃ v => v.val.map (·.val) =
      (List.range' a.val (b.val - a.val)).filter fun i => IsSet (bytes o.val) i ⦄ := by
  unfold object.set_between object.set_between_loop
  refine index_loop _ (fun k (v : alloc.vec.Vec Usize) => a.val ≤ k ∧ v.length ≤ k ∧ v.val.map (·.val) =
    (List.range' a.val (k - a.val)).filter fun i => IsSet (bytes o.val) i) _ a b _ hab ⟨le_rfl, by simp, by simp⟩ ?_ ?_
  · rintro i it it' v hi e ⟨h0, h1, h2⟩
    unfold object.set_between_loop.body
    simp only [e, bind_tc_ok]
    step with set_spec as ⟨c, hc⟩
    have e1 : List.range' a.val (i.val + 1 - a.val) = List.range' a.val (i.val - a.val) ++ [i.val] := by
      rw [show i.val + 1 - a.val = i.val - a.val + 1 by omega, List.range'_concat]; congr 2; omega
    split
    · step as ⟨w, hw⟩
      refine ⟨w, rfl, by omega, by simp [hw]; scalar_tac, ?_⟩
      rw [e1, List.filter_append, ← h2, hw, List.map_append, List.filter_cons_of_pos (by simpa using hc.1 ‹_›)]; rfl
    · refine (WP.spec_ok _).2 ⟨_, rfl, by omega, by omega, ?_⟩
      rw [e1, List.filter_append, ← h2, List.filter_cons_of_neg (by simpa using fun x => ‹¬ _› (hc.2 x))]; simp
  · rintro it it' v e ⟨-, -, h⟩
    unfold object.set_between_loop.body
    simp only [e, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, h⟩

theorem bitmap_spec (o : Slice U8) (nk : Usize) (hk : nk.val ≤ 2 ^ 14) : object.bitmap o nk ⦃ r => match r with
    | .Ok b => Laid nk.val (bytes o.val) ∧ b.val = o.val.take (8 * mapWords nk.val)
    | .Err e => e = .Length ∧ ¬ Laid nk.val (bytes o.val) ⦄ := by
  unfold object.bitmap object.bitmap_bytes
  step as ⟨w, hw⟩
  have hw : w.val = mapWords nk.val := by rw [hw, mapWords]; simp
  have hm : mapWords nk.val ≤ 256 ∧ nk.val ≤ 64 * mapWords nk.val := by unfold mapWords; omega
  step as ⟨n, hn⟩
  have hl : (bytes o.val).length = o.val.length := bytes_length _
  split
  · exact (WP.spec_ok _).2 ⟨rfl, fun h => by have := h.2.1; scalar_tac⟩
  step as ⟨c, hc⟩
  split
  · step as ⟨m, hm8⟩
    step with set_between_spec as ⟨v, hv⟩
    step as ⟨z, hz⟩
    have key : z = true ↔ ∀ i, nk.val ≤ i → i < 64 * mapWords nk.val → ¬ IsSet (bytes o.val) i := by
      have : z = true ↔ v.val.map (·.val) = [] := by simp [hz]
      rw [this, hv, List.filter_eq_nil_iff]
      simp only [List.mem_range'_1, decide_eq_true_eq]
      exact ⟨fun h i h1 h2 => h i ⟨h1, by omega⟩, fun h i h1 => h i h1.1 (by omega)⟩
    split
    · step as ⟨s, hs⟩
      exact ⟨⟨hl ▸ Nat.dvd_of_mod_eq_zero (by simpa using hc ▸ ‹c = true›), by scalar_tac, key.1 ‹_›⟩,
        by simp [hs, hn, hw, List.slice]⟩
    · exact (WP.spec_ok _).2 ⟨rfl, fun h => ‹¬ _› (key.2 h.2.2)⟩
  · exact (WP.spec_ok _).2 ⟨rfl, fun h => ‹¬ c = true› (hc ▸ by simpa [hl] using Nat.mod_eq_zero_of_dvd h.1)⟩
theorem indices_spec (o b : Slice U8) (nk : Usize) (_hk : nk.val ≤ 2 ^ 14) (hl : Laid nk.val (bytes o.val))
    (hb : b.val = o.val.take (8 * mapWords nk.val)) : object.set_between b 0#usize nk ⦃ v =>
      v.val.map (·.val) = (signersOf nk.val (bytes o.val)).sort (· ≤ ·) ⦄ := by
  have hm : nk.val ≤ 64 * mapWords nk.val := by unfold mapWords; omega
  have h2 := hl.2.1
  rw [bytes_length] at h2
  have hlen : b.length = 8 * mapWords nk.val := by simp [Slice.length, hb, h2]
  refine WP.spec_mono (set_between_spec b _ nk (by simp) (by omega)) fun v hv => ?_
  rw [hv, sort_signers, List.range_eq_range']
  refine List.filter_congr fun i hi => decide_eq_decide.2 ?_
  have hi : i < nk.val := by simpa using hi
  rw [isSet_iff, isSet_iff, Math.Check.getD_bytes, Math.Check.getD_bytes, hb]
  simp [List.getD_eq_getElem?_getD, show i / 8 < 8 * mapWords nk.val by omega]
theorem most_front_spec (pin : pins.Pin) (h : pin.row_bits.val ≤ 10) :
    object.most_front_words pin ⦃ r => r.val = 14 * 2 ^ pin.row_bits.val + 2 ^ 13 ⦄ := by
  unfold object.most_front_words
  have : 2 ^ pin.row_bits.val ≤ 2 ^ 10 := Nat.pow_le_pow_right (by norm_num) h
  have hs : 2 ^ 32 ≤ Usize.size := by have := Rust.usize_big; simp only [Usize.size, Usize.max] at *; scalar_tac
  step as ⟨a, ha⟩
  · have := System.Platform.numBits_eq; omega
  rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)] at ha
  step as ⟨b, hb, hb'⟩
  · have := System.Platform.numBits_eq; scalar_tac
  rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)] at hb
  step*

theorem cut_spec (o : Slice U8) (n : Usize) : object.cut o n ⦃ x y =>
    if n.val ≤ o.length then x.val = o.val.take n.val ∧ y.val = o.val.drop n.val else x.val = [] ∧ y.val = [] ⦄ := by
  unfold object.cut
  dsimp only
  split
  · step*
    rw [if_pos (by scalar_tac)]; simp [*, List.slice]
  · step*
    rw [if_neg (by scalar_tac)]; simp [*, List.slice]
/-- The parts after the bitmap: c values of w1, cb bytes of the digest and the proof, or a part that is short. -/
def Parted (x : object.Object) (rest : List U8) (c cb most : ℕ) : Prop :=
  if 768 * c + cb ≤ rest.length then
    x.w1.length = c ∧ (∀ j < c, x.w1.val[j]!.val = (rest.drop (768 * j)).take 768) ∧
      x.ct.val = (rest.drop (768 * c)).take cb ∧ (x.long = true ↔ most < (rest.length - (768 * c + cb)) / 8) ∧
      (x.long = false → wds x.proof.val = wordsOf (bytes (rest.drop (768 * c + cb))))
  else x.w1.length ≤ c ∧ ¬ (x.w1.length = c ∧ x.ct.length = cb)
theorem object_split_spec (pin : pins.Pin) (o b : Slice U8) (indices : alloc.vec.Vec Usize) (most : Usize) {cb : ℕ}
    (hcb : primes.ct_bytes pin ⦃ x => x.val = cb ⦄) (h8 : 8 ∣ o.length ∧ 8 ∣ b.length ∧ 8 ∣ cb) (hb : b.length ≤ o.length)
    (hi : indices.length ≤ 2 ^ 14) : object.Object.split pin o b indices most ⦃ x =>
      x.pin = pin ∧ x.indices = indices ∧ x.bitmap = b ∧
      Parted x (o.val.drop b.length) (match pin.form with | .Half => indices.length | .Whole => 0) cb most.val ⦄ := by
  unfold object.Object.split
  generalize hc : (match pin.form with | .Half => indices.length | .Whole => 0) = c
  have hc14 : c ≤ 2 ^ 14 := by rw [← hc]; split <;> omega
  have h1 : (if (match pin.form with | .Half => true | .Whole => false) = true then (alloc.vec.Vec.len indices) * mldsa.W1_BYTES
      else ok 0#usize : Result Usize) ⦃ r => r.val = 768 * c ⦄ := by
    have e : mldsa.W1_BYTES.val = 768 := by simp [global_simps]
    have := Rust.usize_big
    rw [← hc]
    cases pin.form
    · simp
    · simp only [if_true]
      step*
  simp only [form_half, bind_tc_ok]
  step with h1 as ⟨cl, hcl⟩
  step as ⟨s, hs, hs'⟩
  step with cut_spec as ⟨w1, rest, h2⟩
  step with hcb as ⟨k, hk⟩
  step with cut_spec as ⟨ct, rest1, h3⟩
  step as ⟨q, hq⟩
  have h4 : 8 ∣ rest1.length := by
    split at h2 <;> split at h3 <;> simp only [Slice.length, h3.2, h2.2, hs, List.length_drop, List.length_nil] <;> scalar_tac
  have h5 : (if q > most then ok (true, alloc.vec.Vec.new U64) else do
      let p ← statement.put_words (alloc.vec.Vec.new U64) rest1; ok (false, p) : Result (Bool × alloc.vec.Vec U64)) ⦃ l p =>
      (l = true ↔ most.val < rest1.length / 8) ∧ (l = false → wds p.val = wordsOf (bytes rest1.val)) ⦄ := by
    split
    · exact (WP.spec_ok _).2 ⟨by simp; scalar_tac, nofun⟩
    · step with put_words_spec as ⟨p, hp⟩
      exact ⟨by simp; scalar_tac, fun _ => by simpa [wds] using hp⟩
  step with h5 as ⟨l, p, h6, h7⟩
  obtain ⟨ch, r, e, h8'⟩ := as_chunks_spec 768#usize (by simp) w1
  simp only [e, bind_tc_ok]
  refine (WP.spec_ok _).2 ⟨rfl, rfl, rfl, ?_⟩
  have e768 : (768#usize : Usize).val = 768 := rfl
  have hs : s.val = o.val.drop b.length := hs
  have hlen : ch.length = w1.val.length / 768 := by simpa using congrArg List.length h8'
  rw [← hs, hcl] at *
  rw [hk] at h3
  unfold Parted
  simp only [Slice.length] at *
  split
  · rw [if_pos (by omega)] at h2
    rw [if_pos (by rw [h2.2, List.length_drop]; omega), h2.2, List.drop_drop] at h3
    have hw : w1.val.length = 768 * c := by rw [h2.1, List.length_take]; omega
    refine ⟨by rw [hlen, hw]; omega, fun j hj => ?_, h3.1, by rw [h6, h3.2, List.length_drop], by rwa [h3.2] at h7⟩
    have := congrArg (·[j]?) h8'
    have hj' : j < ch.val.length := by rw [hlen, hw]; omega
    simp only [List.getElem?_map, List.getElem?_eq_getElem hj', e768, hw, List.getElem?_range (show j < 768 * c / 768 by omega),
      Option.map_some, Option.some.injEq] at this
    rw [getElem!_pos ch.val j hj', this, h2.1, List.drop_take, List.take_take, min_eq_left (by omega)]
  · refine ⟨by split at h2 <;> rw [hlen, h2.1] <;> simp <;> omega, ?_⟩
    rintro ⟨a1, a2⟩
    split at h2
    · rw [if_neg (by rw [h2.2, List.length_drop]; omega)] at h3
      rw [h3.1] at a2; simp at a2; omega
    · rw [hlen, h2.1] at a1; simp at a1; omega

end Refine.FlatRegistered.Code
