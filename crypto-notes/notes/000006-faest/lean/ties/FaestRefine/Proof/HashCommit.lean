import FaestRefine.Proof.Basic
import Faest.Proof.TreeLeaves
/-! The loops of `hash::commitment` -/
namespace FaestRefine
open Aeneas Aeneas.Std Aeneas.Std.WP Result Faest Faest.Ctx TfCore faest tf_core tf_core.bits
variable {E : Env} {b : Slice U8} {coms : List (List E.C.Com)}
attribute [local step] Basic.new_spec Basic.absorb_spec leaf_index_spec leaf_commitment_bytes_spec deep_vectors_spec

theorem Enc.of_input {a : List U8} {t : Tag} {x y : Bits} {n : Nat} (h : Enc a (xof t x n)) (e : x = y) :
    Enc a (xof t y n) := e ▸ h

namespace Hash
/-- The hash of one vector of leaf commitments. -/
abbrev digest (l : List E.C.Com) : BitVec (2 * 128) := xof .H1 (bitsL l) _

theorem take_succ (hs : E.C.Shaped coms) {i : Nat} (hi : i < E.tau) : coms.take (i + 1) = coms.take i ++ [coms.getD i []] := by
  have : i < coms.length := hs.1 ▸ hi
  rw [List.take_add_one, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this]; rfl
theorem length_take (hs : E.C.Shaped coms) {i : Nat} (hi : i ≤ E.tau) :
    ((coms.take i).flatMap bitsL).length = E.first i * E.P.ncom := by
  induction i with
  | zero => simp [E.first_zero]
  | succ i ih =>
    rw [take_succ hs hi, List.flatMap_append, List.length_append, ih (by omega), E.first_succ, Nat.add_mul,
      List.flatMap_singleton, bitsL_length, hs.2 i hi]

theorem vector_spec (hs : E.C.Shaped coms) (hb : bits b.val = coms.flatMap bitsL) (i : Usize) (hi : i.val < E.tau) :
    hash.vector E.p b i ⦃ s => bits s.val = bitsL (coms.getD i.val []) ∧ 8 * s.length = E.P.N i.val * E.P.ncom ⦄ := by
  have hl := congrArg List.length hb
  rw [length_bits, ← List.take_length (l := coms), hs.1, length_take hs le_rfl] at hl
  have h1 := E.first_mono (Nat.succ_le_of_lt hi)
  have h2 := E.first_succ i.val
  have h3 := E.first_tau
  have := E.sizes
  have key : ((coms.flatMap bitsL).drop (E.first i.val * E.P.ncom)).take (E.P.N i.val * E.P.ncom) = bitsL (coms.getD i.val []) := by
    conv_lhs => rw [← List.take_append_drop (i.val + 1) coms, take_succ hs hi]
    rw [List.flatMap_append, List.flatMap_append, List.append_assoc, List.drop_left' (length_take hs hi.le),
      List.flatMap_singleton, List.take_left' (by rw [bitsL_length, hs.2 _ hi])]
  unfold hash.vector
  rcases E.ell_cases with ⟨-, -, -, hn⟩ | ⟨-, -, -, hn⟩ <;> step*
  all_goals
    have e : i5.val - i2.val = E.P.N i.val * width.val := by simp [*, Nat.add_mul]
    have w (n : Nat) : 8 * (n * width.val) = n * E.P.ncom := by rw [← width_post, Nat.mul_left_comm]
    rw [s_post1, s_post, List.slice, bits_take, bits_drop, hb, e, i2_post, i1_post, w, w]
    exact ⟨key, rfl⟩

theorem times8_spec (s : shake.Shake 168#usize) : s.times8 ⦃ r => r.inputs = .replicate 8 s.input ⦄ := by
  simp [shake.Shake.times8]
theorem absorb8_spec (s : shake.ShakeTimes8 168#usize) (data : Std.Array (Slice U8) 8#usize)
    (h : ∃ n, ∀ a ∈ data.val, 8 * a.length = n) : s.absorb data ⦃ s' back =>
      s'.inputs = List.zipWith (fun x (a : Slice U8) => x ++ bits a.val) s.inputs data.val ∧ back = id ⦄ := by
  obtain ⟨n, h⟩ := h
  rw [shake.ShakeTimes8.absorb, if_pos fun a ha b hb => by have := h a ha; have := h b hb; omega]; simp
theorem finish8_spec (s : shake.ShakeTimes8 168#usize) : s.finish 32#usize ⦃ r =>
    ∀ j (h : j < r.val.length), r.val[j].val = output (s.inputs.getD j []) 0 32 ⦄ := by
  simp [shake.ShakeTimes8.finish]
attribute [local step] times8_spec absorb8_spec finish8_spec Basic.min_spec

theorem hash_vectors_spec (hs : E.C.Shaped coms) (hb : bits b.val = coms.flatMap bitsL) (first last : Usize)
    (h : first.val ≤ last.val) (h8 : last.val < first.val + 8) (ht : last.val < E.tau)
    (hd : first.val < E.P.tau1 ↔ last.val < E.P.tau1) :
    hash.hash_vectors E.p b first last ⦃ r => ∀ j (h : j < r.val.length), first.val + j ≤ last.val →
      Enc r.val[j].val (digest (coms.getD (first.val + j) [])) ⦄ := by
  have hv (i : Usize) (h1 : first.val ≤ i.val) (h2 : i.val ≤ last.val) : hash.vector E.p b i ⦃ s =>
      bits s.val = bitsL (coms.getD i.val []) ∧ 8 * s.length = E.P.N first.val * E.P.ncom ⦄ := by
    simpa only [Params.N, Params.d, show i.val < E.P.tau1 ↔ first.val < E.P.tau1 by omega]
      using vector_spec hs hb i (by omega)
  replace ht : last.val < 17 := by have := E.sizes; omega
  clear hd
  have tag : hash.COMMITMENT.val = domain .H1 := by simp [hash.COMMITMENT, domain]
  unfold hash.hash_vectors; step*
  · intro j _ hj
    obtain rfl : j = 0 := by omega
    rw [show (Array.repeat 8#usize a).val[0] = a from rfl]
    exact (a_post _ tag).of_input (by rw [s2_post, s_post, s1_post]; rfl)
  · refine ⟨E.P.N first.val * E.P.ncom, ?_⟩
    simp only [Array.make, Array.from_val, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_self, *]
  · exact ⟨8, by simp [Array.make, *]⟩
  · have : first.val ≠ last.val := by scalar_tac
    have e : (absorb_back1 st1).inputs =
        tab 8 fun j => bitsL (coms.getD (min last.val (first.val + j)) []) ++ bits [hash.COMMITMENT] := by
      simp [tab, List.range_succ, Array.make, *, show min last.val (first.val + 1) = first.val + 1 by omega,
        show last.val ≤ first.val + 7 by omega]
    rw [r_post, e]
    simp only [tab, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (show _ < 8 from r.property ▸ j_post),
      Nat.min_eq_right r_post1, Option.map_some, Option.getD_some]
    exact Basic.enc_output 32 _ _ _ tag

theorem absorb_digests_spec (hs : E.C.Shaped coms) (first : Nat) (count : Usize) (h8 : count.val ≤ 8)
    (ht : first + count.val ≤ E.tau) (s : shake.Shake 168#usize) (d : Std.Array (Bytes 32#usize) 8#usize)
    (hd : ∀ j (h : j < d.val.length), j < count.val → Enc d.val[j].val (digest (coms.getD (first + j) [])))
    (h0 : s.input = bitsL ((coms.take first).map digest)) :
    hash.commitment_loop0_loop0 ⟨0#usize, count⟩ s d ⦃ r => r.input = bitsL ((coms.take (first + count.val)).map digest) ⦄ := by
  unfold hash.commitment_loop0_loop0
  refine index_loop _ (fun k (r : shake.Shake 168#usize) => r.input = bitsL ((coms.take (first + k)).map digest))
    _ _ _ _ (by simp) h0 ?_ ?_
  · intro i it it' r hi e hr
    simp only [hash.commitment_loop0_loop0.body, e]; step*
    refine ⟨_, rfl, ?_⟩
    rw [← Nat.add_assoc, take_succ hs (by omega), List.map_append, bitsL, List.flatMap_append, ← bitsL, ← hr]
    simpa [*] using hd _ _ hi
  · intro it it' r e hr
    simpa only [hash.commitment_loop0_loop0.body, e, bind_tc_ok, spec_ok] using ⟨_, rfl, hr⟩

theorem absorb_all_spec (hs : E.C.Shaped coms) (hb : bits b.val = coms.flatMap bitsL) (s : shake.Shake 168#usize)
    (h0 : s.input = []) : hash.commitment_loop0 E.p b s 0#usize ⦃ r => r.input = bitsL (coms.map digest) ⦄ := by
  have := E.sizes; have := E.p_tau; have : E.P.tau1 < E.tau := Params.tau1_lt E.ok
  unfold hash.commitment_loop0
  refine loop.spec_decr_nat (fun x => E.tau - x.2.val)
    (fun x => x.2.val ≤ E.tau ∧ x.1.input = bitsL ((coms.take x.2.val).map digest)) _ _ _ ?_ ⟨by simp, h0⟩
  rintro ⟨s, first⟩ ⟨h1, h2⟩
  dsimp only at h1 h2
  simp only [hash.commitment_loop0.body]
  step*
  · have := hash_vectors_spec hs hb first
    have := fun n h8 ht d hd => absorb_digests_spec hs first.val n h8 ht s d hd h2
    split <;> step* <;> exact ⟨by scalar_tac, first1_post ▸ sponge1_post, by scalar_tac⟩
  · rw [h2, List.take_of_length_le (by rw [hs.1]; scalar_tac)]

end Hash
end FaestRefine
