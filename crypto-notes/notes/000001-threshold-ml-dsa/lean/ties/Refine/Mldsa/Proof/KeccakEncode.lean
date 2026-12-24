import Refine.Mldsa.Abs
import Rust.Std.Spec
import Fips204.Proof.Keccak
/-! # The bytes of left_encode and bytepad -/
namespace Refine.Mldsa.Encode
open Aeneas Aeneas.Std Aeneas.Std.WP Result mldsa Fips204 Fips204.Keccak Rust

/-- n is the number of bytes of x, where zero has one byte. -/
def Width (x n : ℕ) : Prop := 1 ≤ n ∧ x < 256 ^ n ∧ (n = 1 ∨ 256 ^ (n - 1) ≤ x)

theorem digits_eq (n x : ℕ) (h : x < 256 ^ (n + 1)) (h' : 256 ^ n ≤ x) :
    Nat.digits 256 x = (List.range (n + 1)).map fun i => x / 256 ^ i % 256 := by
  induction n generalizing x with
  | zero => rw [Nat.digits_of_lt _ _ (by omega) (by omega)]; simp; omega
  | succ n ih =>
    have p : 0 < 256 ^ n := by positivity
    rw [pow_succ] at h h'
    rw [Nat.digits_def' (by omega) (by omega), ih (x / 256) (by omega) (by omega), List.range_succ_eq_map (n := n + 1)]
    simp [Function.comp_def, pow_succ', Nat.div_div_eq_div_mul]

theorem leftEncode_eq {x n : ℕ} (h : Width x n) :
    leftEncode x = Fin.ofNat 256 n :: (List.range n).map fun i => Fin.ofNat 256 (x / 256 ^ (n - 1 - i)) := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  by_cases h0 : x = 0
  · have : 0 < 256 ^ m := by positivity
    obtain rfl : m = 0 := by simp at h3; omega
    subst h0; rw [leftEncode]; decide
  · have h4 : 256 ^ m ≤ x := by
      rcases h3 with h3 | h3
      · obtain rfl : m = 0 := by omega
        omega
      · exact h3
    simp only [leftEncode, if_neg h0, digits_eq m x h2 h4, List.map_cons, List.length_reverse, List.length_map,
      List.length_range, List.cons.injEq, true_and]
    apply List.ext_getElem (by simp)
    intro i _ _
    simp [Fin.ext_iff]

theorem shift_eq (x k : ℕ) : x >>> (8 * k) = x / 256 ^ k := by
  rw [Nat.shiftRight_eq_div_pow, pow_mul]; norm_num

theorem width_loop (x : U64) : keccak.Xof.absorb_number_loop0 x 1#usize ⦃ n => n.val ≤ 8 ∧ Width x.val n.val ⦄ := by
  unfold keccak.Xof.absorb_number_loop0
  apply loop.spec_decr_nat (fun n => 8 - n.val) (fun n => 1 ≤ n.val ∧ n.val ≤ 8 ∧ (n.val = 1 ∨ 256 ^ (n.val - 1) ≤ x.val))
  · rintro n ⟨h1, h2, h3⟩
    unfold keccak.Xof.absorb_number_loop0.body
    have p : 0 < 256 ^ n.val := by positivity
    step*
    · have : i1.val ≠ 0 := by scalar_tac
      rw [i1_post, i_post, shift_eq, Ne, Nat.div_eq_zero_iff_lt p] at this
      exact ⟨by omega, by scalar_tac, .inr (by rw [n1_post, Nat.add_sub_cancel]; omega), by scalar_tac⟩
    · have : i1.val = 0 := by scalar_tac
      rw [i1_post, i_post, shift_eq, Nat.div_eq_zero_iff_lt p] at this
      exact ⟨h2, h1, this, h3⟩
    · exact ⟨h2, h1, by rw [show n.val = 8 by scalar_tac]; scalar_tac, h3⟩
  · simp

theorem fill (x : U64) (n : Usize) (a : Array U8 9#usize) (hn : n.val ≤ 8) :
    keccak.Xof.absorb_number_loop1 ⟨0#usize, n⟩ x n a ⦃ b => b.val[0]! = a.val[0]! ∧
      ∀ i < n.val, (b.val[i + 1]!).val = x.val / 256 ^ (n.val - 1 - i) % 256 ⦄ := by
  unfold keccak.Xof.absorb_number_loop1
  refine index_loop _ (fun k b => b.val[0]! = a.val[0]! ∧ ∀ i < k, (b.val[i + 1]!).val = x.val / 256 ^ (n.val - 1 - i) % 256)
    _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
  · rintro i it it' b hi e ⟨h1, h2⟩
    simp only [keccak.Xof.absorb_number_loop1.body, e, bind_tc_ok]
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    step as ⟨i6, e6⟩
    step as ⟨c, ec⟩
    have hb : b.val.length = 9 := by simp
    refine ⟨_, rfl, by rw [← h1, ec]; simp_lists, fun j hj => ?_⟩
    by_cases c : j = i.val
    · subst c
      rw [ec, ← e1, ← e2, ← shift_eq, ← e3, ← e4, show i.val + 1 = i5.val by omega]
      simp_lists
      simp [e6]
    · rw [← h2 j (by omega), ec]; simp_lists
  · rintro it it' b e h
    simp only [keccak.Xof.absorb_number_loop1.body, e, bind_tc_ok]
    exact ⟨_, rfl, h⟩

/-- absorb_number absorbs a slice that holds left_encode of the number. -/
theorem absorb_number_of (x : keccak.Xof) (a : U64) (P : keccak.Xof → Prop)
    (h : ∀ s : Slice U8, bytes s.val = leftEncode a.val → keccak.Xof.absorb x s ⦃ P ⦄) :
    keccak.Xof.absorb_number x a ⦃ P ⦄ := by
  unfold keccak.Xof.absorb_number
  step with width_loop as ⟨n, hn, hw⟩
  step as ⟨c, ec⟩
  step as ⟨b, eb⟩
  step with fill as ⟨b1, h0, h1⟩
  step as ⟨m, em⟩
  step as ⟨s, es, el⟩
  refine h s ?_
  have hl : b1.val.length = 9 := by simp
  have hs : s.val = b1.val.take (n.val + 1) := by rw [es, em]; simp [List.slice]
  rw [leftEncode_eq hw, hs]
  apply List.ext_getElem (by simp; omega)
  intro i hi _
  have hi' : i < n.val + 1 := by simp at hi; omega
  apply Fin.ext
  simp only [bytes, List.getElem_map, List.getElem_take, byte_val]
  rw [← getElem!_pos b1.val i (by omega)]
  rcases i with _ | i
  · rw [h0, eb, ec]; simp
  · rw [h1 i (by omega)]; simp

/-- After whole blocks, the width, Z and zeros to the end of the block are bytepad of Z. -/
theorem bytepad_eq (M Z : Bytes) (h : M.length % 136 = 0) :
    M ++ [1, 136] ++ Z ++ List.replicate ((136 - (M ++ [1, 136] ++ Z).length % 136) % 136) 0 = M ++ bytepad Z 136 := by
  simp only [bytepad, show leftEncode 136 = [1, 136] by rewrite [Fips204.Keccak.leftEncode_fun]; decide +kernel, List.append_assoc, List.length_append]
  congr 5; omega
theorem cshake_new : keccak.Xof.new 136#usize 24#usize 4#u8 ⦃ x => Took x 136 24 0x04 [] ⦄ := by
  simp only [keccak.Xof.new, spec_ok]
  exact ⟨⟨by decide, by decide, by decide⟩, le_rfl, by decide, rfl, rfl, rfl, rfl, by decide⟩
theorem bytepad_length (Z : Bytes) : (bytepad Z 136).length % 136 = 0 := by
  simp only [bytepad, List.length_append, List.length_replicate]; omega

end Refine.Mldsa.Encode
