import Rust.Proof.Math.Division

/-! The lemmas of the Verus module sha3::spec. -/

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace FrodoAsm.Verus.Kem

variable [Unspecified]

theorem lemma_iter_p_step (s : Seq u64) (k : Nat) :
    iter_p (keccak_p s) k = keccak_p (iter_p s k) ∧
    iter_p s (k + 1) = keccak_p (iter_p s k) := by
  by_cases h1 : k > 0
  · have h2 := lemma_iter_p_step s (asNat ((k : Int) - 1))
    refine ⟨?_, ?_⟩
    · grind [vd, vr]
    · grind [vd, vr]
  · refine ⟨?_, ?_⟩
    · grind [vd, vr]
    · grind [vd, vr]
termination_by k
decreasing_by all_goals vdec

theorem lemma_mod_range (n r : Int)
    (h1 : 0 ≤ n)
    (h2 : 0 < r) :
    (0 ≤ mod n r ∧ mod n r < r) ∧
    mod n r ≤ n ∧
    mod (n - mod n r) r = 0 ∧
    (n < r → mod n r = n) := by
  have h3 := Div.mod_range n r (by assumption)
  have h4 := Div.mod_le ((asNat n : Nat) : Int) ((asNat r : Nat) : Int) (by omega) (by grind)
  have h5 := Div.mul_div_add_mod n r (by omega)
  have h6 : n - mod n r = div n r * r := by grind
  have h7 := Div.mul_mod_left (div n r) r (by assumption)
  by_cases h8 : n < r
  · have h9 := Div.mod_eq_of_lt ((asNat n : Nat) : Int) ((asNat r : Nat) : Int) (by omega) (by exact_mod_cast (by grind : (asNat n) < (asNat r)))
    refine ⟨?_, ?_, ?_, ?_⟩
    · assumption
    · grind
    · grind
    · grind
  · refine ⟨?_, ?_, ?_, ?_⟩
    · assumption
    · omega
    · grind
    · omega

theorem lemma_mod_whole (n r : Int)
    (h1 : 0 < r) :
    (mod n r = 0 → mod (n + r) r = 0 ∧ mod (n - r) r = 0) ∧
    (mod n r = r - 1 → mod (n + 1) r = 0) := by
  have h2 := Div.add_mod_left n r (by assumption)
  have h3 := Div.sub_mod_right n r (by assumption)
  by_cases h4 : mod n r = r - 1
  · have h5 := Div.mul_div_add_mod n r (by omega)
    have h6 := Int.mul_comm r (div n r)
    have h7 := Div.mul_mod_left (div n r) r (by assumption)
    have h8 := Div.add_mod_left (n - (r - 1)) r (by assumption)
    refine ⟨?_, ?_⟩
    · grind
    · grind
  · refine ⟨?_, ?_⟩
    · grind
    · omega

theorem lemma_absorb_blocks_append (s : Seq u64) (a b : Seq u8) (r : Nat)
    (h1 : r > 0)
    (h2 : mod (Seq.len a : Int) (r : Int) = 0) :
    absorb_blocks s (Seq.add a b) r = absorb_blocks (absorb_blocks s a r) b r := by
  by_cases h3 : Seq.len a = 0
  · have h4 : Seq.add a b = b := by (apply Seq.ext <;> grind [vd])
    grind [vd, vr]
  · have h5 : Seq.len a ≥ r := by
      have h6 : Seq.len a > 0 := by omega
      have h7 : mod (Seq.len a : Int) (r : Int) = 0 := by assumption
      have h8 : r > 0 := by assumption
      by_contra hlt
      rw [mod_ne (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at h7
      omega
    have h9 : Seq.take (Seq.add a b) (r : Int) = Seq.take a (r : Int) := by (apply Seq.ext <;> grind [vd])
    have h10 : Seq.skip (Seq.add a b) (r : Int) = Seq.add (Seq.skip a (r : Int)) b := by (apply Seq.ext <;> grind [vd])
    have h11 := lemma_mod_whole (Seq.len a : Int) (r : Int) (by omega)
    have h12 : (Seq.len (Seq.skip a (r : Int)) : Int) = (Seq.len a : Int) - (r : Int) := by grind
    let after_first : Seq u64 := keccak_p (xor_block s (Seq.take a (r : Int)))
    let rest : Seq u8 := Seq.skip a (r : Int)
    have h13 := lemma_absorb_blocks_append after_first rest b r (by assumption) (by grind)
    grind [vd, vr]
termination_by Seq.len a
decreasing_by all_goals vdec

theorem lemma_absorb_one_block (s : Seq u64) (block : Seq u8) (r : Nat)
    (h1 : r > 0)
    (h2 : Seq.len block = r) :
    absorb_blocks s block r = keccak_p (xor_block s block) := by
  have h3 : Seq.take block (r : Int) = block := by (apply Seq.ext <;> grind [vd, absorb_blocks])
  have h4 : Seq.len (Seq.skip block (r : Int)) < r := by grind [absorb_blocks]
  grind [absorb_blocks]

theorem lemma_squeeze_is_stream (s : Seq u64) (r n : Nat)
    (h1 : r > 0) :
    squeeze s r n = stream s r n := by
  let ri : Int := (r : Int)
  by_cases h2 : n ≤ r
  · have h4 : ∀ (t : Int), 0 ≤ t ∧ t < (n : Int) → Seq.index (stream s r n) t = state_byte s t := by
      intro t h3
      have h5 := Div.div_eq_zero_of_lt t ri (by omega) (by omega)
      have h6 := Div.mod_eq_of_lt ((asNat t : Nat) : Int) (r : Int) (by omega) (by exact_mod_cast (by grind : (asNat t) < r))
      have h7 : iter_p s 0 = s := by grind [vd, vr]
      grind [vd]
    have h8 : squeeze s r n = stream s r n := by (apply Seq.ext <;> grind (splits := 30) (ematch := 10) (gen := 12) [vd, vr])
    assumption
  · have h9 := lemma_squeeze_is_stream (keccak_p s) r (asNat ((n : Int) - (r : Int))) (by assumption)
    have h11 : ∀ (t : Int), 0 ≤ t ∧ t < (n : Int) → Seq.index (stream s r n) t = Seq.index (squeeze s r n) t := by
      intro t h10
      by_cases h12 : t < ri
      · have h13 := Div.div_eq_zero_of_lt t ri (by omega) (by omega)
        have h14 := Div.mod_eq_of_lt ((asNat t : Nat) : Int) (r : Int) (by omega) (by exact_mod_cast (by grind : (asNat t) < r))
        have h15 : iter_p s 0 = s := by grind [vd, vr]
        grind [vd, vr]
      · let u : Int := t - ri
        have h16 : ri + u = t := by omega
        have h17 := Div.add_div_left u ri (by omega)
        have h18 := Div.add_mod_left u ri (by omega)
        have h19 := Div.div_nonneg u ri (by omega) (by omega)
        have h20 : div u ri = div t ri - 1 ∧ mod u ri = mod t ri ∧ div t ri ≥ 1 := by grind
        have h21 := lemma_iter_p_step s (asNat (div u ri))
        have h22 : stream_byte (keccak_p s) r u = stream_byte s r t := by grind [vd]
        have h23 : Seq.index (squeeze s r n) t = Seq.index (stream (keccak_p s) r (asNat ((n : Int) - (r : Int)))) u := by grind [vd, vr]
        grind [vd]
    have h24 : squeeze s r n = stream s r n := by
      have hl : Seq.len (squeeze s r n) = n := by
        rw [squeeze, ite_eq_right (by omega), h9]; grind [vd]
      exact Seq.ext (by rw [hl, stream, Seq.len_new]) fun i h0 hi => (h11 i ⟨h0, by omega⟩).symm
    assumption
termination_by n
decreasing_by all_goals vdec

theorem lemma_lane_bytes (s : Seq u64) (j k : Int)
    (h1 : 0 ≤ j)
    (h2 : j % 8 = 0)
    (h3 : 0 ≤ k ∧ k < 8)
    (h4 : j / 8 < (Seq.len s : Int)) :
    state_byte s (j + k) = asU 8 ((Seq.index s (j / 8) >>> (asU 64 (8 * k)).toNat &&& 0xff#64).toNat : Int) := by
  have h5 : ((j + k) / 8 = j / 8 ∧ (j + k) % 8 = k) := by
    have h6 : j % 8 = 0 := by assumption
    have h7 : 0 ≤ k ∧ k < 8 := by assumption
    have h8 : 0 ≤ j := by assumption
    omega
  grind [vd]

end FrodoAsm.Verus.Kem
