import Aggregate.Circuit.Proof.Fidelity.Transcript
import Aggregate.Circuit.Proof.Fidelity.TranscriptRound

open Finset Classical

namespace Aggregate.Iop.Fidelity.Transcript

open Aggregate.Iop.Fields

theorem ext_bit {a b : K} (h : ∀ z, bit β a z = bit β b z) : a = b :=
  β.repr.injective (Finsupp.ext h)

theorem bit_add (a b : K) (z : Fin 64) : bit β (a + b) z = bit β a z + bit β b z := by simp [bit]

theorem word_xor (a b : ℕ) : word (a ^^^ b) = word a + word b :=
  ext_bit fun z => by
    rw [bit_add, bit_word, bit_word, bit_word, Nat.testBit_xor]
    cases a.testBit z <;> cases b.testBit z <;> simp [CharTwo.add_self_eq_zero]

theorem bit_band (a b : K) (z : Fin 64) : bit β (pinned.band a b) z = bit β a z * bit β b z := by
  show β.equivFun (β.equivFun.symm _) z = _
  rw [LinearEquiv.apply_symm_apply]

theorem words_read : WordStmt := by
  refine ⟨word_xor, fun tag x ht => ?_, fun g hg w hw => ?_, fun k => ?_⟩
  · rw [← word_xor]
    congr 1
    refine Nat.eq_of_testBit_eq fun i => ?_
    rw [Nat.testBit_xor, add_comm tag, mul_comm x, Nat.testBit_two_pow_mul_add _ ht, Nat.testBit_two_pow_mul]
    split_ifs with hi
    · simp [show ¬ 16 ≤ i by omega]
    · simp [show 16 ≤ i by omega, Nat.testBit_eq_false_of_lt (ht.trans_le
        (Nat.pow_le_pow_right two_pos (by omega : 16 ≤ i)))]
  · have e : passes g w ↔ w % 2 ^ g = 0 := by
      simp only [passes, Nat.mod_eq_of_lt hg, Nat.div_eq_of_lt hg, eighths, List.getD_cons_zero]
      exact ⟨fun h => h.1, fun h => ⟨h, Nat.mod_lt _ (by norm_num)⟩⟩
    rw [e]
    constructor
    · intro h
      refine Nat.eq_of_testBit_eq fun i => ?_
      rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
      by_cases hi : i < g
      · have := congrArg (bit β · ⟨i, by omega⟩) h
        simp only [bit_band, bit_word, Nat.testBit_two_pow_sub_one, hi] at this
        simpa [bit, hi] using this
      · simp [hi]
    · intro h
      refine ext_bit fun z => ?_
      have := congrArg (·.testBit z) h
      simp only [Nat.testBit_mod_two_pow, Nat.zero_testBit] at this
      rw [bit_band, bit_word, bit_word, Nat.testBit_two_pow_sub_one]
      by_cases hz : (z : ℕ) < g
      · simp [bit, show w.testBit z = false by simpa [hz] using this]
      · simp [bit, hz]
  · obtain ⟨w, hw, rfl⟩ := word_bijOn.surjOn (Set.mem_univ k)
    exact ⟨w, hw, rfl⟩

theorem fs_all : RowsStmt ∧ RoundStmt ∧ WordStmt := ⟨rows_force, rounds_chain, words_read⟩

end Aggregate.Iop.Fidelity.Transcript
