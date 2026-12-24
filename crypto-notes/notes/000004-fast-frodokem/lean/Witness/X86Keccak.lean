import Proof.Standards.Keccak
import Proof.Model.X86Statements

/-! # The x86-64 statements on Keccak permutations, at a known answer -/

namespace FrodoAsm.Witness.X86Keccak

open FrodoAsm.X86 FrodoAsm.Keccak FrodoAsm.Frodo

/-- The table, which a test of `code/src/keccak/x86_64.rs` compares with the crate's. -/
theorem keccak_pair_counts_table : keccak_pair_counts =
    [28, 28, 1, 1, 36, 36, 63, 63, 20, 20, 6, 6, 44, 44, 58, 58, 3, 3, 25, 25, 61, 61, 39, 39, 45,
      45, 8, 8, 19, 19, 56, 56, 61, 61, 18, 18, 3, 3, 46, 46, 27, 27, 62, 62, 37, 37, 2, 2, 36, 36,
      55, 55, 28, 28, 9, 9, 10, 10, 39, 39, 54, 54, 25, 25, 15, 15, 41, 41, 49, 49, 23, 23, 56, 56,
      2, 2, 8, 8, 62, 62] := by
  decide +kernel

/-- `permuted` on 50 words is the two equations of `kernel_permute_pair`. -/
theorem permuted_pair (A B : List (BitVec 64)) (h : A.length = 50) : permuted A B ↔
    B.length = 50 ∧ group B 0 = keccak_f (group A 0) ∧ group B 1 = keccak_f (group A 1) := by
  simp only [permuted, h, Nat.reduceDiv, Nat.forall_lt_succ_right, Nat.not_lt_zero, false_imp_iff,
    implies_true, true_and]

/-- The permutation of the zero state, from the Keccak team's intermediate values. -/
def permuted_zero : List (BitVec 64) :=
  [0xF1258F7940E1DDE7, 0x84D5CCF933C0478A, 0xD598261EA65AA9EE, 0xBD1547306F80494D,
    0x8B284E056253D057, 0xFF97A42D7F8E6FD4, 0x90FEE5A0A44647C4, 0x8C5BDA0CD6192E76,
    0xAD30A6F71B19059C, 0x30935AB7D08FFC64, 0xEB5AA93F2317D635, 0xA9A6E6260D712103,
    0x81A57C16DBCF555F, 0x43B831CD0347C826, 0x01F22F1A11A5569F, 0x05E5635A21D9AE61,
    0x64BEFEF28CC970F2, 0x613670957BC46611, 0xB87C5A554FD00ECB, 0x8C3EE88A1CCF32C8,
    0x940C7922AE3A2614, 0x1841F924A2C509E4, 0x16F53526E70465C2, 0x75F644E97F30A13B,
    0xEAF1FF7B5CECA249]

/-- The statement for one state gives that answer. -/
theorem of_keccak_correct_zero (mc : List (BitVec 8)) (h : keccak_correct mc) (a rc sp ra : BitVec 64) (pc : Nat)
    (hs : separate pc mc.length sp [(rc, 192)] [(a, 200), (sp - 256#64, 256)]) :
    call_correct mc pc sp ra [a, rc] [(a, 200), (sp - 256#64, 256)]
      (fun m => memory_words a 25 m = .replicate 25 0 ∧ memory_words rc 24 m = round_constants)
      (fun _ m => memory_words a 25 m = permuted_zero) :=
  (by rw [keccak_f_eq]; decide +kernel : keccak_f (.replicate 25 0) = permuted_zero) ▸ h a rc _ pc sp ra hs

/-- The statement for two states gives it for the second, beside a first that is not zero. -/
theorem of_keccak_pair_correct_zero (mc : List (BitVec 8)) (h : keccak_pair_correct mc)
    (a rc t sp ra : BitVec 64) (pc : Nat)
    (hs : separate pc mc.length sp [(rc, 192), (t, 640)] [(a, 400), (sp - 832#64, 832)]) :
    call_correct mc pc sp ra [a, rc, t] [(a, 400), (sp - 832#64, 832)]
      (fun m => memory_words a 50 m = permuted_zero ++ .replicate 25 0 ∧
        memory_words rc 24 m = round_constants ∧ memory_words t 80 m = keccak_pair_counts)
      (fun _ m => (memory_words a 50 m).length = 50 ∧
        group (memory_words a 50 m) 0 = keccak_f permuted_zero ∧
        group (memory_words a 50 m) 1 = permuted_zero) := by
  have := h a rc t (permuted_zero ++ .replicate 25 0) pc sp ra hs
  simp only [permuted_pair (permuted_zero ++ .replicate 25 0) _ (by decide +kernel),
    (by decide +kernel : group (permuted_zero ++ .replicate 25 0) 0 = permuted_zero),
    (by rw [keccak_f_eq]; decide +kernel : keccak_f (group (permuted_zero ++ .replicate 25 0) 1) = permuted_zero)]
    at this
  exact this

end FrodoAsm.Witness.X86Keccak
