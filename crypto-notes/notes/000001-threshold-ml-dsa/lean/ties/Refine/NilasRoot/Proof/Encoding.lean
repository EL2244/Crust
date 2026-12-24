import Refine.NilasRoot.Statement
import Refine.Nilas.Proof.Certificate
import Refine.Nilas.Proof.Bridge
/-! # Labels, keys and terms on bytes -/
namespace Refine.NilasRoot
open Aeneas Aeneas.Std Result Common Rust nilas nilas_root Refine.Nilas Finset
open _root_.NilasRoot (certContext)

theorem context_eq : bytes plain.CONTEXT.val = certContext := by
  unfold certContext plain.CONTEXT
  decide

theorem anchor_label : bytes x509.ANCHOR.val = label "nilas-root/anchor" := by
  unfold label x509.ANCHOR
  decide

/-- The fields of b bits of a number, put together again. -/
theorem sum_fields (b N n : ℕ) : ∑ i ∈ range n, N / 2 ^ (b * i) % 2 ^ b * 2 ^ (b * i) = N % 2 ^ (b * n) := by
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih => rw [sum_range_succ, ih, Nat.mul_succ, pow_add, Nat.mod_mul, Nat.mul_comm (2 ^ (b * n))]

/-- Each string of 1,952 bytes encodes the key that is read from it. -/
theorem encode_read (pk : Bytes) (h : pk.length = 1952) (A : Mat) :
    PK.encode ⟨fix 32 pk, A, fun i => .ofNat 1024 (field 10 (pk.drop 32) i)⟩ = pk := by
  have l : (pk.drop 32).length = 1920 := by rw [List.length_drop, h]
  have lt := number_lt (pk.drop 32)
  have e : bitPack 10 (fun i : Fin (6 * 256) => (Fin.ofNat 1024 (field 10 (pk.drop 32) i)).val) = pk.drop 32 := by
    have s : ∑ i : Fin (6 * 256), (Fin.ofNat 1024 (field 10 (pk.drop 32) i)).val * 2 ^ (10 * i.val) = number (pk.drop 32) := by
      rw [← Nat.mod_eq_of_lt lt, l, show 256 ^ 1920 = 2 ^ (10 * (6 * 256)) from (pow_mul 2 8 1920).symm,
        ← sum_fields, sum_range]
      exact sum_congr rfl fun i _ => congrArg (· * _) (Nat.mod_mod ..)
    rw [bitPack, s]
    conv_rhs => rw [← le_number (pk.drop 32), l]
    rfl
  rw [PK.encode_form, e, ← fix_of_take, ofFn_fix _ _ (by rw [List.length_take, h]; rfl), List.take_append_drop]

/-- The terms at place a of a string. -/
theorem termsOf_drop (c : Bytes) (a : ℕ) : termsOf (c.drop a) =
    if c.length < termsEnd c a then none else some (termsAt c a, termsEnd c a - a) := by
  have g : (c.drop a).getD 16 0 = c.getD (a + 16) 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD]
  unfold termsOf termsAt termsEnd
  rw [g, List.length_drop, List.drop_drop, List.drop_drop]
  split_ifs with h1 h2 h2
  · omega
  · rw [show a + 17 + (c.getD (a + 16) 0).val - (a + 17) = (c.getD (a + 16) 0).val by omega,
      show a + 17 + (c.getD (a + 16) 0).val - a = 17 + (c.getD (a + 16) 0).val by omega]
  · rfl
  · omega

/-- The terms at place a encode the bytes from a to their end. -/
theorem termsAt_bytes (c : Bytes) (a : ℕ) (h : termsEnd c a ≤ c.length) :
    (termsAt c a).bytes = (c.drop a).take (termsEnd c a - a) := by
  have h0 : a + 17 ≤ termsEnd c a := Nat.le_add_right _ _
  have n8 := le_number ((c.drop a).take 8)
  have n16 := le_number ((c.drop (a + 8)).take 8)
  rw [show ((c.drop a).take 8).length = 8 by simp; omega] at n8
  rw [show ((c.drop (a + 8)).take 8).length = 8 by simp; omega] at n16
  have e : termsEnd c a - (a + 17) = (c.getD (a + 16) 0).val := by unfold termsEnd; omega
  rw [show termsEnd c a - a = 17 + (c.getD (a + 16) 0).val by omega, take_terms _ _ (by simp; omega), termsAt,
    Nilas.Terms.bytes]
  dsimp only
  rw [n8, n16, e, List.drop_drop, List.drop_drop, List.length_take, List.length_drop, Nat.min_eq_left (by omega),
    Refine.Nilas.le_one]
  congr 3
  exact Fin.ext (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show a + 16 < c.length by omega)])

end Refine.NilasRoot
