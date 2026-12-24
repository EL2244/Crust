import Rust.Proof.Math.Rows
import Rust.Proof.Views

/-! The lemmas of the Verus module frodo::rows. -/

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace FrodoAsm.Verus.Kem

variable [Unspecified]

theorem lemma_shape (form : fastfrodo.kernels.frodo.Form) (n : Nat)
    (h1 : valid_n n) :
    (1 ≤ spec_blocks n ∧ spec_blocks n ≤ 16) ∧
    (2 * n ≤ 168 * spec_blocks n ∧ 168 * spec_blocks n ≤ spec_stride form n ∧ spec_stride form n ≤ 2752) ∧
    (isX86 form = true → 168 * spec_blocks n + 8 ≤ spec_stride form n) ∧
    spec_batch form * spec_stride form n ≤ (24 : Nat) * 2752 ∧
    n % 8 = 0 := by
  let b : Int := (spec_batch form : Int)
  let s : Int := (spec_stride form n : Int)
  have h2 : b * s ≤ (((24 : Nat) * 2752 : Nat) : Int) := by
    have h3 : 0 ≤ b ∧ b ≤ 24 := by cases form <;> simp only [b, spec_batch] <;> grind
    have h4 : 0 ≤ s ∧ s ≤ 2752 := by cases form <;> simp only [s, spec_stride, spec_blocks] <;> grind
    push_cast; nlinarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · grind [vd]
  · (simp only [vdef] at *; grind)
  · grind [vd]
  · grind
  · omega

theorem lemma_no_rows (rows : Seq u8) (stride : Nat) (seed : Seq u8) (first : Int) (blocks : Nat) :
    holds_rows rows stride seed first 0 blocks := by
  grind [holds_rows]

theorem lemma_fewer_rows (rows : Seq u8) (stride : Nat) (seed : Seq u8) (first : Int) (count fewer blocks : Nat)
    (h1 : holds_rows rows stride seed first count blocks)
    (h2 : fewer ≤ count) :
    holds_rows rows stride seed first fewer blocks := by
  grind [holds_rows]

theorem lemma_more_rows (before part after : Seq u8) (stride : Nat) (seed : Seq u8) (first : Int) (count lanes blocks : Nat)
    (h1 : holds_rows before stride seed first count blocks)
    (h2 : 168 * blocks ≤ stride)
    (h3 : Seq.len part = lanes * stride)
    (h4 : Seq.len after = Seq.len before)
    (h5 : count * stride + Seq.len part ≤ Seq.len after)
    (h6 : ∀ (t : Int), 0 ≤ t ∧ t < ((count * stride : Nat) : Int) → Seq.index after t = Seq.index before t)
    (h7 : ∀ (t : Int), 0 ≤ t ∧ t < (Seq.len part : Int) → Seq.index after (((count * stride : Nat) : Int) + t) = Seq.index part t)
    (h8 : ∀ (t : Int), ((count * stride + Seq.len part : Nat) : Int) ≤ t ∧ t < (Seq.len after : Int) → Seq.index after t = Seq.index before t)
    (h9 : ∀ (r : Int), 0 ≤ r ∧ r < (lanes : Int) → Seq.subrange part (r * (stride : Int)) (r * (stride : Int) + ((168 * blocks : Nat) : Int)) = shake128 (row_input seed (first + (count : Int) + r)) (168 * blocks)) :
    holds_rows after stride seed first (count + lanes) blocks := by
  let len : Nat := 168 * blocks
  let from_ : Int := ((count * stride : Nat) : Int)
  have h11 : ∀ (r : Int), 0 ≤ r ∧ r < ((count + lanes : Nat) : Int) → holds_at after (r * (stride : Int)) len (shake128 (row_input seed (first + r)) len) := by
    intro r h10
    by_cases h12 : r < (count : Int)
    · have h13 := lemma_rows_apart r ((count : Int) - r) (stride : Int) (by omega) (by omega) (by omega)
      have h14 := lemma_holds_kept before after from_ (from_ + (Seq.len part : Int)) (r * (stride : Int)) len (shake128 (row_input seed (first + r)) len) (by grind [holds_rows]) (by assumption) (by grind [holds_rows]) (by grind [holds_rows])
      assumption
    · let q : Int := r - (count : Int)
      have h15 := lemma_rows_apart (count : Int) q (stride : Int) (by omega) (by omega) (by omega)
      have h16 := lemma_rows_apart q ((lanes : Int) - q) (stride : Int) (by omega) (by omega) (by omega)
      have h17 := lemma_holds_in_part after from_ part (q * (stride : Int)) len (by omega) (by omega) (by grind [holds_rows]) (by omega) (by assumption)
      have h18 : row_input seed (first + (count : Int) + q) = row_input seed (first + r) := by grind [holds_rows]
      grind [holds_rows]
  assumption

theorem lemma_part (rows part : Seq u8) (stride : Nat) (seed : Seq u8) (first : Int) (count blocks n from_ k : Nat)
    (h1 : holds_rows rows stride seed first count blocks)
    (h2 : 2 * n ≤ 168 * blocks ∧ 168 * blocks ≤ stride)
    (h3 : from_ + k ≤ count)
    (h4 : Seq.len part = k * stride)
    (h5 : ∀ (t : Int), 0 ≤ t ∧ t < (Seq.len part : Int) → Seq.index part t = Seq.index rows (((from_ * stride : Nat) : Int) + t)) :
    agrees n (stored part stride) (shake_matrix seed n) (first + (from_ : Int)) k := by
  have h7 : ∀ (r j : Int), 0 ≤ r ∧ r < (k : Int) ∧ 0 ≤ j ∧ j < (n : Int) → (stored part stride) r j = (shake_matrix seed n) (first + (from_ : Int) + r) j := by
    intro r j h6
    let q : Int := (from_ : Int) + r
    have h8 := lemma_rows_apart (from_ : Int) r (stride : Int) (by omega) (by omega) (by omega)
    have h9 := lemma_rows_apart r ((k : Int) - r) (stride : Int) (by omega) (by omega) (by omega)
    have h10 : row_input seed (first + q) = row_input seed (first + (from_ : Int) + r) := by grind [holds_rows, agrees]
    have h11 := lemma_stored_entry rows (q * (stride : Int)) seed (first + q) (168 * blocks) n j (h1 q (by omega)) (by omega) (by omega)
    let at_ : Int := r * (stride : Int) + 2 * j
    have h12 : Seq.index part at_ = Seq.index rows (((from_ * stride : Nat) : Int) + at_) ∧ Seq.index part (at_ + 1) = Seq.index rows (((from_ * stride : Nat) : Int) + (at_ + 1)) := by grind [holds_rows, agrees]
    grind [vd, holds_rows, agrees]
  assumption

end FrodoAsm.Verus.Kem
