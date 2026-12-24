import Refine.SeedEngine.Statement.Dot
import Refine.SeedEngine.Proof.Terms.Products
import Refine.SeedEngine.Proof.Terms.Bits
/-! # Sides of bits as they are laid out -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Dots
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Refine.SeedEngine.Proof Finset
open seed_engine.program hiding Ring Unit
open Terms

/-- Bits in K by row, term, plane and lane. -/
abbrev Table := ℕ → ℕ → ℕ → ℕ → K
/-- The least power of two from n on. -/
def stride (n : ℕ) : ℕ := if n ≤ 1 then 1 else 2 ^ ((n - 1).log2 + 1)
/-- The words of a plane of a unit. -/
def width (d : Dot) : ℕ :=
  if 64 < d.outer.val then 4 * ((d.outer.val + 255) / 256) else (d.inner.val * stride d.outer.val + 63) / 64
/-- Short entries: each row is a unit, with its terms at a stride. -/
def ShortLaid (m count : ℕ) (d : Dot) (words : List U64) (T : Table) : Prop := words.length = count * m * width d ∧
  ∀ i < count, ∀ c < m, ∀ t < 64 * width d, bitK (bit words (64 * ((i * m + c) * width d) + t)) =
    if t / stride d.outer.val < d.inner.val ∧ t % stride d.outer.val < d.outer.val then
      T i (t / stride d.outer.val) c (t % stride d.outer.val) else 0
/-- Long entries: each entry that is read has a unit. -/
def LongLaid (m count : ℕ) (d : Dot) (words : List U64) (starts : List (Option Usize)) (T : Table) : Prop :=
  starts.length = count * d.inner.val ∧ ∃ u, words.length = u * m * width d ∧ ∀ i < count, ∀ b < d.inner.val,
    match starts[i * d.inner.val + b]! with
    | none => ∀ c < m, ∀ o < d.outer.val, T i b c o = 0
    | some x => ∃ k < u, x.val = k * (m * width d) ∧
      ∀ c < m, ∀ o < d.outer.val, bitK (bit words (64 * ((k * m + c) * width d) + o)) = T i b c o
/-- The bits of a side on planes of w words. -/
def sideBit (l : List U64) (w : ℕ) (v : View) (n : ℕ) : Table := fun i b c o =>
  (entryOf v (64 * w / n) i b).elim 0 fun e => bitK (bit l (64 * (c * w) + (e * n + o)))
/-- Plane a becomes the sum of the planes c with bit a + c of h set. -/
def turn (m : ℕ) (h : U32) (T : Table) : Table := fun i b a o => ∑ c ∈ range m, bitK (h.val.testBit (a + c)) * T i b c o
/-- Lane l of the sums of products of two tables. -/
def meets (m : ℕ) (d : Dot) (A B : Table) (l : ℕ) : K :=
  if l < d.rows.val * d.cols.val * d.outer.val then ∑ b ∈ range d.inner.val, ∑ a ∈ range m,
    A (l / d.outer.val / d.cols.val) b a (l % d.outer.val) * B (l / d.outer.val % d.cols.val) b a (l % d.outer.val) else 0

theorem stride_cases {n : ℕ} (h : n ≤ 64) : n ≤ stride n ∧ ∃ k ≤ 6, stride n = 2 ^ k := by
  interval_cases n <;> exact ⟨by decide, by first
    | exact ⟨0, by decide, by decide⟩ | exact ⟨1, by decide, by decide⟩ | exact ⟨2, by decide, by decide⟩ | exact ⟨3, by decide, by decide⟩
    | exact ⟨4, by decide, by decide⟩ | exact ⟨5, by decide, by decide⟩ | exact ⟨6, by decide, by decide⟩⟩
theorem stride_le {n : ℕ} (h : n ≤ 64) : 1 ≤ stride n ∧ stride n ≤ 64 := by
  obtain ⟨-, k, hk, e⟩ := stride_cases h
  rw [e]; exact ⟨Nat.one_le_two_pow, (Nat.pow_le_pow_right (by norm_num) hk).trans (by norm_num)⟩
theorem width_le {d : Dot} (hi : Size d.inner) (ho : Size d.outer) : 1 ≤ width d ∧ width d ≤ 2 ^ 20 := by
  obtain ⟨a, b⟩ := hi; obtain ⟨c, e⟩ := ho
  unfold width; split
  · omega
  · obtain ⟨s1, s2⟩ := stride_le (n := d.outer.val) (by omega)
    have := Nat.mul_le_mul a s1
    have := Nat.mul_le_mul b s2
    omega
theorem stride_spec (W : Words64) (n : Usize) (h : n.val ≤ 64) : core.num.Usize.next_power_of_two n ⦃ r => r.val = stride n.val ⦄ := by
  have big := umax W
  have := (stride_le h).2
  exact core.num.Usize.next_power_of_two_spec n (by unfold stride at this; omega)
theorem width_spec (W : Words64) (d : Dot) (hi : Size d.inner) (ho : Size d.outer) : terms.dot.width d ⦃ r => r.val = width d ⦄ := by
  have big := umax W
  obtain ⟨a, b⟩ := hi; obtain ⟨c, e⟩ := ho
  have s : terms.dot.SHORT.val = 64 := by simp [terms.dot.SHORT]
  unfold terms.dot.width width
  split
  · have : 64 < d.outer.val := by scalar_tac
    step as ⟨i, hi⟩
    step as ⟨j, hj⟩
    rw [if_pos this]; scalar_tac
  · have : ¬ 64 < d.outer.val := by scalar_tac
    refine spec_bind (stride_spec W _ (by omega)) fun i hi => ?_
    have := Nat.mul_le_mul b (stride_le (n := d.outer.val) (by omega)).2
    step as ⟨j, hj⟩
    step as ⟨k, hk⟩
    rw [if_neg ‹_›, ← hi, ← hj]; scalar_tac

end Refine.SeedEngine.Batch.Proof.Dots
