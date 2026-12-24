import Aggregate.Circuit.Proof.Chi.RingInst
import Aggregate.Circuit.Proof.Chi.Row
import Aggregate.Circuit.Statement.Bits
import Aggregate.Decoder.Proof.Search
import Aggregate.Outer.Proof.Verifier.Wit
import Aggregate.Outer.Statement.Streams
open Aggregate.Iop.Fields Aggregate.Iop.Keccak

open Classical Finset Aggregate.Iop.Decode

namespace Aggregate.Iop.KeyLists

open Aggregate.Iop.CoreWit

noncomputable def tableFor (ly : Layout) (st : List K) (y : ℕ) : K :=
  if y < 64 * 2 ^ ly.lu * (ly.nb + ly.na) then Wit.tableOf β ly Wit.honest y
  else if h : ∃ i < 2 ^ ly.sl, y = ly.phys (first ly + i) then st.getD h.choose 0 else 0

variable {p : Pin} {kd : Kind} {st : List K}

theorem tableFor_stmt (h : Room p kd) {i : ℕ} (hi : i < 2 ^ p.ly.sl) :
    tableFor p.ly st (p.ly.phys (first p.ly + i)) = st.getD i 0 := by
  have hx : ∃ j < 2 ^ p.ly.sl, p.ly.phys (first p.ly + i) = p.ly.phys (first p.ly + j) := ⟨i, hi, rfl⟩
  unfold tableFor
  rw [if_neg (not_lt.2 (le_phys _ (h.1.trans (Nat.le_add_right _ _)))), dif_pos hx,
    ← Nat.add_left_cancel (Front.phys_injective _ hx.choose_spec.2)]

theorem tableFor_zero (h : Room p kd) (ht : 2 ^ p.ly.sl ≤ p.ly.top) {y : ℕ} (hy : p.ly.top ≤ y) :
    tableFor p.ly st y = 0 := by
  unfold tableFor
  rw [if_neg (by have := h.1; have := h.2.1; omega), dif_neg]
  rintro ⟨i, hi, rfl⟩
  have h1 : first p.ly + i < 64 * 2 ^ p.ly.lu * (p.ly.top / (64 * 2 ^ p.ly.lu)) := by
    rw [← h.2.2.1]; unfold first; omega
  have h2 := phys_lt_mul _ h1
  rw [← h.2.2.1] at h2
  omega

theorem tableFor_witness (h : Room p kd) (ht : 2 ^ p.ly.sl ≤ p.ly.top) (gm : ℕ)
    (h0 : st.getD 0 0 = 1) : (p.sys gm (stack p.ly) st).Witness (tableFor p.ly st) := by
  have mw : ∀ j x, (p.sys gm (stack p.ly) st).MW (tableFor p.ly st) j x = Front.good j x := by
    intro j x
    show ∑ y ∈ range (2 ^ p.ly.mu), stack p.ly 0 j x y *
      algebraMap K E4 (tableFor p.ly st (p.ly.phys y)) = _
    rw [Finset.sum_eq_single (first p.ly)]
    · have := tableFor_stmt (st := st) h (Nat.two_pow_pos _)
      rw [Nat.add_zero, h0] at this
      simp [stack, this]
    · intro y _ hy; simp [stack, hy]
    · intro hn; exact absurd (Finset.mem_range.2 (h.2.1.trans_le h.2.2.2.1)) hn
  refine ⟨fun y hy => tableFor_zero h ht ?_, ⟨⟨fun x _ _ => ?_,
    fun xh _ => Finset.sum_congr rfl fun x _ => ?_⟩, fun x _ => ?_, fun i hi => tableFor_stmt h hi⟩,
    item5_congr (fun y hy => if_pos hy) (Wit.honest_item5 β p.ly)⟩
  · have hy : p.ly.top ≤ y := hy
    rw [h.2.2.1] at hy ⊢
    exact le_phys _ hy
  · simp [mw, Front.good]
  · simp [mw, Front.good]
  · simp [mw, Front.good]

theorem word_one : Fields.word ((1 : Word) : ℕ) = 1 := by
  rw [Fields.word, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    rw [if_neg]
    show ¬ Nat.testBit 1 (k + 1) = true
    simp [Nat.testBit_succ]
  · simp

end Aggregate.Iop.KeyLists
