import Common.Hops.Statement.ExpandA
import Refine.MoulinHelped.Core.Proof.Stream.Xof
open Common Common.ExpandA
/-! # Rejection sampling on the first 1,344 bytes of a stream -/
namespace Refine.Helped.Fips
open Rust moulin_core
open Shared.Games
open Common.ExpandA (rej taken triple)

def word (t : Xof) (j : ℕ) : ℕ := Xof.lead (t.past (3 * j)) 3 % 2 ^ 23
variable {t : Xof} {x : ExpandA.Stream}
theorem triple_eq (h : ∀ i : Fin 1344, t i = x i) (j : Fin 448) : triple x j = word t j := by
  have b (e : Fin 3) : ExpandA.byte x j e = (t (3 * j + e)).val := by rw [ExpandA.byte, ← h]
  have := (t (3 * j + 0)).isLt; have := (t (3 * j + 1)).isLt; have := (t (3 * j + 2)).isLt
  simp only [triple, word, Xof.lead, Xof.past, Finset.sum_range_succ, Finset.sum_range_zero, b, Fin.val_zero, Fin.val_one,
    Fin.val_two]
  omega
def keptAt (x : ExpandA.Stream) (k : ℕ) : ℕ := ((taken x).getD k 0).val
def readFrom (x : ExpandA.Stream) : ℕ → ℕ | 0 => 0 | k + 1 => keptAt x k + 1
theorem taken_lt {i k : ℕ} (h : i < k) (hk : k < (taken x).length) : (taken x)[i] < (taken x)[k] :=
  List.pairwise_iff_getElem.1 ((List.pairwise_lt_finRange 448).filter _) i k _ hk h
/-- Where value k is read, and that all candidates between two kept ones are refused. -/
theorem kept_first (h : ∀ i : Fin 1344, t i = x i) (full : 256 ≤ (taken x).length) (k : Fin 256) :
    readFrom x k ≤ keptAt x k ∧ keptAt x k < 448 ∧ word t (keptAt x k) < q ∧ rej x k = word t (keptAt x k) ∧
      ∀ j, readFrom x k ≤ j → j < keptAt x k → q ≤ word t j := by
  have hk : k.val < (taken x).length := k.isLt.trans_le full
  have e (i : ℕ) (hi : i < (taken x).length) : keptAt x i = (taken x)[i] := by rw [keptAt, List.getD_eq_getElem _ _ hi]
  have low := (List.mem_filter.1 (List.getElem_mem hk)).2
  rw [e _ hk, ← triple_eq h]
  refine ⟨?_, Fin.isLt _, by simpa using low, by rw [rej_form, List.getElem?_eq_getElem hk]; rfl, fun j lo hi => ?_⟩
  · obtain ⟨_ | k, _⟩ := k
    · exact Nat.zero_le _
    · rw [readFrom, e _ (by omega)]; exact taken_lt (Nat.lt_succ_self k) hk
  · by_contra c
    have hj : j < 448 := hi.trans (Fin.isLt _)
    have mem : (⟨j, hj⟩ : Fin 448) ∈ taken x :=
      List.mem_filter.2 ⟨List.mem_finRange _, by rw [triple_eq h]; simpa using c⟩
    obtain ⟨i, li, ei⟩ := List.getElem_of_mem mem
    have ej : ((taken x)[i]).val = j := congrArg Fin.val ei
    have ik : i < k := by
      by_contra g
      rcases (not_lt.1 g).eq_or_lt with g | g
      · simp only [g] at hi; omega
      · have := taken_lt g li; rw [Fin.lt_def] at this; omega
    obtain ⟨_ | k, _⟩ := k
    · exact Nat.not_lt_zero _ ik
    · rw [readFrom, e _ (by omega)] at lo
      rcases Nat.lt_succ_iff_lt_or_eq.1 ik with g | rfl
      · have := taken_lt (x := x) g (by dsimp only at hk; omega); rw [Fin.lt_def] at this; omega
      · omega
end Refine.Helped.Fips
