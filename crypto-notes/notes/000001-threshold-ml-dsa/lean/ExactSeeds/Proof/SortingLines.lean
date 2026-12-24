import ExactSeeds.Statement.Circuits
import ExactSeeds.Proof.Sorting
/-! # The flags and payloads of the rounding and of the nonce meet the premises of the sorting -/
namespace ExactSeeds.Proof
open Finset Common ExactSeeds.Sorter
open scoped BigOperators

theorem value_eq_spot (x : Row) : value x = Lines.spot x := by
  simp only [value, Lines.spot, Lines.num]; push_cast; simp only [mul_comm]
/-- The payload of the rounding fits the kind of a near value of the low part. -/
theorem fits_of_rounding {x : Lines.Mid} {z : Bit} {w : Fq} (h : x.Fits z w) (hw : kindW w ≠ .far) :
    Fits (x.pay z) (kindW w) :=
  have ⟨a, b, c⟩ := h.2.2 hw
  kinds.1 w _ hw ((value_eq_spot _).trans a) b c
/-- The payload of a kept place of the nonce fits the kind of a near value. -/
theorem fits_of_nonce {k h : ℕ} {s : Fq} {u : Row} (H : Lines.NonceFits k s h u) (hh : h ≠ 0)
    (hy : kindY (Lines.nonceOf k s) ≠ .far) : Fits (Lines.noncePay u) (kindY (Lines.nonceOf k s)) :=
  kinds.2 _ _ hy ((value_eq_spot _).trans ((H.2 hh).2.2.2.2.2.2 hy)) rfl
theorem mem_near_iff {n : ℕ} (l : Leak n) (i : Fin (n * 256)) : i ∈ near l ↔ (l i).1 ≠ .far := by simp [near]
/-- Both premises of the claims on slots, for the low part. -/
theorem premises_low {w : Vec 6 Fq} (e : Vec 6 ℤ) {x : ℕ → Lines.Mid} {z : Row}
    (h : ∀ i : Fin (6 * 256), (x i).Fits (z i) (w i)) :
    (∀ i : Fin (6 * 256), (x i).flag = 1 ↔ i ∈ near (leakW w e)) ∧
      ∀ i ∈ near (leakW w e), Fits ((x i).pay (z i)) (leakW w e i).1 := by
  have hk : ∀ i, (leakW w e i).1 = kindW (w i) := fun i => by simp only [leakW, leakAt]
  simp only [mem_near_iff, hk]
  exact ⟨fun i => (h i).2.1, fun i => fits_of_rounding (h i)⟩
/-- Both premises of the claims on slots, for a part of the nonce whose places were all kept. -/
theorem premises_nonce {n k : ℕ} {s : Vec n Fq} (e : Vec n ℤ) {h : ℕ → ℕ} {u : ℕ → Row}
    (H : ∀ i : Fin (n * 256), Lines.NonceFits k (s i) (h i) (u i) ∧ h i ≠ 0) :
    let l := leakY (fun i => Lines.nonceOf k (s i)) e
    (∀ i : Fin (n * 256), Lines.agree (u i) 9 19 = 1 ↔ i ∈ near l) ∧ ∀ i ∈ near l, Fits (Lines.noncePay (u i)) (l i).1 :=
  ⟨fun i => ((H i).1.2 (H i).2).2.2.2.2.2.1.trans (by simp [near, leakY, leakAt]),
    fun i hi => fits_of_nonce (H i).1 (H i).2 (mem_filter.1 hi).2⟩
end ExactSeeds.Proof
