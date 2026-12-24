import Moulin.Proof.Renyi.FlatBase

open Matrix Finset
open scoped Kronecker

namespace Moulin.Proof.Renyi.FlatM

def bitsAux (P : ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | k + 1, acc => bitsAux P k (2 * acc + if P k then 1 else 0)

def bitsOf (P : ℕ → Bool) (n : ℕ) : ℕ := bitsAux P n 0

lemma testBit_two_mul_add (a : ℕ) (b : Bool) (i : ℕ) :
    (2 * a + if b then 1 else 0).testBit i = if i = 0 then b else a.testBit (i - 1) := by
  cases i with
  | zero =>
    simp only [if_true, Nat.testBit_zero]
    cases b <;> simp <;> omega
  | succ i =>
    simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, Nat.testBit_succ]
    congr 1
    cases b <;> simp <;> omega

lemma testBit_bitsAux (P : ℕ → Bool) : ∀ (k acc c : ℕ),
    (bitsAux P k acc).testBit c = if c < k then P c else acc.testBit (c - k) := by
  intro k
  induction k with
  | zero => intro acc c; simp [bitsAux]
  | succ k ih =>
    intro acc c
    rw [bitsAux, ih, testBit_two_mul_add]
    by_cases h1 : c < k
    · simp [h1, show c < k + 1 by omega]
    · by_cases h2 : c = k
      · subst h2; simp
      · have h3 : ¬ c < k + 1 := by omega
        have h4 : c - k ≠ 0 := by omega
        simp only [h1, h3, h4, if_false, Nat.sub_sub]

lemma testBit_bitsOf (P : ℕ → Bool) {n c : ℕ} (hc : c < n) : (bitsOf P n).testBit c = P c := by
  rw [bitsOf, testBit_bitsAux]; simp [hc]

def rowsOf (n : ℕ) (f : ℕ → ℕ → ℤ) : List ℕ := (List.range n).map fun r => bitsOf (fun c => f r c == 1) n

def Pm (n : ℕ) (f : ℕ → ℕ → ℤ) : Matrix (Fin n) (Fin n) ℤ := fun r c => f r c

lemma pmOf_rowsOf {n : ℕ} {f : ℕ → ℕ → ℤ} (hpm : ∀ r < n, ∀ c < n, f r c = 1 ∨ f r c = -1) :
    pmOf n (rowsOf n f) = Pm n f := by
  ext r c
  have hr := r.isLt
  have hc := c.isLt
  have e : (rowsOf n f).getD r 0 = bitsOf (fun c => f r c == 1) n := by
    rw [rowsOf, List.getD_eq_getElem _ _ (by simpa using hr)]; simp
  simp only [pmOf, Pm, e, testBit_bitsOf _ hc]
  rcases hpm r hr c hc with h | h <;> simp [h]

theorem flat_Pm {n : ℕ} {f : ℕ → ℕ → ℤ} (h : hadChk n (rowsOf n f) = true)
    (hpm : ∀ r < n, ∀ c < n, f r c = 1 ∨ f r c = -1) :
    Flat ((√(n : ℝ))⁻¹ • (Pm n f).map (Int.cast : ℤ → ℝ)) := by
  rw [← pmOf_rowsOf hpm]; exact flat_of_chk h

def qrMask (q : ℕ) : ℕ := bitsOf (fun d => decide (∃ k, k < q ∧ k * k % q = d)) q

def chi (q d : ℕ) : ℤ := if d % q = 0 then 0 else if (qrMask q).testBit (d % q) then 1 else -1

def conf (q i j : ℕ) : ℤ := if i = j then 0 else if i = 0 ∨ j = 0 then 1 else chi q (i + q - j)

def p2 (q r c : ℕ) : ℤ :=
  conf q (r / 2) (c / 2) * (if r % 2 = 1 ∧ c % 2 = 1 then -1 else 1) +
    (if r / 2 = c / 2 then (if r % 2 = 0 ∧ c % 2 = 0 then 1 else -1) else 0)

def syl (k i j : ℕ) : ℤ := if pc (i &&& j) k % 2 = 0 then 1 else -1

theorem chk_p2_5 : hadChk 12 (rowsOf 12 (p2 5)) = true := by decide +kernel
theorem pm_p2_5 : ∀ r < 12, ∀ c < 12, p2 5 r c = 1 ∨ p2 5 r c = -1 := by decide +kernel
theorem chk_syl_5 : hadChk 32 (rowsOf 32 (syl 5)) = true := by decide +kernel
theorem pm_syl_5 : ∀ r < 32, ∀ c < 32, syl 5 r c = 1 ∨ syl 5 r c = -1 := by decide +kernel

end Moulin.Proof.Renyi.FlatM
