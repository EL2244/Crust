import MoulinTracked.Proof.Lines35.FixB
import MoulinTracked.Proof.Lines35.FixC
import MoulinTracked.Proof.Lines35.FixD

open Finset
open scoped BigOperators Nat

namespace MoulinTracked.Proof.Signs35.Names.Tab

open MoulinTracked.Proof.Signs MoulinTracked.Proof.Signs35 MoulinTracked.Proof.Signs35.Names

set_option maxRecDepth 100000

lemma c_z : ∀ h < 27, 0 < zq (2 * h) := by decide +kernel
lemma c_dom' : ∀ h < 27, ∀ i < 5, ∀ j < 27, ((i + j) % 2 = 0 ∧ 0 < i + j ∧ 2 * j + i < 2 * h) →
    ∑ k ∈ range (2 * h - (i + j)), mu i j k * zq (2 * h) ^ k ≤ Hq (2 * h) i j := fun h hh => by
  have : DP h := by
    interval_cases h
    exacts [dp0, dp1, dp2, dp3, dp4, dp5, dp6, dp7, dp8, dp9, dp10, dp11, dp12, dp13, dp14, dp15, dp16, dp17, dp18, dp19, dp20, dp21, dp22, dp23, dp24, dp25, dp26]
  exact this
lemma c_dom (h : ℕ) (hh : h < 27) : 0 < zq (2 * h) ∧ ∀ i < 5, ∀ j < 27, (i + j) % 2 = 0 → 0 < i + j → 2 * j + i < 2 * h →
    ∑ k ∈ range (2 * h - (i + j)), mu i j k * zq (2 * h) ^ k ≤ Hq (2 * h) i j :=
  ⟨c_z h hh, fun i hi j hj a b c => c_dom' h hh i hi j hj ⟨a, b, c⟩⟩
lemma c_Z : ∀ h < 27, 1 ≤ Zq (2 * h) 0 ∧ ∀ L < 2 * h + 1, 1 ≤ L →
    ∑ l ∈ Icc 4 L, Rq (2 * h) l * Zq (2 * h) (L - l) ≤ 2 * L * Zq (2 * h) L := fun h hh => by
  have : ZP h := by
    interval_cases h
    exacts [zp0, zp1, zp2, zp3, zp4, zp5, zp6, zp7, zp8, zp9, zp10, zp11, zp12, zp13, zp14, zp15, zp16, zp17, zp18, zp19, zp20, zp21, zp22, zp23, zp24, zp25, zp26]
  exact this

end MoulinTracked.Proof.Signs35.Names.Tab
