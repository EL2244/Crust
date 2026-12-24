import Rime.Mldsa87.Model.StampedRows
import Rime.Witness.Live.Check
import Rime.Witness.Live.Fine
open Common
namespace Rime.Mldsa87.Live
open Finset Shared.Games
open Rime.Live (timesL times_eq times_zero)
set_option maxRecDepth 100000
def fine : Out := fun i => .ofNat _ (if i.val < 8 then 77 * i.val + 13 else (i.val * i.val * 43 + 17 * i.val) % 193)
def fineBall : Challenge := fun k =>
  if Nat.testBit 3369170584352804166126077247911239686077532960143626710638507598629 k then
    (if Nat.testBit 2320984181241113209479744276092975123602732609782105419437119119617 k then -1 else 1) else 0
theorem fine_ball : sampleInBall fine = fineBall := by
  have : ∀ k : Fin 256, sampleInBall fine k = fineBall k := by decide +kernel
  exact funext this
theorem fine_weight : #{k | fineBall k ≠ 0} = 60 := by decide +kernel
theorem fine_energy : ((List.finRange 256).map fun m =>
    if 1 ≤ m.val ∧ m.val ≤ 127 then timesL fineBall (conj fineBall) m ^ 2 else 0).sum = 1309 := by decide +kernel
theorem fine_small : ∀ k, |fineBall k| ≤ 1 := by decide +kernel
theorem fine_admissible {filt : ℕ} (h : 1309 ≤ filt) : admissible filt (sampleInBall fine) = true := by
  have e : ∑ m : Fin 256 with 1 ≤ m.val ∧ m.val ≤ 127, times fineBall (conj fineBall) m ^ 2 ≤ filt := by
    rw [sum_filter, Fin.sum_univ_def, times_eq, fine_energy]; exact_mod_cast h
  simp only [fine_ball, admissible, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨fine_small, fine_weight⟩, e⟩
theorem check_zero (nb nom filt : ℕ) {XE : ℕ} (h : 0 < XE) : keyCheckOne nb nom XE filt 0 = true := by
  have p (n : ℕ) (l : Fin n) : part (0 : Vec n ℤ) l = 0 := rfl
  have g : (Vector.ofFn fun m : Fin 128 => gram 0 (m.castLE (by decide : 128 ≤ 256)) * (2 ^ 88 / nom) / 2 ^ 48) = .replicate 128 0 := by
    ext i hi; simp [gram, p, times_zero]
  simp only [keyCheckOne, g]
  simp
  omega
theorem scale_zero {n : ℕ} (c : Challenge) : scale c (0 : Vec n ℤ) = 0 := by funext i; simp [scale, ringMul]
theorem energy_zero (c : Challenge) : energy c 0 = 0 := by simp [energy, scale_zero]
theorem cross_zero (c : Challenge) : cross c 0 0 = 0 := by simp [cross, dot]
theorem accept_zero {Z L : ℕ} (h : ∀ j : Fin 64, L.testBit j → (0 : ℤ) < (powers Z 64 192).getD j 0) (D : ℕ) (c : Challenge) :
    accept Z D L c 0 0 0 = true := by
  have z : le (0 : B 8) = 0 := by simp [le]
  simp only [accept, energy_zero, cross_zero, mul_zero, zero_add, Int.toNat_natCast, Pi.zero_apply, z, Bool.or_eq_true,
    decide_eq_true_eq]
  exact .inr h
end Rime.Mldsa87.Live
