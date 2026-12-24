import MoulinTracked.Proof.Lines35.LibNamesTabB
import MoulinTracked.Proof.Lines35.MixT1
import MoulinTracked.Proof.Lines35.MixT2

open Finset
open scoped Nat

namespace MoulinTracked.Proof.Lines35.Mix

open MoulinTracked.Proof.Signs35.Names.Tab (mu dq)

set_option maxRecDepth 100000

def CoefQ (T : Tab) (i : ℕ) : Prop := ∀ t < 27, okK i t = true → (i + t) / 2 ≤ T.Lm → ∀ k < 53 - i - t,
  mu i t k * (6422 / 65) ^ i * at1 T.psi k ^ 2 ≤ k ! * (((i + t - 1)‼ : ℕ) * (((T.en i t).getD k 0 : ℕ) / 2 ^ 200)) ^ 2

instance (T : Tab) (i : ℕ) : Decidable (CoefQ T i) := by unfold CoefQ; infer_instance

def DressQ (T : Tab) : Prop := ∀ k < 53, 1 ≤ k → dq k * at1 T.psi k ^ 2 ≤ k ! * ((((ex T.d).getD k 0 : ℕ) : ℚ) / 2 ^ 200) ^ 2

instance (T : Tab) : Decidable (DressQ T) := by unfold DressQ; infer_instance

lemma coef1 : ∀ i < 5, CoefQ T1 i := by decide +kernel
lemma coef2 : ∀ i < 5, CoefQ T2 i := by decide +kernel
lemma dress1 : DressQ T1 := by decide +kernel
lemma dress2 : DressQ T2 := by decide +kernel
lemma psi_one : ∀ k < 53, at1 T1.psi k = 1 := by decide +kernel

end MoulinTracked.Proof.Lines35.Mix
