import Sylvanite.Spec.Suite
import Sylvanite.Proof.Math.Live.EndFinal
import Sylvanite.Proof.Math.Live.EndTheorems
/-! Liveness and correctness in the terms of Spec/Final. -/
open ENNReal
namespace Sylvanite.Suites
open Final Bridge Nizk
set_option maxRecDepth 8000

/-- **Correctness**, with a random oracle and `q` hash queries by `A`. -/
protected theorem _root_.Sylvanite.SuiteId.correctness (s : SuiteId) {A} {q T : ℕ} (hq : ∀ s' pk, (A s' pk).QBound q) (hT : q + 2 ^ 42 ≤ T) :
    (rom Final.Bytes (RB Final.Bytes Block)).run (Model.hon ((scheme s.setting.W (attempts s.setting.W) s.setting.Good s.setting.β).honest (Allowed s.P.nMain s.tagged) A)) false
      ≤ 1 / 2 ^ s.runBits + 1 / 2 ^ s.blindBits + (q + 128 : ℕ) * (2 ^ s.tagBits)⁻¹ + T ^ 2 / 2 ^ num(digestBits - 6) + 1 / 2 ^ 231 :=
  s.tagged_eq ▸ (honest_fails (Setting.uncut_of s.small) A).trans_le (s.honest (fun _ _ => hq ..) hT)

/-- **Blind returns** under every key that loads, with its proof or in short form. -/
protected theorem _root_.Sylvanite.SuiteId.liveness (s : SuiteId) {A} {q T : ℕ} (hq : A.QBound q) (hT : q + 2 ^ 40 ≤ T) :
    (rom Final.Bytes (RB Final.Bytes Block)).run (Model.hon ((scheme s.setting.W (attempts s.setting.W) s.setting.Good s.setting.β).blinds (Allowed s.P.nMain s.tagged) A)) false
      ≤ 1 / 2 ^ s.blindBits + (q + 2 ^ 12 + 128 : ℕ) * (2 ^ s.tagBits)⁻¹ + T ^ 2 / 2 ^ num(digestBits - 6) + 1 / 2 ^ 234 :=
  have h : 3 * (s.key.cv + 2) ≤ 2 ^ 12 := by cases s <;> decide +kernel
  have h' : q + 2 ^ 12 + 2 ^ 39 ≤ T := le_trans (by rw [add_assoc]; norm_num) hT
  s.tagged_eq ▸ blinds_le (T := s.setting) hq h fun _ hB => s.blinds' hB h'

end Sylvanite.Suites
