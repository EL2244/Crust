import Sylvanite.Spec.Lemmas.Math.Nizk.ClientNum
import Sylvanite.Proof.Math.Nizk.Client
import Sylvanite.Proof.Math.Nizk.NumCheck
/-! The client proof's zero-knowledge error from integer conditions. -/
open ENNReal
namespace Sylvanite.Nizk.ClientCfg
open Client
variable {P : Params} {K : Type} [Field K] [Algebra (ZMod P.q) K] {c : ClientCfg P K}
  {H : Hashes P} {ψ a lam zk : ℕ}

variable [Fintype K]

theorem epsZk_le (h : NumA P.q c.bits c.logN ψ c.k c.nr c.l c.η c.g a lam c.e c.μ zk) (T : ℕ) :
    c.epsZk T ≤ ((2 : ℝ≥0∞) ^ zk)⁻¹ + (4 * T + 3 : ℕ) / 2 ^ num(digestBits) := by
  have h1 := h.zk_le c.basis
  have h2 := h.hidden_le
  have h3 := h.fresh_le
  unfold epsZk
  rw [add_assoc]
  refine add_le_add (le_trans ?_ h1) ?_
  · gcongr; omega
  · calc _ ≤ ((T + 1 : ℕ) : ℝ≥0∞) * ((2 ^ num(digestBits))⁻¹ + (2 ^ num(digestBits))⁻¹) + (T + T + 1 : ℕ) * (2 ^ num(digestBits))⁻¹ := by
          gcongr
      _ = _ := by
        rw [div_eq_mul_inv]
        generalize ((2 : ℝ≥0∞) ^ num(digestBits))⁻¹ = u
        push_cast; ring

theorem Ok.zk_num (ok : c.Ok)
    (h : NumA P.q c.bits c.logN ψ c.k c.nr c.l c.η c.g a lam c.e c.μ zk) :
    (ok.sim (H := H)).ZK (fun _ _ _ => True) c.cp
      fun T => ((2 : ℝ≥0∞) ^ zk)⁻¹ + (4 * T + 3 : ℕ) / 2 ^ num(digestBits) :=
  ⟨ok.zk.len, fun st K w y hw T L hL D hD => (ok.zk.close st K w y hw T L hL D hD).mono
    (epsZk_le h T)⟩

end Sylvanite.Nizk.ClientCfg
