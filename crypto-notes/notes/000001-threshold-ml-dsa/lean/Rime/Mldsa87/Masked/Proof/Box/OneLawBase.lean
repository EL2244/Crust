import Rime.Mldsa87.Masked.Proof.Box.RenyiEach
import Rime.Mldsa87.Masked.Proof.Box.StartSpec
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Core
open Classical Function Shared.Games Common
open scoped ENNReal
theorem start_moment {a : ℝ} (ha : 1 < a) (G : Setting) (e e' : Bool) {c : ℝ≥0∞}
    (h : moment a (if e then G.dist.exact else G.dist.given)
      (if e' then G.dist.exact else G.dist.given) 1 ≤ c) :
    moment a (startLaw G e) (startLaw G e') 1 ≤ c := by
  unfold startLaw
  refine (moment_bind_le (d := c) ha (moment_one ha _) fun ⟨rho, A, g⟩ => ?_).trans_eq (one_mul c)
  refine (moment_bind_le (d := c) ha (moment_one ha (count G)) fun r => ?_).trans_eq (one_mul c)
  cases e <;> cases e' <;> exact (Moment.moment_map ha _ _ (fun s => (⟨rho, A, g, r, s⟩ : Start)) 1).trans h
end Rime.Mldsa87.MaskedForm.Core
