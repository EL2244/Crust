import QuantumRewinding.HonestInstance
import QuantumRewinding.ClassicalQueries
/-! Classical queries joined to the main theorem. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset
noncomputable section
namespace QuantumRewinding

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

namespace Par
variable {M : Data} {𝒜 : Adv M.A M.Pt M.Val} {q qc : ℕ}
/-- The parameters P with the frames for classical queries. -/
def onF (P : Par M) (L : Flags 𝒜 q qc) (hr : 0 < M.rb) : Par M :=
  { T := Option (Fin q × Bool), f := L.frames hr, ψ := P.ψ, τ0 := P.τ0, εh := P.εh, sT := P.sT, sR := P.sR, μT := P.μT,
    μR := P.μR, nT := P.nT, nR := P.nR, n := P.n, C := P.C }
theorem Hyp.onF {P : Par M} (hP : P.Hyp) (L : Flags 𝒜 q qc) (hr : 0 < M.rb) : (P.onF L hr).Hyp :=
  ⟨L.frames_diag hr, hP.char, hP.τ0, hP.sT, hP.sR, hP.εh0, hP.εh, hP.testT, hP.testR, hP.srch⟩
theorem forks_onF {P : Par M} (h : M.Hyp) (L : Flags 𝒜 q qc) (hr : 0 < M.rb) (hτ : 0 < P.τ0) (s : (P.onF L hr).Sites) :
    (P.onF L hr).Forks 𝒜.φ (Lam q (qc + M.rb) ^ 2) :=
  forks_of h s _ fun pt s a acc shows b c => L.forks hr hτ M.ok h.ok_ne pt s a acc shows b c
end Par

end QuantumRewinding
