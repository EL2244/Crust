import MoulinMajority.Witness.OnBytes.HandWalk
open Common.Hop
noncomputable section
namespace MoulinMajority.ByteMove.Wit
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority
open Common (Layer Game Nothing)
variable {G : Setup} {β γ : Type}

theorem hs_vwalk_bind (k : Kit G) (g : Tab k) {st st' st'' : GameState G × (Lows k).σ} {p : Prog (StepCall G ⊕ SecretCall G) (Beneath G) β}
    {K : β → Prog (StepCall G ⊕ SecretCall G) (Beneath G) γ} {b : β} {c : γ} (h : VWalk k g st p b st') (h' : VWalk k g st' (K b) c st'') :
    VWalk k g st (p >>= K) c st'' := by
  unfold VWalk at *
  erw [serve_bind_]
  erw [raise_bind, fixed_bind, PMF.mem_support_bind_iff]
  exact ⟨(b, st'), h, h'⟩

end MoulinMajority.ByteMove.Wit
