import Nunatak.Engine.Statement.Real
/-! # The engine takes a batch and a dealing whatever ran before -/
noncomputable section
namespace Nunatak.Engine.Pins
open Classical Common Nunatak.Protocol
variable {F : Field₂} {M : EtaMac} {W : World} {Q σ : Type} {R : Q → Type} (h : Hook F M W Q R σ) (A : Mat) (c : Corruption)
  (piece : Party → ModPair) (z : RState F M) (s : σ)

/-- An honest first signer starts a batch on each well-formed plan whose old nonces it kept and has not dropped, beside all earlier runs. -/
theorem start_taken (plan : Plan) (hc : ¬ c.At plan.roles 1) (hp : plan.Ok)
    (ho : ∀ x ∈ plan.old, (∃ g, (plan.roles 1, x.1, x.2.val, plan.roles, g) ∈ z.kept) ∧ (plan.roles 1, x.1, x.2.val) ∉ z.dropped) :
    Leaves (·.1.isSome) (engine h A c piece (.inr (.start plan)) (z, s)) := by
  simp only [engine]
  rw [if_pos ⟨hc, hp, ho⟩]
  exact fun _ => rfl
/-- The answer of an honest dealer does not depend on what it dealt before. -/
theorem deal_again (rq : Request) (t₁ t₂) (hc : ¬ c.At rq.plan.roles 0) (hp : rq.plan.Ok) :
    engine h A c piece (.inr (.deal rq t₁ t₂)) (z, s) = (do
      let (sd, s) ← h.ora (.inr (.sid rq)) s
      let (seed, z, s) ← h.seedsZ c rq sd (z.named rq sd) s
      if t₁ = (seed 0 sd).requestTag 0 ∧ t₂ = (seed 1 sd).requestTag 1 then do
        let (out, s) ← h.run (dealer A rq sd (seed 0) (seed 1) (keyPieceAt piece rq.plan.roles 0) (keyPieceAt piece rq.plan.roles 1)) s
        pure (some out, ({ z with dealt := z.dealt ++ [(rq, sd, out)] }, s))
      else pure (none, (z, s))) := by
  simp only [engine]
  rw [if_pos ⟨hc, hp⟩]
end Nunatak.Engine.Pins
