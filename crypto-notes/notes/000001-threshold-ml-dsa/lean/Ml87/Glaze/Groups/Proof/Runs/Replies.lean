import Ml87.Glaze.Groups.Proof.Honest.Correct
import Ml87.Glaze.Groups.Statement.Runs
-- A copy of `Ml87.Glaze.Joined.Proof.Runs.Replies` for keys on small groups.
/-! # The coordinator over the argument is correct for all replies -/
noncomputable section
namespace Glaze.Game.Joined.Run
open Common hiding Vec
open Common.Threshold Common.Threshold.Witness Common.KeyOnly Common.Subgaussian Function Classical JointTest Glaze.Game.Run Matrix
open Finset hiding image pi
variable {Γ : Setting} {σ : Type}

abbrev Table₄ (Γ : Setting) := (y : Bytes ⊕ (Ora Γ ⊕ Ora₂ Γ) ⊕ Ora₃ Γ) → Hashes₃ Γ y
/-- The parts of a table for the pool and for the argument. -/
def Table₄.two (G : Table₄ Γ) : (y : Bytes ⊕ Ora Γ ⊕ Ora₂ Γ) → Hashes₂ Γ y | .inl x => G (.inl x) | .inr z => G (.inr (.inl z))
def Table₄.three (G : Table₄ Γ) (z : Ora₃ Γ) : z.Ans := G (.inr (.inr z))
theorem valid_lead₃ {G : Table₄ Γ} {J : Job Γ} {pub last} {h : (x : Act (scheme₃ Γ (early Γ))) → σ → PMF (x.Ans × σ)} (oracle : ∀ y s, h (.oracle y) s = .pure (G y, s)) (s) :
    Valid (lower G.two) J pub (lawWith h (J.lead₃ last pub) s) := by
  rw [Valid, Job.lead₃, lawWith_map, lawWith_serve', PMF.map_comp]
  refine Cpl.map_left (valid_lead₂ (G := G.two) (h := under h opened) (fun y s => ?_) last _)
  rcases y with y | y <;> simp only [under, opened, lawWith_map, lawWith_call, oracle, PMF.pure_map] <;> rfl
theorem verify₃ (G : Table₄ Γ) (pub : Public × Pair) (msg s) :
    fixed G ((scheme₃ Γ (early Γ)).verify pub pub.1.pk msg s) = .pure (accAt (lower G.two).H pub.1.pk msg s) := (reads_fixed G).accepts (fun _ => rfl) ..
/-- The network returns no signature that the verifier refuses. -/
theorem correct₃ (Qa Qs C) (J : Job Γ) (last) : (model₃ Γ (early Γ) Qa Qs).adv (world₃ Γ).env C (returns J.M fun ok _ => ¬ ok) (J.network₃ last) = 0 :=
  (zero_of_fixed _ _ fun G => never_refused (g := lower (Table₄.two G)) G _ C _ _ _ (fun _ _ => verify₃ G ..) fun _ u => valid_lead₃ (carried_oracle G _ _ _) u).1
end Run
theorem anyReplies : AnyReplies := fun _ _ _ G _ _ _ s oracle _ hr x hx =>
  let ⟨_, ok⟩ := (Run.valid_lead₃ oracle s).support hr
  (Run.verify₃ G ..).trans (congrArg PMF.pure (eq_true (ok x hx)))

end Glaze.Game.Joined
