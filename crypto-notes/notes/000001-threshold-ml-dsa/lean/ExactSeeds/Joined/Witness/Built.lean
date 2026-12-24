import ExactSeeds.Joined.Witness.OnWritten
import ExactSeeds.Joined.Statement.WholeLong
import ExactSeeds.SlotBatch.Witness.JoinApprovers
import ExactSeeds.SlotBatch.Statement.WholeLong
import ExactSeeds.Shares.Witness.FurtherMacsRun
import ExactSeeds.SlotRuns.Witness.ControlsPlayBatch
import ExactSeeds.Robust.Witness.IdealAudits
/-! # Premises and data that other claims take, built -/
noncomputable section
namespace ExactSeeds.Joined.Witness.Built
open Classical Finset Common

/-- **The premise on starts is met** on set-ups that serve, by each forger at its counts of starts. -/
theorem starts_met {Γ : Profile} {G : Shares.Engine Γ} {S : Suite Γ G} {C} (h : ∀ A, (S.J A).Serves A C) {P : SeedEngine.Setup.Setting}
    {W : P.Wiring} (B : S.Attacker W) {s₀ s₁ : ℕ} (keys : B.Calls (Suite.Acts.mark fun | .inr (.start ..) => true | _ => false) s₀)
    (batches : B.Calls (Suite.Acts.mark (Suite.onKeys fun | .inr (.start ..) => true | _ => false)) s₁) : B.Starts s₀ s₁ 32 :=
  ⟨keys, batches, fun A => (h A).few⟩
open SlotBatch.Joined in
/-- The same on slots. -/
theorem starts_met_slots {Γ : Profile} {G : SlotRuns.Engine Γ} {S : SlotBatch.Joined.Suite Γ G} {C lever brief}
    (h : ∀ A, (S.J A).Met A C lever brief) {P : SeedEngine.Setup.Setting} {W : P.Wiring} (B : S.Attacker W) {s₀ s₁ : ℕ}
    (keys : B.Calls (SlotBatch.Joined.Suite.Acts.mark fun | .inr (.start ..) => true | _ => false) s₀)
    (batches : B.Calls (SlotBatch.Joined.Suite.Acts.mark (SlotBatch.Joined.Suite.onKeys fun | .inr (.start ..) => true | _ => false)) s₁) :
    B.Starts s₀ s₁ 36 :=
  ⟨keys, batches, fun A x y e => let ⟨_, _, _, _, _, _, _, _, all⟩ := (h A).table; (all x y e).2.le⟩
/-- **The data of three families of controls exist,** on each engine under their profiles, for each message and each plan of slots. -/
theorem data_met : (∀ σ (G : Shares.Engine (Shares.Witness.voted σ)) msg, ∃ x : Shares.Witness.Picks G noRule, x.msg = msg) ∧
    (∀ σ b (G : SlotRuns.Engine (SlotRuns.Witness.four σ b)) msg l, ∃ x : SlotRuns.Witness.Choices G noRule, x.msg = msg ∧ x.plan = l) ∧
    ∀ H σ a s, ∃ E : Robust.Witness.Audits.Scene, (E.H, E.σ, E.a, E.s) = (H, σ, a, s) :=
  ⟨fun _ _ msg => ⟨⟨Classical.arbitrary _, 0, 0, msg, (), fun _ _ => Classical.arbitrary _, fun _ _ _ _ => Classical.arbitrary _⟩, rfl⟩,
    fun _ _ _ msg l => ⟨⟨Classical.arbitrary _, 0, 0, msg, (), fun _ _ => Classical.arbitrary _, fun _ _ _ _ => Classical.arbitrary _, l⟩, rfl, rfl⟩,
    fun H σ a s => ⟨⟨H, σ, noRule, (), a, s⟩, rfl⟩⟩
end ExactSeeds.Joined.Witness.Built
