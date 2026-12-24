import MoulinCores.Main
import MoulinCores.Witness.Engine.First.Deployed

/-! # The bound for one deployment, on the row 13 of 25 -/
noncomputable section
namespace MoulinCores.Run.Rows
open Common Finset Function Classical SeedEngine SeedEngine.Setting MoulinCores.Witness Run.Witness
/-- The bound holds at the row for each corrupt set of at most 12 holders and each adversary in counts. -/
theorem feeds : let p := Tagged.row Tagged.chains.dev; let N : MoulinCores.Counts := ⟨2 ^ 67, 2 ^ 65⟩
    ∃ (F : Frame p) (D : F.Deployment), F.most = 128 ∧ F.tagged ∧ ∀ (C : Finset _), #C ≤ 12 → ∃ C' : Sets _ _, C ⊆ C'.1 ∧
    ∀ (P : _ → First.MailPlayer F C C' (Bytes × Sig)) (h h' h'' m b : ℕ) (a : ℝ), (∀ w, First.MailCalls (P w) h h' h'' m) → (∀ w, First.Names (P w) b) →
      let m' := F.perMove * m; let X := D.rules C C'
      First.onMessages (fun _ => univ) N Tagged.chains.draw X opened P ≤ F.error (Common.q ^ 11) h'' m b +
        joinedBound p N a ((h' + 4 * m') * bits 252) (endTerm C N (Wire.First.translate (fun _ => univ) C C'.1 N
          (Wire.First.moving roundings (feigning fun w => First.translate (fun _ => univ) N X (First.through X (P w))))) (h + 4 * m + 4 * m') m') := by
  intro p N
  obtain ⟨s, F, most, tg, pan, ok, dep⟩ := deployed_first
  obtain ⟨plan, hD⟩ := dep fun _ _ _ => none
  refine ⟨F, ⟨plan, fun _ _ _ => none⟩, most, tg, fun C hC => ?_⟩
  obtain ⟨w₁, w₂⟩ := (Main.deploys _ F _ _ hD).2 C hC
  exact ⟨⟨_, w₂⟩, w₁, fun P h h' h'' m b a c n => Main.deployedFirst _ F _ _ _ _ _ _ a hD tg pan s ok C ⟨_, w₂⟩ hC rfl P h h' h'' m b c n⟩

end MoulinCores.Run.Rows
