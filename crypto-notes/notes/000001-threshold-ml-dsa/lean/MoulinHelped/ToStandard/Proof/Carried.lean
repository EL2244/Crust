import MoulinHelped.ToStandard.Statement
import MoulinHelped.Proof.Forms
import MoulinMajority.ToStandard.Proof.Power
import Common.Hops.Proof.RunCalls
/-! # The counts, and the bound carried on -/
noncomputable section
namespace MoulinHelped.ToStandard
open Common Finset Fips204 MoulinMajority

theorem shape_calls {G : Setup} {I' Q' β T : Type} {R' : Q' → Type} {L : Layer Unit (Move.Reply (G := G)) Win I' R' β} {o' F}
    {data : L.σ → T} {fits} (s : KeyOnly.Shape L o' F data fits) {A n M} (h : Classical G A n M) (i) :
    Law.Calls o' (F A i) (calls n M) := by
  rw [s.1 A]; exact Law.calls_mono (s.2.1.calls h.2.2.2.1 h.2.2.2.2 i) (by simp [calls])
theorem plain_calls (G A n M) (h : Classical G A n M) (κ k) : Law.Calls (fun _ => true) (forger G κ A k) (calls n M) :=
  shape_calls ((KeyOnly.shapes G κ).2.1 false).1 h k
theorem light_calls (G A n M) (h : Classical G A n M) (κ k) : Law.Calls (fun _ => true) (lightForger G κ A k) (calls n M) :=
  shape_calls (((LightSimulator.claims G h.1).2.2 κ).1 false).1.2 h k
theorem forgerCalls : ForgerCalls := And.intro plain_calls light_calls
theorem carried (join : FromKeyOnly) (F : (G : Setup) → ℕ → Adversary G Win → Ladder.KeyOnly .rom) {G A n M} (τ : Target)
    (h : forgery G A ≤ loss G (fun κ => World.rom.nma65 true (F G κ A) + fixedPoint n M) + collision n M)
    (c : ∀ κ k, Law.Calls (fun _ => true) (F G κ A k) (calls n M)) :
    forgery G A ≤ loss G (fun κ => τ.chance (F G κ A) + τ.loss (calls n M) + fixedPoint n M) + collision n M ∧
      ∀ κ, τ.Counts (F G κ A) (calls n M) :=
  ⟨h.trans (add_le_add (Forms.loss_mono (fun _ => add_nonneg ENNReal.toReal_nonneg (by unfold fixedPoint; positivity))
    fun κ => add_le_add (join τ _ _ (c κ)).1 le_rfl) le_rfl), fun κ => (join τ _ _ (c κ)).2⟩
theorem unforgeable (join : FromKeyOnly) : Unforgeable := And.intro
  (fun G A n M τ h => carried join forger τ (Forms.unforgeable G A n M h) (@plain_calls G A n M h))
  fun G A n M τ h => carried join lightForger τ (Forms.light.2.2.1 G A n M h) (@light_calls G A n M h)
theorem numbers (size : KeyOnlySize) {G A n M} {y : ℕ → ℝ} (τ : Target) (h : Classical G A n M) (hn : n ≤ 2 ^ 128) (hy : ∀ κ, 0 ≤ y κ)
    (u : forgery G A ≤ loss G (fun κ => y κ + τ.loss (calls n M) + fixedPoint n M) + collision n M) :
    forgery G A ≤ G.maxRuns / 2 ^ 329 + G.maxRuns / 2 ^ 169 + ∑ κ ∈ range G.maxKeys, 1.07 * y κ ^ (511 / 512 : ℝ) +
      G.maxKeys / 2 ^ 126 + 1 / 2 ^ 256 ∧ calls n M + 1 + 2 ^ 38 ≤ 2 ^ 128 + 2 ^ 103 := by
  have hM : M ≤ 2 ^ 90 := h.2.1.2.2.2
  obtain ⟨⟨a, b⟩, c⟩ := MoulinMajority.ToStandard.sizes size τ hn hM
  exact ⟨u.trans (add_le_add ((add_le_add le_rfl (MoulinMajority.ToStandard.keys hy a b)).trans_eq (add_assoc ..).symm) c),
    by unfold calls; omega⟩
theorem inNumbers (size : KeyOnlySize) (u : Unforgeable) : InNumbers := And.intro
  (fun G A n M τ h hn => (numbers size (y := fun κ => τ.chance (forger G κ A)) τ h hn (fun _ => ENNReal.toReal_nonneg)
    (u.1 G A n M τ h).1).imp_right fun c => ⟨(u.1 G A n M τ h).2, c⟩)
  fun G A n M τ h hn => (numbers size (y := fun κ => τ.chance (lightForger G κ A)) τ h hn (fun _ => ENNReal.toReal_nonneg)
    (u.2 G A n M τ h).1).imp_right fun c => ⟨(u.2 G A n M τ h).2, c⟩
end MoulinHelped.ToStandard
