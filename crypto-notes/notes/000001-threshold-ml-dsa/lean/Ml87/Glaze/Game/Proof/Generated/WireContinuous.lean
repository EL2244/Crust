import Ml87.Glaze.Game.Proof.Generated.WireClosed
import Ml87.Glaze.Game.Proof.Generated.EngineTop
import Ml87.Glaze.Game.Proof.Generated.ShiftContinuous
/-! # Key generation on signatures, a KEM and the engine, at MLWE with continuous errors -/
noncomputable section
namespace Glaze.Game.Generated
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open WireClosed

theorem unforgedWiredContinuous_of (h₁ : Served) (h₂ : Provides) (h₃ : Seals) (h₄ : UnforgedContinuous) : UnforgedWiredContinuous := by
  intro Γ π _ test C n Qr R _ R₀ U j A n' ready sub cnt
  obtain ⟨a₃, c₃⟩ := h₃ Γ π test C n Qr R R₀ A ready.row.1 cnt
  have a₄ := h₄ Γ test C n' Qr R R₀ U j _ ready sub c₃
  have a₂ := h₂ Γ π R₀ C (client R₀ C test n Qr R A)
  rw [h₁]
  have e : generated test C n' Qr R R₀ (wiring R₀ C test n Qr A) = generated test C n Qr R R₀ (wiring R₀ C test n Qr A) := rfl
  rw [e] at a₄
  linarith
theorem closedWiredContinuous_of (h₁ : Served) (h₂ : Provides) (h₃ : Seals) (h₄ : UnforgedContinuous) : ClosedWiredContinuous := by
  intro ρ row lt L Qa Qs q qM Γ n n' a s cap π _ C Qr R₀ _ U j A sub cnt
  obtain ⟨r, -, -, sp⟩ := written_specified row L (q := q + 2 ^ 30 * (2 * qM)) (qM := 2 * qM) a s cap
  obtain ⟨f, c₁, c₂, c₃, c₄, c₅, -⟩ := sp.caps
  have ready : Ready Γ (tried ρ) (guessed n') := ⟨⟨row, lt⟩, sp.sized, sp.rotation, ⟨unweighted_cut ρ L, checks_tried row L⟩, sp.covers,
    ⟨f, c₁, c₂, c₃, c₄, c₅, le_rfl⟩, cap, rfl⟩
  obtain ⟨i, hi⟩ : ∃ i, i ∉ C := by
    by_contra! all
    have := card_le_card ((eq_univ_iff_forall.2 all).ge.trans sub)
    rw [card_univ, Fintype.card_fin, U.2] at this
    omega
  obtain ⟨a₃, c₃⟩ := h₃ Γ π _ C n Qr R₀ R₀ A row cnt
  have chain {w a b p g l x y : ℝ} (e : w = a) (a₂ : a ≤ b + p) (a₃ : b ≤ g + l) (a₄ : g ≤ x + y) : w ≤ p + l + x + y := by linarith
  refine chain (Eq.trans ?_ (h₁ Γ π _ C n Qr R₀ R₀ A)) (h₂ Γ π R₀ C (client R₀ C (tried ρ) n Qr R₀ A)) a₃ (h₄ Γ _ C n' Qr R₀ R₀ U j _ ready sub c₃)
  refine congrArg (Env.random laws₆).Pr (Views.same (plays hi A) ?_)
  rintro ⟨⟨x, sigs, M, σ⟩, g⟩ h
  simp only [forgedOn, le_refl, eq_true h]
namespace Engined
attribute [local irreducible] reduceW totalW forgeryW Law.Calls in
theorem onRealMessagesContinuous_of (h : ToCoinsW) (hU : UnforgedWiredContinuous) : OnRealMessagesContinuous := by
  intro Γ π _ test C cap n Qr R _ R₀ Φ r U j A m q n' B ready sub hA cnt
  obtain ⟨a, c⟩ := h Γ π test C cap n Qr _ R₀ Φ r A m q ready.row.1 ready.sized (few ready.row.1 sub) hA cnt
  exact a.trans (totalW_mono (hU Γ π test C n Qr R R₀ U j _ ready sub c))
attribute [local irreducible] reduceW totalW forgeryW Law.Calls in
theorem closedEngineContinuous_of (h : ToCoinsW) (hU : ClosedWiredContinuous) : ClosedEngineContinuous := by
  intro ρ row lt L Qa Qs k qM Γ n n' a s t π _ C cap Qr R₀ _ Φ r U j A m q sub hA cnt A'
  obtain ⟨e, c⟩ := h Γ π _ C cap n Qr _ R₀ Φ r A m q row (familySizes.2.1 ρ row L) (few (Γ := Γ) row sub) hA cnt
  exact e.trans (totalW_mono (hU ρ row lt L Qa Qs k qM a s t π C Qr R₀ U j A' sub c))
end Engined

end Glaze.Game.Generated
