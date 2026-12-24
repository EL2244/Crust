import MoulinUnaided.Proof.Whole.Committees.KeyPadGame
import MoulinUnaided.Proof.Whole.Committees.KeyPadMove
open Common Moulin.Base
noncomputable section
namespace MoulinUnaided.Whole.Pairwise.OnHosts
open Classical Finset Function MoulinUnaided.Whole.Pairwise.OnHosts.Pads
open scoped ENNReal
variable {G : Moulin.Engine.Setup} {T : Kinds} {α β : Type} {N : Hosts G} {I₀ Q₀ : Type} {R₀ : Q₀ → Type} {B : Net G T I₀ R₀} [Under B] {g : Ghost B.sight}
variable {H : Bytes → Out} {K : Kem} {nb : ℕ} {f : Prf G T} {sk pk : Host N → Bytes} {tab : Slot N → Bytes}

theorem pads_le (hK : Keeps) (hL : Lawful' H g) {pay : α → B.σ → ℝ≥0∞} (hp : g.Pays pay) (A : Prog (Up B N) (Up.Reply B N) α)
    {u} {w w' : Ground B N} (h : g.lost w'.1.2 ∨ Pads.Near w w' ∧ Safe g true u w) :
    mean (runs H K nb f sk pk tab true false A u w) (fun r => pay r.1 r.2.2.1.2) ≤
      mean (runs H K nb f sk pk tab false false A u w') fun r => pay r.1 r.2.2.1.2 := by
  have lost (A u u') {w w' : Ground B N} (hl : g.lost w'.1.2) :
      mean (runs H K nb f sk pk tab true false A u w) (fun r => pay r.1 r.2.2.1.2) ≤
        mean (runs H K nb f sk pk tab false false A u' w') fun r => pay r.1 r.2.2.1.2 :=
    (mean_le_one _ fun _ => (hp _ _).1).trans (le_mean _ fun o ho => ((hp _ _).2 (runs_lost hL _ _ _ hl o ho)).ge)
  induction A generalizing u w w' with
  | ret a =>
    obtain hl | ⟨hw, -⟩ := h
    · exact lost _ _ _ hl
    · exact ((mean_pure (a, u, w) fun r => pay r.1 r.2.2.1.2).trans ((congrArg (pay a ·.2) hw.st).trans
        (mean_pure (a, u, w') fun r => pay r.1 r.2.2.1.2).symm)).le
  | draw p k ih => exact (mean_bind ..).trans_le ((mean_mono _ fun i _ => ih i h).trans_eq (mean_bind ..).symm)
  | ask x k ih =>
    obtain hl | ⟨hw, hl | hI⟩ := h
    · exact lost _ _ _ hl
    · exact lost _ _ _ (hw.st ▸ hl)
    rw [runs_ask, runs_ask, mean_bind, mean_bind]
    refine (layer_meet hL x hI hw).left _ _ ?_
    rintro ⟨b, v⟩ ⟨b', v'⟩ ⟨hl | ⟨rfl, hv⟩, ho⟩
    · exact (mean_le_one _ fun _ => (hp _ _).1).trans (le_mean _ fun o ho => ((hp _ _).2 (runs_lost hL _ _ _ hl o ho)).ge)
    · exact ih _ (.inr ⟨hv, hK G T N B g H K nb f sk pk tab hL true false x u w (.inr hI) _ ho⟩)
theorem hopPads (hK : Keeps) : HopPads := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hL _ _ A _ _ hp hz =>
  pads_le hK hL hp A (.inr ⟨⟨rfl, rfl, rfl, rfl, fun _ _ => rfl⟩, .inr (inv_start hL hz true)⟩)
end MoulinUnaided.Whole.Pairwise.OnHosts
