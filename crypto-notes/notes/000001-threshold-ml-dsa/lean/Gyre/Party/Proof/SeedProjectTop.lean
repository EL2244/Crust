import Gyre.Party.Proof.SeedProjectTab
/-! # Project -/
noncomputable section
namespace Gyre.Party.Seeds
open Common Classical Function
open Gyre.Engine (Setup)
open Gyre.Party.Bridge Gyre.Party.Drawn
open scoped ENNReal
variable {p : Setup} {H : Bytes → Out} {E : Rho → Mat}

theorem opens_reseed (f) (s : Drawn.State p) : (reseed f s).opens = s.opens := by
  have m {β : Type} (φ : Drawn.Proc p → β) (h : ∀ x σ, φ { x with wallet.seed := σ } = φ x) : (reseed f s).procs.map φ = s.procs.map φ :=
    List.ext_getElem? fun n => by simp only [List.getElem?_map, reseed_get]; cases s.procs[n]? <;> simp [h]
  unfold Drawn.State.opens; rw [List.flatMap_def, List.flatMap_def, m _ fun _ _ => rfl]
theorem won_reseed {NG N y} {s : Drawn.State p} (h : Won H E NG N y (reseed 0 s) ∨ (reseed 0 s).Clash) : Won H E NG N y s ∨ s.Clash := by
  refine h.imp (fun h => ?_) fun ⟨n, m, ne, x, hx, y, hy, c⟩ => ?_
  · unfold Won Drawn.State.born at h ⊢; rw [opens_reseed] at h; exact h
  · rw [Option.mem_def, reseed_get, Option.map_eq_some_iff] at hx hy
    obtain ⟨x', hx, rfl⟩ := hx; obtain ⟨y', hy, rfl⟩ := hy
    exact ⟨n, m, ne, x', hx, y', hy, c⟩
/-- Coins of links that are drawn at the record may be drawn as the game with drawn secrets draws them. -/
def Recorded : Prop := ∀ (p : Setup) κ g H E Ends wide (ids kem : Fin p.N → Seed) s NG N (𝒜 : Prog Move Move.Reply (Bytes × Bytes × Sig)),
  mean (lawWith (whole' κ g H E Ends wide ids s) 𝒜 (blank kem)) (fun r => ind (Won H E NG N r.1 r.2 ∨ r.2.Clash)) ≤
    mean (unif _) fun coins => mean (lawWith (fun x u => Env.closed.law (Drawn.answer κ (merge g s) H E Ends wide ids x u))
      𝒜 ⟨[], none, [], [], [], ⟨kem, coins⟩⟩) fun r => ind (Won H E NG N r.1 r.2 ∨ r.2.Clash)
theorem project_of (h : Recorded) : Project := fun p κ H E Ends wide NG N _ _ _ g _ ha hc ids kem =>
  (right_whole κ g H E Ends wide ids ha (hc _).2 kem (fun y s => Won H E NG N y s ∨ s.Clash) fun _ _ => won_reseed).trans
    (mean_mono _ fun s _ => h p κ g H E Ends wide ids kem s NG N _)
end Gyre.Party.Seeds
