import MoulinUnaided.Carries.Proof.Engine.RedrawKeepLost
import MoulinUnaided.Carries.Proof.Shared.RedrawGate
import MoulinUnaided.Carries.Proof.Shared.RedrawKeepAgree
import MoulinUnaided.Proof.Shared.RedrawKeepCore
open _root_.Common Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Shared.Redraw
open Classical Finset Moulin.Engine.Redraw
open scoped ENNReal
variable {G : Setup} {F : Face G} {ρ : Rules G} {S : Moulin.Engine.Task G → Crs G} {π : Moulin.Engine.Task G → Trapdoor G} {i : ℕ} {u u' : Secrets}
  {H : Bytes → Out} {U : Upper F} {takes : Moulin.Engine.Task G → U.σ → Prop}
variable {x : Move F} {y : World G × U.σ} {b : Bool} (h : ReachC ρ S (modeC (F := F) ρ S π i u false) y.1)
include h
omit h in
theorem lost_stepC (hl : Lost ρ i u u' y.1) : ∀ r ∈ (stepC ρ S π i u H U b x y).support, Lost ρ i u u' r.2.1 := by
  intro r hr
  obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  exact Redraw.Keep.lost_movesC (moves_of_lawC hz).base hl
theorem agreed_of_anewC (hG : G.Ok) (hs : Stop i U takes x y) (hn : anew ρ S i U y u u' ≠ 0) : Agreed ρ i u u' y.1 := by
  obtain ⟨v, a, -, hg, -, -⟩ := hs
  have k0 := keeps_selfC hG h hg
  rw [hid_eqC h hg] at k0
  rw [anew, hg.1, Option.elim_some] at hn
  exact Keep.agreed_of_keepsC h hg k0 ((Moulin.Base.mem_support_given ⟨u, mem_support_prior u, k0⟩).1 ((PMF.mem_support_iff _ _).2 hn)).1
theorem not_lostC (ha : Agreed ρ i u u' y.1) : ¬ Lost ρ i u u' y.1 := Keep.not_lost_of_agreedC h ha
theorem won_stepC (hw : Won ρ i u u' U y) : ∀ r ∈ (stepC ρ S π i u H U b x y).support, Won ρ i u u' U r.2 := by
  intro r hr
  obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  have hm := moves_of_lawC hz
  exact ⟨hm.base.grows.passed.subset hw.1, Keep.agreed_movesC h hm hw.1 hw.2⟩
end MoulinUnaided.Engine.Shared.Redraw
