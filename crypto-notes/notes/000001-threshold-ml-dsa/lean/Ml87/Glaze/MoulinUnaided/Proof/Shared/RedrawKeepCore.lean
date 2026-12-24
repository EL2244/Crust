import Ml87.Glaze.Moulin.Proof.Engine.RedrawKeepLost
import Ml87.Glaze.MoulinUnaided.Proof.Shared.RedrawGate
import Ml87.Glaze.MoulinUnaided.Proof.Shared.RedrawKeepAgree
-- A copy of `MoulinUnaided.Proof.Shared.RedrawKeepCore`, cut to what is used here, with no constant changed.
open _root_.Common Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Shared.Redraw
open Classical Finset Moulin.Engine.Redraw
open scoped ENNReal
variable {G : Setup} {F : Face G} {ρ : Rules G} {S : Moulin.Engine.Task G → Crs G} {π : Moulin.Engine.Task G → Trapdoor G} {i : ℕ} {u u' : Secrets}
  {H : Bytes → Out} {U : Upper F} {takes : Moulin.Engine.Task G → U.σ → Prop}
variable {x : Move F} {y : World G × U.σ} {b : Bool} (h : Reach ρ S (mode (F := F) ρ S π i u false) y.1)
include h
omit h in
theorem lost_step (hl : Lost ρ i u u' y.1) : ∀ r ∈ (step ρ S π i u H U b x y).support, Lost ρ i u u' r.2.1 := by
  intro r hr
  obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  exact Redraw.Keep.lost_moves (moves_of_law hz).base hl
theorem agreed_of_anew (hG : G.Ok) (hs : Stop i U takes x y) (hn : anew ρ S i U y u u' ≠ 0) : Agreed ρ i u u' y.1 := by
  obtain ⟨v, a, -, hg, -, -⟩ := hs
  have k0 := keeps_self hG h hg
  rw [hid_eq h hg] at k0
  rw [anew, hg.1, Option.elim_some] at hn
  exact Keep.agreed_of_keeps h hg k0 ((Moulin.Base.mem_support_given ⟨u, mem_support_prior u, k0⟩).1 ((PMF.mem_support_iff _ _).2 hn)).1
theorem not_lost (ha : Agreed ρ i u u' y.1) : ¬ Lost ρ i u u' y.1 := Keep.not_lost_of_agreed h ha
theorem won_step (hw : Won ρ i u u' U y) : ∀ r ∈ (step ρ S π i u H U b x y).support, Won ρ i u u' U r.2 := by
  intro r hr
  obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  have hm := moves_of_law hz
  exact ⟨hm.base.grows.passed.subset hw.1, Keep.agreed_moves h hm hw.1 hw.2⟩
end MoulinUnaided.Engine.Shared.Redraw
