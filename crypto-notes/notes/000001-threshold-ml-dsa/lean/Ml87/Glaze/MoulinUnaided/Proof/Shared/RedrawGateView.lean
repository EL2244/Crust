import Ml87.Glaze.Moulin.Proof.Engine.RedrawGateView
import Ml87.Glaze.MoulinUnaided.Proof.Shared.RedrawLog
-- A copy of `MoulinUnaided.Proof.Shared.RedrawGateView`, cut to what is used here, with no constant changed.
open Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Shared.Redraw
open Classical Finset Moulin.Engine.Redraw
open scoped ENNReal
variable {G : Setup} {F : Face G} {ρ : Rules G} {S : Moulin.Engine.Task G → Crs G} {π : Moulin.Engine.Task G → Trapdoor G} {i : ℕ} {u : Secrets}
  {w : World G} {c : ℕ} {a b : Run G} {κ : Kept G}
variable (h : Reach ρ S (mode (F := F) ρ S π i u false) w)
include h
theorem ended (hb : w.runs[c]? = some b) (hk : b.kept = some κ) : Ended ρ (S b.dg.1) i u w c b κ :=
  let ⟨_, L⟩ := logged h hb; L.ended hk
theorem seat_ended (ha : AtGate w c a) {j : Party G} (hj : j ∈ (a.dg.1.old ∪ a.dg.1.new) \ G.C) :
    ∃ c' b κ, w.runs[c']? = some b ∧ b.party = j ∧ b.dg.held j = a.dg.held j ∧ b.kept = some κ ∧
      Ended ρ (S b.dg.1) i u w c' b κ := by
  obtain ⟨b, hm, hs, hd, hk⟩ := gate_seat h (ha.2.2.2 j hj)
  obtain ⟨c', hc⟩ := List.getElem?_of_mem hm
  obtain ⟨κ, hκ⟩ := Option.isSome_iff_exists.1 hk
  exact ⟨c', b, κ, hc, hs, hd, hκ, ended h hc hκ⟩
theorem member_ended (ha : AtGate w c a) {j : Party G} (hj : j ∈ (a.dg.1.old ∪ a.dg.1.new) \ G.C) (ho : j ∈ a.dg.1.old) :
    ∃ c' b κ, w.runs[c']? = some b ∧ w.run a.dg j = some b ∧ b.party = j ∧ b.dg = a.dg ∧ b.kept = some κ ∧
      Ended ρ (S b.dg.1) i u w c' b κ := by
  obtain ⟨b, hb, hm, hk⟩ := gate_run h (ha.2.2.2 j hj) ho
  obtain ⟨c', hc⟩ := List.getElem?_of_mem hm
  obtain ⟨κ, hκ⟩ := Option.isSome_iff_exists.1 hk
  exact ⟨c', b, κ, hc, hb, (run_spec hb).2.1, (run_spec hb).2.2, hκ, ended h hc hκ⟩
theorem outside_zero {d : Digest G} {j : Party G} (hj : j ∉ d.1.old) :
    ((w.run d j).bind (·.kept)).elim 0 (·.σ) = 0 := by
  cases hb : w.run d j with
  | none => rfl
  | some b =>
    obtain ⟨hm, rfl, rfl⟩ := run_spec hb
    obtain ⟨c', hc⟩ := List.getElem?_of_mem hm
    cases hk : b.kept with
    | none => simp [hk]
    | some κ => simpa [hk] using (ended h hc hk).zero hj
end MoulinUnaided.Engine.Shared.Redraw
