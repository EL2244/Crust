import RobustTables.Proof.Joined.Whole.Below

/-! # The facts on runs stay while views, seats and records stay -/
noncomputable section
namespace RobustTables.Whole.Knit.Hop
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinTables.Run.Frame (withRounds)
open RobustTools (Checks Accounting Wording Tallying Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn (PairKeys IsPad Keys logged)
open RobustTables.Both (Links Records recordOf Seats)
open Adaptive.Records (Scheme)
open Firm Batch
open scoped ENNReal
variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : RobustTools.Extra (F.setting C C')} {J : Y.firm.Knit}
  [Fintype F.R.Slot] [Fintype F.R.R₁]
variable {Z : Setup E J} {a : Under E J} {s s' : Inside E J.toJoint} {L L' : Book' C C' J} {j : p.Party} {b : Name}
namespace Running

theorem mem_ground {G} : G ∈ groundOf Z a s L j b ↔ ∃ k o d, s.1.1.track.known = some k ∧ s.1.1.track.offers b = some o ∧ L.kept j b = some d ∧
    G = Chain.ground C' Z.key k o (fun n => if n ∈ Y.firm.attempts b ∧ d.order.Makes Y d.rid (.attempt n) then pieceOf a L n else 0) (heldOf Z s.2 d j) j := by
  simp only [groundOf, Option.mem_def, Option.bind_eq_some_iff, Option.map_eq_some_iff]
  exact ⟨fun ⟨k, c₁, o, c₂, d, c₃, c₄⟩ => ⟨k, o, d, c₁, c₂, c₃, c₄.symm⟩, fun ⟨k, o, d, c₁, c₂, c₃, c₄⟩ => ⟨k, c₁, o, c₂, d, c₃, c₄.symm⟩⟩
theorem ground_eq {G G'} (e : G ∈ groundOf Z a s L j b) (e' : G' ∈ groundOf Z a s L j b) : G = G' := Option.some.inj ((Option.mem_def.1 e).symm.trans e')
/-- The ground of a run stays once it stands. -/
theorem ground_stays (own : Own Z a s L) (g : Grew s L s' L') {G} (h : G ∈ groundOf Z a s L j b) : G ∈ groundOf Z a s' L' j b := by
  obtain ⟨k, o, d, c₁, c₂, c₃, rfl⟩ := mem_ground.1 h
  obtain ⟨e₁, e₂⟩ := g.fixed (own.kept j b d c₃).2.2.1
  refine mem_ground.2 ⟨k, o, d, (g.known (c₁.trans_ne nofun)).trans c₁, (g.offers b (c₂.trans_ne nofun)).trans c₂, (g.kept j b (c₃.trans_ne nofun)).trans c₃, ?_⟩
  simp only [pieceOf, heldOf, streamsOf, e₁, e₂]
end Running
open Running

theorem ranStays : RanStays := fun p F Y C C' E J _ _ Z ε _ a s L s' L' k g runs seats records => by
  refine ⟨fun j b u e => ?_, fun j b e => ?_, fun j b r e => ?_⟩
  · obtain ⟨G, c₁, c₂⟩ := k.ran.seats j b u (runs ▸ e)
    exact ⟨G, ground_stays k.own g c₁, seats ▸ c₂⟩
  · rw [records]; exact k.ran.runs j b (runs ▸ e)
  · obtain ⟨c₁, G, c₂, c₃⟩ := k.ran.records j b r (records ▸ e)
    exact ⟨runs ▸ c₁, G, ground_stays k.own g c₂, c₃⟩

end RobustTables.Whole.Knit.Hop
