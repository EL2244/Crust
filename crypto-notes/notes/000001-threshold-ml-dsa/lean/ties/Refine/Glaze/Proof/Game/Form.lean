import Refine.Glaze.Statement.GamePrograms
import Glaze.Game.Proof.Figures.Tables
/-! # The form of a statement -/
noncomputable section
namespace Refine.Glaze.Play
open Aeneas Aeneas.Std Rust glaze Classical MeasureTheory
open Common (Bytes Fq q Pad Pair Dig)
open Common.KeyOnly (Public)
open Fips204 (R Rq)
open Mldsa (read intProduct)
open _root_.JointTest (Chal)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series
set_option maxRecDepth 20000

theorem shells : ((List.range 63).map fun t => (lowEnd t).toNat) = nats tables.LOW.val ∧
    ((List.range 63).map fun t => (highEnd t).toNat) = nats tables.HIGH.val := by
  have t : Glaze.Game.Tables := Glaze.Game.Qty.tables
  have l : nats tables.LOW.val = (List.range 63).map fun t => lowTable.getD t 0 := by unfold tables.LOW; decide
  have h : nats tables.HIGH.val = (List.range 63).map fun t => highTable.getD t 0 := by unfold tables.HIGH; decide
  rw [l, h]
  constructor <;> refine List.map_congr_left fun u hu => ?_
  · rw [(t u (List.mem_range.1 hu)).1]; simp
  · rw [(t u (List.mem_range.1 hu)).2]; simp

theorem sameForm : SameForm := by
  refine ⟨fun s hs => ?_, fun G Γ r s d more x tree hl hh hb hm h2 hK => ?_⟩
  · have t := Glaze.Game.Qty.tables s hs
    rw [← shells.1, ← shells.2, getElem!_pos _ s (by simpa using hs), getElem!_pos _ s (by simpa using hs)]
    simp only [List.getElem_map, List.getElem_range, t.1, t.2]
    simp
  have f : ∀ y : Score, field y = y := fun y => by
    obtain ⟨z, rfl⟩ := ZMod.intCast_surjective y
    exact map_intCast _ z
  have f4 : ∀ y, four y = y := fun y => funext fun j => f _
  unfold statement Argument.inputOf FullClaim.shown
  dsimp only
  rw [shells.1, shells.2, hl, hh, hb, hm, h2, hK, f, f4, f4]
  rfl

end Refine.Glaze.Play
