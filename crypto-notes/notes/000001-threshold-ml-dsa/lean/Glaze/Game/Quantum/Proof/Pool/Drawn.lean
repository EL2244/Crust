import Glaze.Game.Quantum.Proof.Pool.DrawnRight
/-! # Seeds are drawn when the last secret opens -/
noncomputable section
namespace Glaze.Game.Quantum.Pool.Seeds.Redrawn
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest _root_.Quantum
open _root_.Quantum.Extract (Call Slot lift)
open Finset hiding image
open Hybrid (PadOp Rest Paid)
open Common.Hop (Redraw.Call Redraw.Call.Reply Redraw.write)
open Sides (Hosts boxed)
open scoped ENNReal
variable {Γ : Setting} {Z : Type} {V : Z → Type} {C : Finset (Party Γ.ρ)} {Qa Qs Qr q d h M : ℕ} (ν : (z : Z) → PMF (V z)) {𝒜 : Quantal (scheme₂ Γ) V}
/-- The chance of a win in the box. -/
def boxOdds (C : Finset (Party Γ.ρ)) (Qa Qs Qr : ℕ) (𝒜 : Quantal (scheme₂ Γ) V) (new : Bool) : ℝ≥0∞ := Common.mean (setup Γ) fun u =>
  (boxDesk C).odds C Qa Qs Qr (opens C 4 u, ∅) (fun r s => clean r s.1) u 𝒜 (inBox ν new Qr) (fun _ => none, (0, fun _ => none), fun _ => none)
theorem le_box (row : Γ.ρ ∈ rows) (cnt : 𝒜.Counts q d h M) : deeply C Qa Qs Qr 4 ν 𝒜 ≤ (boxOdds ν C Qa Qs Qr 𝒜 false).toReal := by
  rw [deeply_eq]
  refine ENNReal.toReal_mono (mean_ne_top _ fun _ => mean_ind_le_one _ _) (Common.mean_mono _ fun u _ => ?_)
  refine ((match_kept ν).le row cnt (e := 0) (fun _ _ _ _ b _ s _ j c => by obtain rfl : b = s.1 := j.1.1; exact c) ?_ u).trans_eq (add_zero _)
  exact ⟨⟨rfl, knows_start _ _⟩, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
theorem box_le (row : Γ.ρ ∈ rows) (cnt : 𝒜.Counts q d h M) : (boxOdds ν C Qa Qs Qr 𝒜 true).toReal ≤ deeply C Qa Qs Qr 5 ν 𝒜 := by
  rw [deeply_eq]
  refine ENNReal.toReal_mono (mean_ne_top _ fun _ => mean_ind_le_one _ _) (Common.mean_mono _ fun u _ => ?_)
  refine ((match_anew ν).le row cnt (e := 0) (fun _ _ _ _ _ _ _ _ j c => by obtain rfl := j.1.same; exact c) ⟨⟨?_, ⟨rfl, rfl⟩, knows_start _ _, by simp,
    Nat.zero_le _, fun k _ _ _ _ e => by cases k <;> cases e⟩, fun _ _ => rfl, fun _ _ => rfl⟩ u).trans_eq (add_zero _)
  simp only [opens, dress, Nat.reduceLeDiff, show spread (Γ := Γ) (fun _ => none) = fun _ => none from funext fun z => by cases z <;> rfl]
theorem near_box (row : Γ.ρ ∈ rows) (cnt : 𝒜.Counts q d h M) : Near (boxOdds ν C Qa Qs Qr 𝒜 false).toReal (boxOdds ν C Qa Qs Qr 𝒜 true).toReal
    (√((q + poolReads h M) * (2 * Qr) / 2 ^ 256)) ((q + poolReads h M) * (2 * Qr) / 2 ^ 256) := by
  have caps := Desk.Priced.whole (D := boxDesk C) (C := C) (Qa := Qa) (Qs := Qs) (Qr := Qr) (o := asks)
    (by convert priced (V := V) (C := C) row using 2 with x; cases x <;> rfl) row cnt (fun u => (opens C 4 u, ∅)) fun r s => clean r s.1
  obtain ⟨B, v, gains, vals, odds⟩ := Sides.caller (setup Γ) (laws ν) _ caps
  have near := Hop.redraws (Spot Γ) B32 Dig B v (2 * Qr) (1 / 2 ^ 256) false (by positivity) (by convert gains using 2 with x; cases x <;> rfl)
  rw [(vals _ _).2.2.1, (vals _ _).2.2.2, game_eq, game_eq, odds, odds, mul_one_div, Nat.cast_mul, Nat.cast_ofNat] at near
  exact near
end Glaze.Game.Quantum.Pool.Seeds.Redrawn
namespace Glaze.Game.Quantum.Pool
open Seeds.Redrawn
theorem drawn : Drawn := fun _ _ _ _ _ _ _ ν _ _ _ _ _ row _ cnt => (Real.sqrt_le_sqrt (le_box ν row cnt)).trans
  ((near_box ν row cnt).trans (add_le_add (Real.sqrt_le_sqrt (add_le_add (box_le ν row cnt) le_rfl)) le_rfl))
end Glaze.Game.Quantum.Pool
