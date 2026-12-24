import Ml87.Glaze.Joined.Proof.Core.Block
import Ml87.Glaze.Joined.Proof.Core.RealMass
-- A copy of `Glaze.Joined.Proof.Core.Marks` at the constants of ML-DSA-87.
/-! # The mark of a release -/
noncomputable section
namespace Glaze.Game.Joined.Test
open Common Common.KeyOnly Common.Ladder Common.Ladder.Inter Function Classical JointTest Core Units
open Finset hiding image
open scoped ENNReal
variable {T : Test} {good : T.Known → Key → Prop} {F : Figures} (meets : T.Meets good F) {κ : T.Known} {k : Key} (hk : good κ k) (ball : Dig → Out)
/-- The challenge is admissible, and each member has drawn. -/
def Ready (A : T.Team) (c : Chal) (tw : T.Member → Option T.Twist) : Prop := Fit c ∧ ∀ i : T.crew A, ∃ t, tw i = some t
/-- The weight and the rare set of the premise on releases, at a challenge and the twists of a crew. -/
def xi (A : T.Team) (c : Chal) (tw : T.Member → Option T.Twist) : (T.crew A → Pair) → ℤ → ℝ≥0∞ :=
  if h : Ready A c tw then (meets.release κ k hk A (fun i => (h.2 i).choose) c h.1).choose else 1
def rare (A : T.Team) (c : Chal) (tw : T.Member → Option T.Twist) : (T.crew A → Pair) → Prop :=
  if h : Ready A c tw then (meets.release κ k hk A (fun i => (h.2 i).choose) c h.1).choose_spec.choose else fun _ => False
theorem release_spec {A c tw} (h : Ready A c tw) : (∀ w v, mean (T.onCosets κ k A c w) (xi meets hk A c tw · v ^ F.α) ≤ .ofReal F.M) ∧
    (∀ y v, ¬ rare meets hk A c tw y → let w i := image k.1.2 (y i)
      T.joint κ k A (fun i => (h.2 i).choose) (fun _ => c) (y, v, true) ≤ .ofReal F.k ^ #(T.crew A) * (∏ i, inside (w i)) * T.top A v * T.onCosets κ k A c w y * xi meets hk A c tw y v) ∧
    ∀ w : T.crew A → Common.Vec 8 Fq, mean (T.joint κ k A (fun i => (h.2 i).choose) fun _ => c) (fun x => ind (rare meets hk A c tw x.1 ∧ ∀ i, image k.1.2 (x.1 i) = w i)) ≤
      .ofReal F.k ^ #(T.crew A) * (∏ i, inside (w i)) * .ofReal F.rare := by
  rw [xi, rare, dif_pos h, dif_pos h]
  exact (meets.release κ k hk A (fun i => (h.2 i).choose) c h.1).choose_spec.choose_spec
theorem slot_drawn {A} (v : T.View) (l : T.crew A → T.Loc) (b) (i : T.crew A) : (v.slot A l b).drawn i = (l i).1 := dif_pos i.2
/-- The nonces of an attempt lie in the rare set at its pick. -/
def Slot.Rare (A : T.Team) (z : T.Slot) : Prop :=
  rare meets hk A ((z.closed.bind (·.1)).getD 0) (fun j => (z.drawn j).map (·.1)) fun i => (z.drawn i).elim 0 (·.2.2)
/-- The coin is in its last case, or `v` is not safe, or the nonces are rare. -/
def marks : T.Marks := fun A e ω n z => ∃ c b v, z.closed = some (some c, b) ∧ z.shown = some v ∧ (¬ (z.plain ∧ T.safe A e ω n c v) ∨ z.Rare meets hk A)
end Glaze.Game.Joined.Test
