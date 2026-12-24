import Graupel.Proof.LastMessage.Through
import Graupel.Proof.Strong.Plan
open Common.Hop
/-! # Graupel: the adversary's limits under the layers toWide and marking -/
noncomputable section
namespace Graupel.Marked
open Classical Finset Function Common Common.Threshold Graupel.LastMessage
open Common (Layer Gains Sends onBelow onSide)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Whole (Pays sided costs_map costs_elim)
open Graupel.Proof.Two.Whole
open Graupel.OneMore (marking)
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {C : Finset Party} {d g e : ℕ}

theorem pays_marking : Pays (marking (rosters E T N C) caps) (rateBelow d g) e (rateAbove d g) 0 (2 * d) :=
  ⟨fun i => costs_map (pays_watch.first i), fun x s => costs_map (pays_watch.host x s.1),
    fun _ _ => costs_elim costs_pure fun _ => costs_map (costs_mu ..)⟩
variable (F T N C) in
/-- The two layers as one. -/
def toMarked := (toWide F T N C).comp (marking (rosters E T N C) caps)
theorem watched_eq (A : Adversary F T N) : watched F T N C A = (toMarked F T N C).run A := (composes ..).symm
theorem pays_marked : Pays (toMarked F T N C) (rateBelow d g) e
    (fun x => if x.isOracle then max d e else 16 * d + 112 * g + 312 * e) (0 + (3 * d + g)) (0 + 2 * d) :=
  LastMessage.pays_toWide.comp pays_marking
theorem profile_marking : (marking (rosters E T N C) caps).Profile Wide.Call.isOra Wide.Call.isOra id := by
  intro x s hx
  cases x <;> try cases hx
  next z => exact ⟨call (Sum.inl (Wide.Call.ora z)), rfl, fun _ => weigh_below rfl le_rfl⟩
theorem profile_marked : (toMarked F T N C).Profile Move.isOracle Wide.Call.isOra (max · 1) :=
  Pass.profile_comp profile_toWide profile_marking
theorem counts_marked : Proof.Up.Counts (toMarked F T N C) Move.isOracle Wide.Call.isOra (max · 1) 16 112 := by
  refine ⟨let ⟨s⟩ := counts_watched (F := F) (T := T) (N := N) (C := C).some; ⟨(s.1, s.2, ⟨fun _ _ => none, []⟩)⟩, profile_marked,
    steps_of_pays (pays_marked (d := 1) (g := 0) (e := 0)) ?_ (by decide) (by decide) fun _ hx => (if_neg hx).le,
    steps_of_pays (pays_marked (d := 0) (g := 1) (e := 0)) ?_ (by decide) (by decide) fun _ hx => (if_neg hx).le⟩ <;>
    rintro (y | y) <;>
    first | exact le_rfl | exact Nat.zero_le _ | cases y <;> exact le_rfl
theorem through : Through := fun _ F T N C A _ _ _ => ⟨hinted_wide A, fun v x e M gains parts sends pos signs =>
  have c := counts_marked (F := F) (T := T) (N := N) (C := C)
  watched_eq A ▸ ⟨c.gains sends (show _ ≤ 2 ^ 15 * (M + 2) by omega) gains,
    (Proof.Commit.parted _ _ _ _ _).2.2 _ _ _ _ _ _ _ A _ x e c.some c.profile (c.own sends (show _ ≤ 2 ^ 15 * (M + 2) by omega)) parts,
    fun i => Law.calls_mono (c.sent sends i) (show _ ≤ 113 * (M + 2) by omega), fun _ _ _ _ u => pos _ _ _ _ u, fun _ _ => signs ..⟩⟩
end Graupel.Marked
