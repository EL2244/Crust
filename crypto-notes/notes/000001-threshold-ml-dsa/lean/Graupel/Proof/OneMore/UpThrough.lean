import Graupel.Proof.LastMessage.Through
import Graupel.Proof.OneMore.Plan
open Common.Hop
/-! # Graupel: the adversary's limits under the layers toWide and counting -/
noncomputable section
namespace Graupel.OneMore
open Classical Finset Function Common Common.Threshold Graupel.LastMessage
open Common (Layer Gains Sends onBelow onSide)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Whole (Pays sided costs_map costs_elim)
open Graupel.Proof.Two.Whole
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {C : Finset Party} {d g e : ℕ}

theorem pays_counting : Pays (counting (rosters E T N C) caps) (rateBelow d g) e (rateAbove d g) 0 (2 * d) :=
  ⟨pays_watch.first, pays_watch.host, fun _ _ => costs_elim costs_pure fun _ => costs_map (costs_mu ..)⟩
variable (F T N C) in
/-- The two layers as one. -/
def toCounted := (toWide F T N C).comp (counting (rosters E T N C) caps)
theorem counted_eq (A : Adversary F T N) : counted F T N C A = (toCounted F T N C).run A := (composes ..).symm
theorem pays_counted : Pays (toCounted F T N C) (rateBelow d g) e
    (fun x => if x.isOracle then max d e else 16 * d + 112 * g + 312 * e) (0 + (3 * d + g)) (0 + 2 * d) :=
  LastMessage.pays_toWide.comp pays_counting
theorem profile_counted : (toCounted F T N C).Profile Move.isOracle Wide.Call.isOra (max · 1) :=
  Pass.profile_comp profile_toWide (L' := counting (rosters E T N C) caps) profile_watch
theorem counts_counted : Proof.Up.Counts (toCounted F T N C) Move.isOracle Wide.Call.isOra (max · 1) 16 112 := by
  refine ⟨counts_watched.some, profile_counted,
    steps_of_pays (pays_counted (d := 1) (g := 0) (e := 0)) ?_ (by decide) (by decide) fun _ hx => (if_neg hx).le,
    steps_of_pays (pays_counted (d := 0) (g := 1) (e := 0)) ?_ (by decide) (by decide) fun _ hx => (if_neg hx).le⟩ <;>
    rintro (y | y) <;>
    first | exact le_rfl | exact Nat.zero_le _ | cases y <;> exact le_rfl
theorem through : Through := fun _ F T N C A _ _ _ v x e M gains parts sends pos signs =>
  have c := counts_counted (F := F) (T := T) (N := N) (C := C)
  counted_eq A ▸ ⟨c.gains sends (show _ ≤ 2 ^ 15 * (M + 2) by omega) gains,
    (Proof.Commit.parted _ _ _ _ _).2.2 _ _ _ _ _ _ _ A _ x e c.some c.profile (c.own sends (show _ ≤ 2 ^ 15 * (M + 2) by omega)) parts,
    fun i => Law.calls_mono (c.sent sends i) (show _ ≤ 113 * (M + 2) by omega), fun _ _ _ _ u => pos _ _ _ _ u, fun _ _ => signs ..⟩
end Graupel.OneMore
