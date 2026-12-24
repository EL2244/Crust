import Freshet.Dealing.Statement.Game
import Freshet.Dealing.Proof.CountsTools
/-! # The calls of an honest party's step that reach the views game

A step of an honest process in the preparation's game reads `H` or the views' `G` only in a vote and in forming its table.
Forming a table reads `G(table, …)` once, and every other step that is not a vote reads neither. A notarize vote reads `G`
at most `N + 3` times, and a finalize vote reads `H` at most four times and `G` at most `2N + 4` times. -/
noncomputable section
namespace Freshet.Dealing
open Common ShortLived Classical Finset Function Count

variable {G : Setting}
/-- The preparation's calls of `H` and of the views' `G`: the calls that the reduction passes to the views game. -/
def Point.passed : Point G → Bool | .h _ => true | .g _ => true | _ => false
/-- The calls of `H`. -/
def Point.isH : Point G → Bool | .h _ => true | _ => false
/-- The requests for a vote. -/
def Ask.isVote : Ask G → Bool | .notarize .. | .finalize .. => true | _ => false

section
variable (A : Mat) (s : Fin G.U) (i : Party G) (c : Coins G)
theorem lot_passed (a : Lot G) : (lot s i c a).Calls Point.passed 0 := by
  unfold lot
  repeat' first
    | with_reducible exact Prog.Calls.pure _ _ | with_reducible exact Prog.Calls.sample _ _
    | exact Prog.Calls.call_zero rfl _ | with_reducible apply calls0_bind | with_reducible apply calls0_map
    | with_reducible apply calls0_each | with_reducible apply calls0_ite | with_reducible apply calls0_dite
    | intro _ | split | dsimp only
theorem sealed_passed (a : Lot G) : (sealed A s i c a).Calls Point.passed 0 := by
  unfold sealed
  repeat' first
    | with_reducible exact Prog.Calls.pure _ _ | with_reducible exact Prog.Calls.sample _ _
    | exact Prog.Calls.call_zero rfl _ | with_reducible exact lot_passed .. | with_reducible apply calls0_bind
    | with_reducible apply calls0_map | with_reducible apply calls0_each | with_reducible apply calls0_ite
    | with_reducible apply calls0_dite | intro _ | split | dsimp only
theorem listed_passed (a : Lot G) : (listed s i c a).Calls Point.passed 0 := by
  unfold listed
  repeat' first
    | with_reducible exact Prog.Calls.pure _ _ | with_reducible exact Prog.Calls.sample _ _
    | exact Prog.Calls.call_zero rfl _ | with_reducible exact lot_passed .. | with_reducible apply calls0_bind
    | with_reducible apply calls0_map | with_reducible apply calls0_each | with_reducible apply calls0_ite
    | with_reducible apply calls0_dite | intro _ | split | dsimp only
theorem holding_passed (l : Party G) : (holding s i c l).Calls Point.passed 0 := by
  unfold holding
  repeat' first
    | with_reducible exact Prog.Calls.pure _ _ | with_reducible exact Prog.Calls.sample _ _
    | exact Prog.Calls.call_zero rfl _ | with_reducible exact lot_passed .. | with_reducible apply calls0_bind
    | with_reducible apply calls0_map | with_reducible apply calls0_each | with_reducible apply calls0_ite
    | with_reducible apply calls0_dite | intro _ | split | dsimp only
theorem rootOf_passed (h : Holding G) (l : Party G) (m : (Fin G.reps → Fq) × (Fin G.repsE → Fq)) :
    (rootOf s i h l m).Calls Point.passed 0 := by
  unfold rootOf
  repeat' first
    | with_reducible exact Prog.Calls.pure _ _ | with_reducible exact Prog.Calls.sample _ _
    | exact Prog.Calls.call_zero rfl _ | with_reducible apply calls0_bind | with_reducible apply calls0_map
    | with_reducible apply calls0_each | with_reducible apply calls0_ite | with_reducible apply calls0_dite
    | intro _ | split | dsimp only
end
theorem ownRow_passed (s : State G) (κ : Fin G.U) (l : Party G) (d : Deal G) (v : Fin G.V) (k : Fin 4) :
    (ownRow s κ l d v k).Calls Point.passed 0 := by
  unfold ownRow
  repeat' first
    | with_reducible exact Prog.Calls.pure _ _ | with_reducible exact Prog.Calls.sample _ _
    | exact Prog.Calls.call_zero rfl _ | with_reducible apply calls0_bind | with_reducible apply calls0_map
    | with_reducible apply calls0_each | with_reducible apply calls0_ite | with_reducible apply calls0_dite
    | intro _ | split | dsimp only

/-- **An honest party's step that is not a vote** makes at most one call that the reduction passes on: `G(table, …)` when
it forms its table. -/
theorem act_passed (s : State G) (κ : Fin G.U) (l : Party G) (a : Rho × Mat) (x : Ask G) (hx : x.isVote = false) :
    (act s κ l a x).Calls Point.passed 1 := by
  cases x
  case notarize => exact absurd hx (by simp [Ask.isVote])
  case finalize => exact absurd hx (by simp [Ask.isVote])
  case table entries =>
    simp only [act]
    split
    · split
      · exact Prog.Calls.bind_le (b := 1) (Prog.Calls.call_zero rfl 0)
          (fun _ => Prog.Calls.bind_le (Prog.Calls.call_one _) (fun _ => Prog.Calls.pure _ 0) (by omega)) (by omega)
      · exact Prog.Calls.pure _ _
    · exact Prog.Calls.pure _ _
  all_goals
    refine Prog.Calls.mono (a := 0) ?_ (Nat.zero_le _)
    simp only [act]
    repeat' first
      | with_reducible exact Prog.Calls.pure _ _ | with_reducible exact Prog.Calls.sample _ _
      | exact Prog.Calls.call_zero rfl _ | with_reducible exact lot_passed ..
      | with_reducible exact sealed_passed .. | with_reducible exact listed_passed ..
      | with_reducible exact holding_passed .. | with_reducible exact rootOf_passed ..
      | with_reducible exact ownRow_passed .. | with_reducible apply calls0_bind | with_reducible apply calls0_map
      | with_reducible apply calls0_each | with_reducible apply calls0_ite | with_reducible apply calls0_dite
      | intro _ | split | dsimp only

/-- A mark of the preparation's calls: at most `eH` for a call of `H` and `eG` for a call of `G`, and only these. -/
structure PointMark (o : Point G → Bool) (eH eG : ℕ) : Prop where
  h : ∀ x, (o (.h x)).toNat ≤ eH
  g : ∀ z, (o (.g z)).toNat ≤ eG
  passed : ∀ z, o z → z.passed
theorem markH : PointMark (G := G) Point.isH 1 0 :=
  ⟨fun _ => le_rfl, fun _ => le_rfl, fun z => by cases z <;> simp [Point.isH, Point.passed]⟩

section
variable {o : Point G → Bool} {eH eG : ℕ} (hm : PointMark o eH eG)
include hm
theorem read_h (x : Bytes) : (read (.h x) : O G Out).Calls o eH := (Prog.Calls.call _).mono (hm.h x)
theorem read_g (z : Views.GIn G.views) : (read (.g z) : O G z.Ans).Calls o eG := (Prog.Calls.call _).mono (hm.g z)
variable (s : State G) (κ : Fin G.U) (l : Party G) (a : Rho × Mat)
/-- A notarize vote reads the block's digest, the multipliers, `N` tags and the check. -/
theorem act_notarize (v : Fin G.V) (M : Bytes) : (act s κ l a (.notarize v M)).Calls o ((G.N + 3) * eG) := by
  simp only [act]
  split
  · split
    · refine Prog.Calls.bind_le (calls0_each fun _ => (ownRow_passed ..).of_le hm.passed) (fun _ => ?_)
        (Nat.zero_add _).le
      split
      · exact Prog.Calls.mono (a := eG + (eG + (G.N * eG + (eG + 0))))
          ((read_g hm _).bind fun _ => (read_g hm _).bind fun _ =>
            Prog.Calls.bind (Prog.Calls.each fun _ => by exact read_g hm _) fun _ =>
            (read_g hm _).bind fun _ => Prog.Calls.pure _ 0) (le_of_eq (by ring))
      · exact Prog.Calls.pure _ _
    · exact Prog.Calls.pure _ _
  · exact Prog.Calls.pure _ _
/-- A finalize vote reads the block's digest, `N` checks, the salt, `μ`, the challenge, `N` tags, the check and the pad. -/
theorem act_finalize (v : Fin G.V) (M : Bytes) (φ : Row G) (listed : Finset (Party G)) (chks : Party G → Fin 32 → Fin 256) :
    (act s κ l a (.finalize v M φ listed chks)).Calls o (4 * eH + (2 * G.N + 4) * eG) := by
  simp only [act]
  split
  · split
    · exact Prog.Calls.pure _ _
    · split
      · refine Prog.Calls.mono
          (a := eG + (G.N * (eG + 0) + (0 + (eG + (2 * eH + (2 * eH + (G.N * eG + (eG + (eG + 0)))))))))
          ((read_g hm _).bind fun _ => (Prog.Calls.each fun _ => (read_g hm _).bind fun _ => Prog.Calls.pure _ 0).bind
            fun _ => ?_) (le_of_eq (by ring))
        split
        · refine ((ownRow_passed ..).of_le hm.passed).bind fun _ => ?_
          split
          · exact (read_g hm _).bind fun _ => (Prog.Calls.digest (read_h hm) _ _).bind fun _ =>
              (Prog.Calls.challengeOf (read_h hm) _ _).bind fun _ =>
              Prog.Calls.bind (Prog.Calls.each fun _ => by exact read_g hm _) fun _ =>
              (read_g hm _).bind fun _ => (read_g hm _).bind fun _ => Prog.Calls.pure _ 0
          · exact Prog.Calls.pure _ _
        · exact Prog.Calls.pure _ _
      · exact Prog.Calls.pure _ _
  · exact Prog.Calls.pure _ _
end

/-- **An honest party's step** calls `H` at most four times. -/
theorem act_H (s : State G) (κ : Fin G.U) (l : Party G) (a : Rho × Mat) (x : Ask G) : (act s κ l a x).Calls Point.isH 4 := by
  cases x
  case notarize => exact (act_notarize markH ..).mono (by omega)
  case finalize => exact (act_finalize markH ..).mono (by omega)
  all_goals exact ((act_passed s κ l a _ rfl).of_le markH.passed).mono (by omega)
end Freshet.Dealing
