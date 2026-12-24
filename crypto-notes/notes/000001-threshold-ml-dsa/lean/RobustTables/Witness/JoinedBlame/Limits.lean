import RobustTables.Statement.Joined.Blame
import RobustTables.Witness.Joined.Limits
import RobustTables.Witness.BothBlameLimits

/-! # Blame with joined accounts: where the premise on room fails -/
noncomputable section
namespace RobustTables.Witness.Knitted
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
open Firm.Joint (flat joinedRun onMessage sentOf)
open RobustTools (Claim)
open Cramped (shaped shaped_len shaped_first bare_session)
variable {p : Profile} {X : Firm p} {J : X.Knit} [Fintype X.R.Slot] [Fintype X.R.R₁] [r : J.Reader] {C : Finset p.Party}

/-- The account of a preparer has a row on a batch with an attempt, since the bundles cover round 1. -/
theorem some_row (ok : J.R.Ok) {b a : Name} {j : p.Party} (ha : a ∈ X.attempts b) (hj : j ∈ X.crew b) :
    (flat C (joinedRun r.bundles b j (shaped J.toJoint b)) .word).all ≠ [] := fun e => by
  obtain ⟨y, hy, new⟩ := shaped_first (J := J.toJoint) ok b
  obtain ⟨B, hB, z, hz, ez⟩ := r.covers b a ha 0
  have sent : z ∈ sentOf b j y.1 B := List.mem_filter.2 ⟨hz, by simp [Course.Sight.frame, new, ez, ((ok.layout b).2 a ha).2.1, hj]⟩
  have row : onMessage b j y.1 (r.bundles b) y.2 ≠ [] := fun c => by
    have := List.map_eq_nil_iff.1 (List.append_eq_nil_iff.1 c).1
    exact List.filter_eq_nil_iff.1 this _ (List.mem_map_of_mem hB) (by simpa using List.ne_nil_of_mem sent)
  simp only [flat, Groups.spread, joinedRun, Groups.Grouped.spread, Claim.all, List.zipIdx_eq_nil_iff, List.append_eq_nil_iff, List.map_eq_nil_iff, List.mapIdx_eq_nil_iff,
    List.flatMap_eq_nil_iff] at e
  exact row (e.2.1 y hy)
/-- **`Room` fails at four levels on two slots or more, and at three levels,** for each rule that names such a batch with an attempt on any books. -/
theorem joined_no_room {ε} (xo : X.Ok ε) (ok : J.Ok C) {next : Books p → Turn p} {B b k a} (h : next B = .batch b k) (ha : a ∈ X.attempts b)
    (deep : J.Y.deep ≤ 4 ∧ 2 ≤ #(J.R.zone b) ∨ J.Y.deep ≤ 3) : ¬ J.Room C next := fun room => by
  obtain ⟨j, hj⟩ := card_pos.1 (show 0 < #(X.crew b) by have := xo.crews b; have := xo.holders.2.1; omega)
  have one : 1 ≤ #(J.R.zone b) := card_pos.2 ⟨_, ((ok.course.layout b).2 a ha).1⟩
  have all := room B b k h j _ (shaped_len b)
  rw [r.joined] at all
  exact few_levels_refuse _ b j _ (some_row ok.course ha hj) (deep.imp_right fun d => ⟨d, one⟩) all
/-- **The rule of the witnesses needs five levels,** if `f ≥ 1` and each batch has as many slots as its preparers allow. It names a batch among all holders on the empty books. -/
theorem joined_no_room_rule {ε} (xo : X.Ok ε) (h : Laid X) (ok : J.Ok C) (run : RunMet J.R) (f1 : 1 ≤ p.f) (deep : J.Y.deep ≤ 4) {k : ℕ} (one : 1 ≤ k) (msg : Books p → Bytes) :
    ¬ J.Room C (rule X k msg) := by
  have all : #(({} : Books p).active) = 3 * p.f + 1 := by simp [Books.active, xo.holders.1]
  have crew := (Rows.fresh_mem (B := {}) h (by rw [all, xo.holders.2.1]; omega)).2
  have zone := run.zone (Rows.fresh X {})
  rw [crew, all] at zone
  exact joined_no_room (B := {}) (b := Rows.fresh X {}) (k := 1) (a := 36 * Rows.fresh X {}) xo ok (if_neg fun c => by have := c.1; simp [Rows.serving] at this; omega)
    (by simp [h.attempts]) (.inl ⟨deep, by omega⟩)
open Passes.Giving in
/-- **At three levels or fewer, each case of `JoinedProgress` and `JoinedFoul` is a session with no list and no given attempt,** on all answers to all calls. -/
theorem joined_small_caps_no_list {ε} (xo : X.Ok ε) (ok : J.Ok C) (deep : J.Y.deep ≤ 3) {next : Books p → Turn p} (room : J.Room C next) (Z : J.Cheats C) (Q n : ℕ) :
    Leaves (fun r => r.1.lists = [] ∧ r.1.given = []) (Knit.together Z Q next n) := by
  have none' : ∀ B b a, next B = .batch b a → X.attempts b = [] := fun B b k e => by
    by_contra c
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ c
    exact joined_no_room xo ok e ha (.inr deep) room
  refine leaves_serve (P := fun B : Books p => B.lists = [] ∧ B.given = []) ?_ _
  refine Passes.Giving.leaves_bind (Passes.Giving.leaves_true _) fun k _ => ?_
  cases k with
  | none => exact ⟨rfl, rfl⟩
  | some k => exact leaves_mono (bare_session k Q next none' n ⟨rfl, rfl, rfl⟩) fun _ e => e.2

end RobustTables.Witness.Knitted
