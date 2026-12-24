import Graupel.Proof.TwoWholeWideJoinClose
import Graupel.Proof.TwoWholeWideJoinMoment
import Graupel.Proof.TwoWholeWideJoinPass
import Graupel.Proof.UpMoreSign
import Graupel.Proof.WholeWideJoinEnds
open Graupel.Proof.Commit Graupel.Proof.Sign Graupel.Reductions
namespace Graupel.Proof.Two.Up
export Graupel.Proof.Up (Draws Keys Table fin_on first_on first_under law_side steer val_via)
end Graupel.Proof.Two.Up
namespace Graupel.Proof.Two.Whole.Wide.Ground
export Graupel.Proof.Whole.Wide.Ground (avg_and leaves_any leaves_pure)
end Graupel.Proof.Two.Whole.Wide.Ground
namespace Graupel.Proof.Two.Whole.Wide
export Graupel.Proof.Whole.Wide (Lowers)
end Graupel.Proof.Two.Whole.Wide
noncomputable section
namespace Graupel.Proof.Two.Whole.Wide.Ground
open Classical Finset Function Common Graupel.Proof.Two.Up
open Graupel.Proof.Games
open Common.Hop (val once)
open Common (Game)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Sign (Top Caps)
open Graupel.Proof.Two.Sign (Engine)
open Graupel.Proof.Up.Held (Ends added)
open Graupel.Proof.Two.Up.Held (Rosters Look Disks)
open scoped ENNReal
variable {E : Sign.Engine} {S : Up.Setup E} {C : Caps} {α β : Type}

theorem kept {G : Ground C S} {s w} (nm : Names) (z : G.Inv s w) : ∀ x, G.Kept w s x
  | .ora _ => kept_ora z _ | .b1 .. => kept_b1 z | .b2 .. => kept_b2 z | .b3 .. => kept_b3 z | .bind .. => kept_bind z
  | .b4 .. => kept_b4 z | .ready .. => kept_ready z | .w1 .. => kept_w1 z | .opens .. => kept_opens nm z | .steer .. => kept_steer z nm
  | .tell .. => kept_tell nm z | .close .. => kept_close nm z | .pass _ => kept_pass z _
theorem answer_log (R : Rosters S) (N T) (x : Call C S) (s : Memory S) : Leaves (fun r => s.log ⊆ r.2.log) (answer R N T x s) := by
  have same := List.Subset.refl s.log
  have pass (x : Pass S) : Leaves (fun r => s.log ⊆ r.2.log) (if s.e.isSome then (fun y => (some y, s)) <$> op (C := C) (.pass x)
      else pure (none, s)) := by split_ifs; exacts [leaves_map _ fun _ => same, same]
  cases x
  case pass x =>
    rcases x with e | q | ⟨p, ρ⟩
    exacts [by rw [answer]; split_ifs; exacts [leaves_map _ fun _ => same, same], pass (.hand q), pass (.list p ρ)]
  all_goals rw [answer]
  · exact leaves_map _ fun _ => same
  · split_ifs; exacts [leaves_map _ fun y => by cases y <;> exact same, same]
  · split; split_ifs; exacts [leaves_map _ fun _ => same, same, same]
  · split
    · refine leaves_any _ fun y => ?_
      cases y; exacts [same, leaves_any _ fun _ => leaves_any _ fun _ => leaves_pure (by split_ifs <;> exact same)]
    · exact same
  · refine leaves_pure ?_; split; split_ifs; exacts [same, same, same]
  · split; split; exacts [leaves_map _ fun y => by cases y <;> exact same, same, same]
  · refine leaves_pure ?_; split; split_ifs; exacts [same, same, same]
  · split; split_ifs; exacts [leaves_map _ fun _ => List.subset_cons_self .., same, same]
  · split; exacts [leaves_map _ fun _ => same, same]
  · split
    · refine leaves_any _ fun y => ?_
      cases y <;> dsimp only
      · exact same
      · generalize steer asking T.A _ _ = p; exact leaves_map _ fun _ => same
    · exact same
  · split; exacts [leaves_map _ fun _ => same, same]
  · split; exacts [leaves_map _ fun _ => same, same]
abbrev empty (e : Option E.sub.R) : Memory S := ⟨e, 0, fun _ => .none, 0, fun _ _ => .new, []⟩
abbrev early (e : E.sub.R) : Late C S := ⟨.start _, 0, [], 0, 0, fun _ _ => none, fun _ _ _ => none, e, fun _ => none, []⟩
def world (e : E.sub.R) (d : Disks S) : World C S := ⟨early e, fun _ => none, [], fun _ _ => none, .start, [], 0, d⟩
theorem inv_start (G : Ground C S) (x a) : G.Inv (empty (some G.e)) (world G.e (G.R.targets.shared x a).2) :=
  ⟨⟨nofun, nofun, by simp [Wide.opened]⟩, ⟨⟨nofun, nofun⟩, nofun, nofun⟩,
    ⟨fun _ => trivial, fun _ _ => trivial, fun _ _ => rfl, Nat.zero_le _, by simp [world, Run.size], rfl, nofun, nofun⟩,
    ⟨rfl, fun _ _ ⟨⟨k, m⟩, a⟩ => (nomatch a k m), fun _ _ _ _ _ _ ⟨⟨k, m⟩, a⟩ => (nomatch a k m)⟩, ⟨fun _ _ _ => rfl, nofun, nofun⟩,
    ⟨fun _ _ ⟨k, m⟩ f => (nomatch f k m), fun _ e => (e rfl).elim, nofun, Nat.zero_le _, nofun⟩, ⟨.nil, nofun⟩,
    rfl, fun _ _ _ => by simp [world, Offsets.Setting.shared], nofun⟩

variable (R : Rosters S) (N : Links S) (g : (z : Cells C E) → z.Ans S) (H : ℕ) (look : Look S α β) (v : Ends E β)
abbrev tops (z : Sign.Top) : z.Ans E := g (.inr (.inl (.inl z)))
def verdict (o : α) (κ : Keys E) (d : Store S) (l : List Bytes) : PMF Bool := fixed (tops g)
  (v (look o (fun r name i => (d.2.disk r name i).map (· - R.targets.ell r i • S.whole κ)) (added κ.table d.1.e)) κ.table.pk l)
theorem left_fin (o) (t : Left C S) : (leftBox R N g H look v).fin o t = if (R.Short t.1.1 (added t.1.1.table t.1.2.1.1.e) ∧
    t.1.2.1.1.lists ≤ H ∧ (Wide.opened N o.2).ncard ≤ C.tries) ∧ ¬ Dead R N t then
      verdict R g look v o.1 t.1.1 t.1.2.1 (signedMus R o.2) true else 0 := by
  refine (val_map ..).trans ((val_map ..).trans ((val_via (fun _ _ => law_side ..) ..).trans ?_))
  have fin (b P) : (padded R N).fin b P = PMF.pure (b && decide (Up.Pad.Clear (pads R N) P.1)) true := fin_on ..
  simp only [fin, Bool.and_assoc, avg_and]
  exact if_congr (by simp [Dead, and_assoc]) rfl rfl
theorem right_fin (o) (t : Right C S) : (rightBox R N g H look v).fin o t = if (R.Short t.2.1.1 (added t.2.1.1.table t.2.1.2.1.e) ∧
    t.2.1.2.1.lists ≤ H) ∧ t.2.2.Nodup then verdict R g look v o.1 t.2.1.1 t.2.1.2 t.2.1.2.1.t.mus true else 0 := by
  refine (val_pure ..).trans ((val_map ..).trans ((val_via (fun _ _ => law_side ..) ..).trans ?_))
  have fin (b) (l : List Draws) : (drawn g).fin b l = PMF.pure (b && @decide l.Nodup (propDecidable _)) true := fin_on ..
  refine (congrArg _ (funext fun b => fin _ _)).trans ?_
  simp only [Bool.and_assoc, avg_and]
  exact if_congr (by simp [and_assoc]) rfl rfl
theorem fin_le (low : Lowers v) (o κ e b b' n t t' d W P T l rd) (sub : Up.Tries.mus t' ⊆ signedMus R o.2) (nd : rd.Nodup) :
    (leftBox R N g H look v).fin o ((κ, (⟨e, b, n, t⟩, d), W), P) ≤
      (rightBox R N g H look v).fin o ((T, l), (κ, ⟨e, b', n, t'⟩, d), rd) := by
  refine (left_fin ..).trans_le (le_of_le_of_eq ?_ (right_fin ..).symm)
  split_ifs with c c'
  exacts [low _ _ _ _ _ sub, (c' ⟨⟨c.1.1, c.1.2.1⟩, nd⟩).elim, zero_le, le_rfl]
def leftGame := (leftBox R N g H look v).under (Reductions.control R N C α) fun e => e.elim
def rightGame := (rightBox R N g H look v).under (Reductions.control R N C α) fun e => e.elim
abbrev left₀ (κ : Keys E) (d : Disks S) : Left C S := ((κ, (.start, d), .start _, fun _ => none), [], fun _ _ => none)
abbrev right₀ (T : Table E) (κ : Keys E) (d : Disks S) : Right C S := ((T, early 0), (κ, .start, d), [])
theorem start_table {κ : Keys E} (h : κ ∈ (fixed (tops g) (start E)).support) :
    Up.Sums.tableOf (tops g) κ.table.toPublic = κ.table := by
  simp only [start, sample, call, bind, pure, Prog.bind, fixed, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at h
  obtain ⟨_, -, _, -, _, -, _, -, _, -, _, -, _, -, rfl⟩ := h
  rfl
theorem left_first (F) : avg (leftGame R N g H look v).first F = avg (fixed (tops g) (start E)) fun κ => avg (unif _) fun a =>
    let y := R.targets.shared (S.whole κ) a; F ((κ.table.toPublic, y.1), (κ.table, empty none), left₀ κ y.2) := by
  refine (first_under ..).trans ((first_under ..).trans ((congrArg (avg · _) (first_on ..)).trans ((avg_pure ..).trans ?_)))
  refine (val_bind ..).trans ((val_via (fun _ _ => law_side ..) ..).trans (congrArg _ (funext fun κ => ?_)))
  exact (val_bind ..).trans ((val_sample ..).trans (congrArg _ (funext fun a => (val_pure ..).trans (val_pure ..))))
theorem right_first (F) : avg (rightGame R N g H look v).first F = avg (fixed (tops g) (start E)) fun κ => avg (unif _) fun a =>
    let y := R.targets.shared (S.whole κ) a; let T := Up.Sums.tableOf (tops g) κ.table.toPublic
    F ((T.toPublic, y.1), (T, empty none), right₀ T κ y.2) := by
  refine (first_under ..).trans ((first_under ..).trans ((first_under ..).trans ((congrArg (avg · _) (first_on ..)).trans
    ((avg_pure ..).trans ?_))))
  refine (val_bind ..).trans ((val_via (fun _ _ => law_side ..) ..).trans (congrArg _ (funext fun κ => ?_)))
  refine (val_bind ..).trans ((val_sample ..).trans (congrArg _ (funext fun a => (val_pure ..).trans ?_)))
  have read (z : Sign.Top) (s) (F : z.Ans E → _ → ℝ≥0∞) : Hop.val (PR ⟨R, N, g, κ, 0⟩) F (call (Sum.inl (Held.Ask.sum (.ora z) 0 0))) s =
      F (tops g z) s := ora_any ..
  exact (val_bind ..).trans ((read ..).trans ((val_bind ..).trans ((read ..).trans ((val_bind ..).trans ((read ..).trans
    ((val_pure ..).trans (val_pure ..)))))))
end Graupel.Proof.Two.Whole.Wide.Ground
