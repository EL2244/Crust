import Graupel.Turns.Keys.Strong.Proof.Zero.CrossingHops
import Graupel.Turns.Keys.Strong.Proof.Zero.CrossingRead
/-! # After key generation, the strong forms of form 0 by turns: from the first game on random functions to the last -/
noncomputable section
namespace Graupel.Turns.Keys.Strong.Zero
open Classical Function Common Common.Threshold Common.Hop
open Graupel.Turns.Crew (Sizes Cells Here Conf oraCell)
open Graupel.Turns.Crew.Pass (Noted Host tabledHost)
open Graupel.Release.Marks.Up (pointVal spot)
open Graupel.Proof.Text (via_twice leaves_then leaves_via)
open FormZero (aware)
variable {E : Evaluator} {F : Crew.Primitives E} {Z : Sizes} {σ : Type}

/-! ## The goals read the hash and the listed points alone -/
theorem wins_congr {t t' : (z : Graupel.Oracle) → z.Ans} {w : Log (Crew.scheme F Z)} (hash : ∀ y, t (.H y) = t' (.H y))
    (same : ∀ q ∈ spots w, t q.oracle = t' q.oracle) (l form a) : Wins F Z t l w form a = Wins F Z t' l w form a := by
  have point {c run u y n S m rid view A} (ev : .step c run (.inr (.openers u)) y n ∈ w.events)
      (one : openedAt F Z w c run = some (S, m, rid, view, A)) (B μ b a) : pointVal t B μ A rid b u a = pointVal t' B μ A rid b u a := by
    have e (j) : t (.wCommit rid a j ((u a j).getD 0)) = t' (.wCommit rid a j ((u a j).getD 0)) :=
      same (rid, a, j, (u a j).getD 0) (List.mem_flatMap.2 ⟨_, ev, by
        simp only [spotsAt, one, Option.elim]
        exact List.mem_map.2 ⟨(a, j), List.mem_product.2 ⟨List.mem_finRange _, List.mem_finRange _⟩, rfl⟩⟩)
    simp only [pointVal, Mirror.openVal, e, hash]
    exact congrArg _ (funext fun _ => congrArg (Option.map _ <| firstGood ·)
      (funext fun _ => congrArg (fun y : Out => sampleInBall (t' (.H (take 48 y)))) (hash _)))
  have picks (h msg p) : Picks F Z t l w h msg p = Picks F Z t' l w h msg p := by
    simp only [Picks, hash]
    refine propext ⟨?_, ?_⟩ <;> rintro ⟨c, run, u, x, n, ev, S, rid, view, A, b, a, one, two, least, ex, e⟩ <;>
      refine ⟨c, run, u, x, n, ev, S, rid, view, A, b, a, one, two, least, ex, ?_⟩
    exacts [point ev one .. ▸ e, (point ev one ..).symm ▸ e]
  cases form <;> simp only [Wins, spot, picks, hash]
/-- The hash answers calls of H, and the list answers calls for commitments to w. -/
def lookup (T : Answers) : (z : Crew.Oracle) → Prog Bytes (fun _ => Out) z.Ans
  | .inl (.H y) => call y
  | .inl (.wCommit rid a j r) => pure (((T.find? (·.1 = (rid, a, j, r))).map (·.2)).getD (0, 0))
  | z => pure (Crew.Oracle.dist z).support_nonempty.some
variable (F Z) in
def aim (form : Form) : Crew.Aim F Z ((Listed × Answers) × Noted) := fun y w => (goal F Z form y.2 y.1.1
  ⟨w, fun i => (⟨⟨i, 0, 0, w.pub, 0, 0, fun _ => 0⟩, fun _ => .idle, fun _ => none⟩ : State E), ()⟩).via (lookup y.1.2)
theorem verdict_aim (form g a l) (c : Conf F Z) : fixed g (Crew.verdict F Z (aim F Z form) ((a, answers g c.log), l) c.log) =
    fixed g (deciding F Z (goal F Z form) a l c) := by
  let route (z) := (lookup (answers g c.log) z).via fun y => oraCell (.H y)
  rw [Crew.verdict, aim, via_twice, deciding, fixed_map, fixed_map,
    fixed_goal F Z l (t := fun z => g (.inl (.inl z))) (ora := Crew.oracles) fun _ => rfl,
    fixed_goal F Z l (t := fun z => eval g (route (.inl z))) (ora := route) fun z => by cases z <;> rfl]
  refine congrArg (fun p => PMF.map _ (PMF.pure p)) (wins_congr (t := fun z => eval g (route (.inl z)))
    (t' := fun z => g (.inl (.inl z))) (fun _ => rfl) (fun q m => ?_) ..)
  show (((answers g c.log).find? (·.1 = q)).map (·.2)).getD (0, 0) = _
  obtain ⟨y, e⟩ := Option.isSome_iff_exists.1 ((List.find?_isSome (xs := answers g c.log) (p := fun y => decide (y.1 = q))).2
    ⟨_, List.mem_map_of_mem m, decide_eq_true rfl⟩)
  obtain ⟨q', -, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some e)
  obtain rfl : q' = q := by simpa using List.find?_some e
  rw [e]; rfl

/-! ## The log grows by the replies -/
theorem logs_hosting {Q : Type} {R : Q → Type} (ora act x) (s : Conf F Z × σ) :
    Leaves (fun r => r.2.1.log.events = added' x r.1 ++ s.1.log.events) (Crew.hosting (R := R) F Z ora act x s) := by
  obtain ⟨g, u⟩ := s
  rcases x with z | ⟨i, n, x⟩ | i | ⟨_, x⟩
  · exact leaves_map _ fun _ => rfl
  · rw [Crew.hosting_step]
    split_ifs
    exacts [leaves_map _ fun _ => rfl, rfl]
  · rfl
  · exact x.elim
theorem logs_aware {h : Host F Z Crew.Cells.Ans σ}
    (logs : ∀ x s, Leaves (fun r => r.2.1.log.events = added' x r.1 ++ s.1.log.events) (h x s)) (x s) :
    Leaves (fun r => r.2.1.log.events = added' x r.1 ++ s.1.log.events) (aware h x s) := by
  obtain ⟨g, u, b, l⟩ := s
  rcases x with (_ | _) | _ | _ | _ <;> cases b <;> first
    | exact leaves_then (leaves_via (logs _ (g, u)) _) fun _ v => v | exact leaves_map _ fun _ => rfl
theorem crossing : Crossing := fun form _ F Z o C A qH M h => by
  refine le_of_eq_of_le (chance_reading C _ _ _ _ (FormZero.judged F Z (aim F Z form)) (logs_hosting _ _) (fun _ _ _ => rfl)
    (fun g a l s => congrArg (· true) (verdict_aim ..)) A).symm
    ((Hops.across C (aim F Z form) (bounded_reading C h)).trans_eq (congrArg₂ (· + ·) ?_ rfl))
  refine chance_reading C _ _ _ _ _ (logs_aware (logs_hosting _ _)) ?_ (fun g a l s => ?_) A
  · rintro g z ⟨c, u, _ | _, l⟩ <;> rfl
  · rw [Crew.Ghost.last]
    split_ifs
    exacts [by rw [via_self, verdict_aim], rfl]
end Graupel.Turns.Keys.Strong.Zero
