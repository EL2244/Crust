import Graupel.Turns.Keys.Proof.Tokens.Outer
import Graupel.Turns.Whole.Proof.BarredRandom
/-! # After key generation, Graupel with tokens: random functions in place of the two PRFs -/
noncomputable section
namespace Graupel.Turns.Keys.WithTokens.Upper
open Classical Function Common Common.Threshold Common.Hop
open Graupel.Proof.Text (via_twice map_twice)
open Graupel.Turns.Crew (Approval Direction chance_routed lazy_aside)
open Graupel.Turns.Whole (Answers Paired PairCall pairPrf approvalPrf hosting_step routed_via)
open Graupel.Turns.Whole.Barred (Point Cells Aim byKey oracles answers)
open Graupel.Turns.Keys.FormZero
open Graupel.Tamper.Release (Opens)
variable {Q α P : Type} {R : Q → Type} {E : Evaluator} (F : Whole.Primitives E) (Z : Whole.Sizes) (o : Origin) (C : Finset Party)
  (win : Whole.Pass.Aim F Z α)

theorem run_congr (ora : (z : Whole.Oracle) → Prog Q R z.Ans) {answer answer' : Answers E R}
    (h : ∀ p x, Paired p.id x → answer p x = answer' p x) (A) :
    run F Z o C Opens win ora answer A = run F Z o C Opens win ora answer' A := by
  refine congrArg (Runs.run _ o C ora () · _ _ _ _ A) (funext fun x => funext fun ⟨g, u⟩ => ?_)
  rcases x with z | ⟨i, r, x⟩ | i | ⟨_, x⟩
  · rfl
  · rw [hosting_step, hosting_step]
    cases e : Whole.input Z (g.state i : Whole.State E).secrets x with
    | none => rfl
    | some y =>
      have := (Whole.paired_step Z (g.state i) r y).via_eq (h _)
      simp only [Option.elim, Whole.stepping, this]; rfl
  · rfl
  · exact x.elim
theorem approval_run (A : Caller F Z o α) : (toApprovalPrf F Z o C win).run A () = aside Whole.Cell.dist
    (run F Z o C (R := Two (fun _ : Approval => Key) Whole.Cell.Ans) Opens win (fun z => call (Sum.inr (Sum.inl z)))
      (Whole.routed F C (fun z => call (Sum.inr (Sum.inl z))) (fun c => call (Sum.inr (Sum.inr c))) fun _ _ x => call (Sum.inl x)) A) :=
  Runs.playing_run ..
def pointed (own : Approval → Prog (Point P) Point.Ans Key) (A : Caller F Z o α) : Prog (Point P) Point.Ans Bool :=
  run F Z o C Opens win Point.ora (Whole.routed F C Point.ora Point.hidden fun _ _ => own) A

/-! ## Between the two problems -/
theorem pair_pointed (A : Caller F Z o α) : (pairPrf F false).chance (fun _ => (toPairPrf F Z o C win).run A ()) =
    (lazy Point.dist (pointed F Z o C win (byKey F) A) (fun _ => none) true).toReal := by
  rw [pairPrf, chance_routed, pair_run, lazy_aside,
    ← Moment.tables.1 _ _ _ Point.Ans (Two PairCall.Ans Whole.Oracle.Ans) Point.dist _ Point.pair
      (fun | .own _ | .oracle _ | .mask _ | .gate .. | .pad .. | .coins .. | .token .. | .cover .. => id)
      (pointed F Z o C win (byKey F) A) ?_ ?_]
  · simp only [pointed, run_via, routed_via]
    refine congrArg (fun p => (lazy _ p (fun _ => none) true).toReal) (Eq.trans (run_congr F Z o C win _ (fun p x h => ?_) A)
      (congrArg (run F Z o C Opens win · _ A) (funext fun z => ?_)))
    swap; · cases z <;> rfl
    rcases x with (_ | _ | ⟨j, _ | _ | _⟩) | (_ | _ | ⟨j, _ | _ | _⟩ | ⟨j, ⟨⟨_, _, _, _⟩, _⟩⟩) <;> try rfl
    · obtain ⟨rfl, rfl⟩ := h; rfl
    · exact False.elim h
    · obtain ⟨rfl, rfl⟩ := h; rfl
  · intro a b h; cases a <;> cases b <;> simp_all [Point.pair]
  · intro c; cases c <;> exact PMF.map_id _
/-- The reduction to the PRF for approvals, when r answers its calls on the points of P. -/
theorem approval_pointed (r : (x : Approval) → Prog P (fun _ => Key) Key) (A : Caller F Z o α) :
    lazy (fun _ => unif Key) (((toApprovalPrf F Z o C win).run A ()).via r) (fun _ => none) =
      lazy Point.dist (pointed F Z o C win (fun x => (r x).via fun y => call (Point.own y)) A) fun _ => none := by
  rw [approval_run, lazy_aside, ← Moment.tables.1 _ _ _ Point.Ans (Two (fun _ => Key) Whole.Cell.Ans) Point.dist _ Point.problem
      (fun | .own _ | .oracle _ | .mask _ | .gate .. | .pad .. | .coins .. | .token .. | .cover .. => id) (pointed ..) ?_ ?_]
  · simp only [pointed, run_via, routed_via, via_twice]
    refine congrArg (lazy _ · _) (Eq.trans (run_congr F Z o C win _ (fun p x h => ?_) A)
      (congrArg (run F Z o C Opens win · _ A) (funext fun z => ?_)))
    swap; · cases z <;> rfl
    rcases x with (_ | _ | ⟨j, _ | _ | _⟩) | (_ | _ | ⟨j, _ | _ | _⟩ | _) <;> try rfl
    · obtain ⟨rfl, rfl⟩ := h; rfl
    · exact False.elim h
    · simp only [Whole.routed, via_call]; rfl
  · intro a b h; cases a <;> cases b <;> simp_all [Point.problem]
  · intro c; cases c <;> exact PMF.map_id _
theorem approval_true (A : Caller F Z o α) : (approvalPrf F true).chance (fun _ => (toApprovalPrf F Z o C win).run A ()) =
    (lazy Point.dist (pointed F Z o C win (byKey F) A) (fun _ => none) true).toReal := by
  have e := chance_routed (R := fun _ : Approval => Key) (fun _ : Direction => unif Key)
    (fun x => (F.approve · x) <$> call x.toDirection) ((toApprovalPrf F Z o C win).run A ())
  simp only [map_twice] at e
  rw [approvalPrf, e, approval_pointed]; rfl
theorem approval_false (A : Caller F Z o α) : (approvalPrf F false).chance (fun _ => (toApprovalPrf F Z o C win).run A ()) =
    (lazy Point.dist (pointed F Z o C win (fun x => call (Point.own x)) A) (fun _ => none) true).toReal := by
  rw [approvalPrf, chance_routed, approval_pointed]; rfl
theorem pointed_tabled (aim : Aim F Z α) (A : Caller F Z o α) :
    (lazy Point.dist (pointed F Z o C (fun _ => aim.goal) (fun x => call (Point.own x)) A) (fun _ => none) true).toReal =
      (Barred.tabled F Z o C aim false).chance A := by
  refine Eq.trans ?_ (Barred.chance_gameOf ..).symm
  rw [← Moment.tables.1 _ _ _ Point.Ans Cells.Ans Point.dist Cells.dist Point.cell
      (fun | .own _ | .oracle _ | .mask _ | .gate .. | .pad .. | .coins .. | .token .. | .cover .. => id) (pointed ..) ?_ ?_]
  · simp only [pointed, run_via, routed_via]
    refine congrArg (fun p => (lazy _ p (fun _ => none) true).toReal)
      (Eq.trans (b := run F Z o C Opens (fun _ => aim.goal) oracles (answers F C false) A) ?_ ?_)
    · refine Eq.trans (congrArg (run F Z o C Opens _ · _ A) (funext fun z => ?_)) (run_congr F Z o C _ oracles (fun p x h => ?_) A)
      · cases z <;> rfl
      rcases x with (_ | _ | ⟨j, _ | _ | ⟨_, _, u, _⟩⟩) | (_ | _ | ⟨j, _ | _ | _⟩ | _) <;>
        first | rfl | exact False.elim h | (cases u <;> rfl)
    · refine congrArg (Runs.run _ o C _ () _ _ · _ _ A) (?_ : _ = fun a _ s => Whole.Barred.verdict F Z aim a s.1.log)
      funext a l g
      simp only [judge, Aim.goal, via_twice, via_call]; rfl
  · intro a b h; cases a <;> cases b <;> simp_all [Point.cell]
  · intro c; cases c <;> exact PMF.map_id _
end Upper
open Common Upper in
theorem Barred.random : Barred.Random := fun _ F Z o C _ aim A => by
  have a := le_pair F Z o C (fun _ => aim.goal) (fun _ a g g' e => by simp only [Whole.Barred.Aim.goal, e]) A
  have b := (pair_pointed F Z o C (fun _ => aim.goal) A).trans (approval_true F Z o C _ A).symm
  have c := (approval_false F Z o C (fun _ => aim.goal) A).trans (pointed_tabled F Z o C aim A)
  have d := le_abs_self ((Whole.pairPrf F true).chance (fun _ => (toPairPrf F Z o C fun _ => aim.goal).run A ()) -
    (Whole.pairPrf F false).chance fun _ => (toPairPrf F Z o C fun _ => aim.goal).run A ())
  have e := le_abs_self ((Whole.approvalPrf F true).chance (fun _ => (toApprovalPrf F Z o C fun _ => aim.goal).run A ()) -
    (Whole.approvalPrf F false).chance fun _ => (toApprovalPrf F Z o C fun _ => aim.goal).run A ())
  unfold advantage
  linarith
end Graupel.Turns.Keys.WithTokens
