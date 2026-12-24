import Graupel.Turns.Crew.Proof.Random
import Graupel.Turns.Whole.Proof.BarredPlan
/-! # Graupel with tokens: random functions in place of the two PRFs -/
noncomputable section
namespace Graupel.Turns.Whole.Barred
open Classical Function Common Common.Threshold Common.Hop
open Graupel.Proof.Text (via_twice map_twice)
open Crew (chance_routed lazy_aside)
variable {α P : Type} {E : Evaluator}
variable (F : Primitives E) (Z : Sizes) (C : Finset Party) (win : Goal (scheme F Z) α)

/-- The points that the run reads once each gate value names its pair. own is a direction or an approval. -/
inductive Point (P : Type)
  | own (x : P) | oracle (z : Graupel.Oracle) | mask (q : Mask) | gate (lo hi : Party) (view : Digest) (towards : Party)
  | pad (k : Party × Party) (i j : Party) (m : Masked) (x : Context) | coins (k : Party × Party) (i : Party) (s : Seed) (u : Use) (x : Context)
  | token (k : Party × Party) (i : Party) (s : Seed) (T : ℕ) (x : Context)
  | cover (k : Party × Party) (i j : Party) (g : Fin 9) (x : Context)
abbrev Point.Ans : Point P → Type
  | own _ | gate .. => Key | oracle z => z.Ans | mask _ => Opener | pad _ _ _ m _ => m.Pad | coins _ _ _ u _ => u.Coins
  | token _ _ _ T _ => Token T | cover _ _ _ g _ => Response g
def Point.dist : (c : Point P) → PMF c.Ans
  | own _ | gate .. => unif Key | oracle z => z.dist | mask _ => unif Opener
  | pad _ i j m x => PrfInput.dist (.pad i j m x) | coins _ i s u x => PrfInput.dist (.coins i s u x)
  | token k i s T x => PairCall.dist (k, .inr (.token i s T x)) | cover k i j g x => PairCall.dist (k, .inr (.pad i j g x))
def Point.ora : (z : Oracle) → Prog (Point P) Point.Ans z.Ans | .inl z => call (oracle z) | .inr q => call (mask q)
def Point.hidden : (c : PairCall) → Prog (Point P) Point.Ans c.Ans
  | (k, .inl (.pad i j m x)) => call (pad k i j m x) | (_, .inl (.gate lo hi v j')) => call (gate lo hi v j')
  | (k, .inl (.coins i s u x)) => call (coins k i s u x) | (k, .inr (.token i s T x)) => call (token k i s T x)
  | (k, .inr (.pad i j g x)) => call (cover k i j g x) | (_, .inr (.approvalKey _)) => pure (0 : Key)
def Point.problem : Point P → P ⊕ Whole.Cell
  | own x => .inl x | oracle z => .inr (.inl (.inl z)) | mask q => .inr (.inl (.inr q))
  | gate lo hi v j' => .inr (.inr ((lo, hi), .inl (.gate lo hi v j'))) | pad k i j m x => .inr (.inr (k, .inl (.pad i j m x)))
  | coins k i s u x => .inr (.inr (k, .inl (.coins i s u x))) | token k i s T x => .inr (.inr (k, .inr (.token i s T x)))
  | cover k i j g x => .inr (.inr (k, .inr (.pad i j g x)))
def Point.pair : Point Direction → PairCall ⊕ Oracle
  | own d => .inl ((d.lo, d.hi), .inr (.approvalKey d)) | oracle z => .inr (.inl z) | mask q => .inr (.inr q)
  | gate lo hi v j' => .inl ((lo, hi), .inl (.gate lo hi v j')) | pad k i j m x => .inl (k, .inl (.pad i j m x))
  | coins k i s u x => .inl (k, .inl (.coins i s u x)) | token k i s T x => .inl (k, .inr (.token i s T x))
  | cover k i j g x => .inl (k, .inr (.pad i j g x))
def Point.cell : Point Approval → Cells
  | own x => .inr (.inl (.piece (.approval x))) | oracle z => .inl (.inl z) | mask q => .inr (.inl (.base q))
  | gate lo hi v j' => .inr (.inl (.piece (.gate lo hi v j'))) | pad k i j m x => .inl (.inr (k, .inl (.pad i j m x)))
  | coins k i s u x => .inl (.inr (k, .inl (.coins i s u x))) | token k i s T x => .inl (.inr (k, .inr (.token i s T x)))
  | cover k i j g x => .inl (.inr (k, .inr (.pad i j g x)))
def pointed (own : Approval → Prog (Point P) Point.Ans Key) (A : Adversary F Z α) : Prog (Point P) Point.Ans Bool :=
  run F Z C win Point.ora (routed F C Point.ora Point.hidden fun _ _ => own) A
def byKey (x : Approval) : Prog (Point Direction) Point.Ans Key := (F.approve · x) <$> call (Point.own x.toDirection)

/-! ## Between the two problems -/
theorem pair_false (A : Adversary F Z α) : (pairPrf F false).chance (fun _ => (toPairPrf F Z C win).run A ()) =
    (lazy Point.dist (pointed F Z C win (byKey F) A) (fun _ => none) true).toReal := by
  rw [pairPrf, chance_routed, toPairPrf, playing_run, lazy_aside,
    ← Moment.tables.1 _ _ _ Point.Ans (Two PairCall.Ans Oracle.Ans) Point.dist _ Point.pair
      (fun | .own _ | .oracle _ | .mask _ | .gate .. | .pad .. | .coins .. | .token .. | .cover .. => id)
      (pointed F Z C win (byKey F) A) ?_ ?_]
  · simp only [pointed, run_via, routed_via]
    refine congrArg (fun p => (lazy _ p (fun _ => none) true).toReal) (Eq.trans (run_congr F Z C win _ (fun p x h => ?_) A)
      (congrArg (run F Z C win · _ A) (funext fun z => ?_)))
    swap; · cases z <;> rfl
    rcases x with (_ | _ | ⟨j, _ | _ | _⟩) | (_ | _ | ⟨j, _ | _ | _⟩ | ⟨j, ⟨⟨_, _, _, _⟩, _⟩⟩) <;> try rfl
    · obtain ⟨rfl, rfl⟩ := h; rfl
    · exact False.elim h
    · obtain ⟨rfl, rfl⟩ := h; rfl
  · intro a b h; cases a <;> cases b <;> simp_all [Point.pair]
  · intro c; cases c <;> exact PMF.map_id _
theorem approval_true (A : Adversary F Z α) : (approvalPrf F true).chance (fun _ => (toApprovalPrf F Z C win).run A ()) =
    (lazy Point.dist (pointed F Z C win (byKey F) A) (fun _ => none) true).toReal := by
  have e := chance_routed (R := fun _ : Approval => Key) (fun _ : Direction => unif Key)
    (fun x => (F.approve · x) <$> call x.toDirection) ((toApprovalPrf F Z C win).run A ())
  simp only [map_twice] at e
  rw [approvalPrf, e, toApprovalPrf, playing_run, lazy_aside,
    ← Moment.tables.1 _ _ _ Point.Ans (Two (fun _ => Key) Whole.Cell.Ans) Point.dist _ Point.problem
      (fun | .own _ | .oracle _ | .mask _ | .gate .. | .pad .. | .coins .. | .token .. | .cover .. => id)
      (pointed F Z C win (byKey F) A) ?_ ?_]
  · simp only [pointed, run_via, routed_via]
    refine congrArg (fun p => (lazy _ p (fun _ => none) true).toReal) (Eq.trans (run_congr F Z C win _ (fun p x h => ?_) A)
      (congrArg (run F Z C win · _ A) (funext fun z => ?_)))
    swap; · cases z <;> rfl
    rcases x with (_ | _ | ⟨j, _ | _ | _⟩) | (_ | _ | ⟨j, _ | _ | _⟩ | _) <;> try rfl
    · obtain ⟨rfl, rfl⟩ := h; rfl
    · exact False.elim h
  · intro a b h; cases a <;> cases b <;> simp_all [Point.problem]
  · intro c; cases c <;> exact PMF.map_id _

/-! ## After the second problem -/
theorem approval_false (A : Adversary F Z α) : (approvalPrf F false).chance (fun _ => (toApprovalPrf F Z C win).run A ()) =
    (lazy Point.dist (pointed F Z C win (fun x => call (Point.own x)) A) (fun _ => none) true).toReal := by
  rw [approvalPrf, chance_routed, toApprovalPrf, playing_run, lazy_aside,
    ← Moment.tables.1 _ _ _ Point.Ans (Two (fun _ => Key) Whole.Cell.Ans) Point.dist _ Point.problem
      (fun | .own _ | .oracle _ | .mask _ | .gate .. | .pad .. | .coins .. | .token .. | .cover .. => id)
      (pointed F Z C win (fun x => call (Point.own x)) A) ?_ ?_]
  · simp only [pointed, run_via, routed_via]
    refine congrArg (fun p => (lazy _ p (fun _ => none) true).toReal) (Eq.trans (run_congr F Z C win _ (fun p x h => ?_) A)
      (congrArg (run F Z C win · _ A) (funext fun z => ?_)))
    swap; · cases z <;> rfl
    rcases x with (_ | _ | ⟨j, _ | _ | _⟩) | (_ | _ | ⟨j, _ | _ | _⟩ | _) <;> try rfl
    · obtain ⟨rfl, rfl⟩ := h; rfl
    · exact False.elim h
  · intro a b h; cases a <;> cases b <;> simp_all [Point.problem]
  · intro c; cases c <;> exact PMF.map_id _
theorem pointed_tabled (aim : Aim F Z α) (A : Adversary F Z α) :
    (lazy Point.dist (pointed F Z C aim.goal (fun x => call (Point.own x)) A) (fun _ => none) true).toReal =
      (tabled F Z C aim false).chance A := by
  erw [tabled, gameOf, chance_on]
  rw [← Moment.tables.1 _ _ _ Point.Ans Cells.Ans Point.dist Cells.dist Point.cell
      (fun | .own _ | .oracle _ | .mask _ | .gate .. | .pad .. | .coins .. | .token .. | .cover .. => id)
      (pointed F Z C aim.goal (fun x => call (Point.own x)) A) ?_ ?_]
  · simp only [pointed, run_via, routed_via]
    refine congrArg (fun p => (lazy _ p (fun _ => none) true).toReal) (Eq.trans (b := run F Z C aim.goal oracles (answers F C false) A) ?_ ?_)
    · refine Eq.trans (congrArg (run F Z C aim.goal · _ A) (funext fun z => ?_)) (run_congr F Z C aim.goal oracles (fun p x h => ?_) A)
      · cases z <;> rfl
      rcases x with (_ | _ | ⟨j, _ | _ | ⟨_, _, u, _⟩⟩) | (_ | _ | ⟨j, _ | _ | _⟩ | _) <;>
        first | rfl | exact False.elim h | (cases u <;> rfl)
    · simp only [run, Aim.goal, via_twice, via_call]; rfl
  · intro a b h; cases a <;> cases b <;> simp_all [Point.cell]
  · intro c; cases c <;> exact PMF.map_id _

theorem random_functions : Random := fun _ F Z C _ aim A => by
  have a := le_pair F Z C aim.goal (fun a g g' e => by simp only [Aim.goal, e]) A
  have b := (pair_false F Z C aim.goal A).trans (approval_true F Z C aim.goal A).symm
  have c := (approval_false F Z C aim.goal A).trans (pointed_tabled F Z C aim A)
  have d := le_abs_self ((pairPrf F true).chance (fun _ => (toPairPrf F Z C aim.goal).run A ()) -
    (pairPrf F false).chance fun _ => (toPairPrf F Z C aim.goal).run A ())
  have e := le_abs_self ((approvalPrf F true).chance (fun _ => (toApprovalPrf F Z C aim.goal).run A ()) -
    (approvalPrf F false).chance fun _ => (toApprovalPrf F Z C aim.goal).run A ())
  unfold advPairPrf advApprovalPrf advantage
  linarith
end Graupel.Turns.Whole.Barred
