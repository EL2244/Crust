import ExactSeeds.Robust.Proof.Join.CountsEngine
import ExactSeeds.Robust.Statement.JoinDesk
/-! # The offers that one call of the simulated batches makes -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof.Counting
open Classical Finset Function Common Setup
open SlotBatch.Joined.Proof (chains advCost askCost spent_user spent_middle spent_preparing)
open SlotBatch.Joined.Proof.Spent
open RobustTools (Extra)

variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {h : J.D.Sound} {Q : Type} {R : Q → Type} {c : Q → ℕ} {k : ℕ}
  {back : J.Back h Q R}
variable (c k back) in
/-- An offer costs at most `k`, and the other steps behind the values cost nothing. -/
structure Cheap : Prop where
  offer : ∀ y, (back.offer y).Spent c k
  go : ∀ g y B, (back.go g y B).Spent c 0
  spoil : ∀ rid B v, (back.spoil rid B v).Spent c 0
/-- The simulators keep the budget of the order of acts. -/
theorem pays_layers (x : J.extra.Call) (w : J.Inner' h) {m : ℕ} (r : Room w.sim.1.runs m) :
    Pays (Sum.elim (fun _ => 0) askCost) (fun y m' => Room y.1.2.1.runs m' ∧ (Starts x → Room w.sim.1.runs m')) (layers x w)
      (batchCost x + m) := by
  unfold layers
  dsimp only
  refine Pays.serve (c := Sum.elim (Sum.elim (fun _ => 0) advCost) fun _ => 0)
    (P := fun (y : Extra.Call.Ans J.extra x × J.extra.Mem × J.extra.Sim) m' => Room y.2.1.runs m' ∧ (Starts x → Room w.sim.1.runs m'))
    (fun y s => ?_)
    (pays_front (fun _ => ?_) (costs_simulator fun _ => ?_) (fun z => ?_) x w.sim r) _
  · rcases y with (y | y) | z
    · exact map (call' le_rfl)
    · exact map (via (fun _ => call' le_rfl) (spent_middle y s.1))
    · refine map ?_
      simp only [keeps]
      split
      exacts [trivial, map (sample' _)]
  · exact call' le_rfl
  · exact call' le_rfl
  · exact call' (by cases z <;> simp [advCost, chains])
variable (K : Cheap c k back)
include K
theorem spent_answers (ends z d) : (answers back ends z d).Spent c (k * chains z) := by
  unfold answers
  split
  · trivial
  · refine map ?_
    cases z
    case chain =>
      simp only [fresh]
      split
      · exact last (mono (K.offer _) (Nat.mul_one k).ge) fun _ _ => trivial
      · exact map (sample' _)
    all_goals exact map (sample' _)
theorem spent_base (ends want x d) : (base back ends want x d).Spent c (k * Sum.elim (fun _ => 0) askCost x) := by
  have run {α : Type} {p : Prog J.E.Hash (SeedEngine.Setting.Hash.Ans J.E) α} {n} (hp : p.Spent chains n) (s) :
      (p.serve (answers back ends) s).Spent c (k * n) := serve (spent_answers K ends) (scale k hp) s
  rcases x with x | x
  · exact map (run (map (spent_user ..)) _)
  cases x
  case draw rid z named gives =>
    simp only [base]
    split
    · refine ite (last ?_ fun _ => first (K.go ..) fun _ => trivial) trivial
      cases want.filter _
      exacts [mono (K.offer _) (Nat.mul_one k).ge, trivial]
    · trivial
  case spoil rid =>
    simp only [base]
    split
    · exact ite (first (K.spoil ..) fun _ => map (run (spent_preparing (.spoil rid) _ fun _ _ _ _ h => by cases h) _))
        (map (run (spent_preparing (.spoil rid) _ fun _ _ _ _ h => by cases h) _))
    · exact map (run (spent_preparing (.spoil rid) _ fun _ _ _ _ h => by cases h) _)
  all_goals exact map (run (spent_preparing _ _ fun _ _ _ _ h => by cases h) _)
omit K
/-- Where offers cost nothing, the simulated batches cost nothing. -/
theorem free_simulate (K : Cheap c 0 back) (x : J.extra.Call) (w : J.Inner' h) : (simulate back x w).Spent c 0 :=
  map (serve (fun y d => mono (spent_base K _ _ y d) (Nat.zero_mul _).le) (free _) _)
/-- Where an offer costs one, a call costs its price, and the state keeps a part of the budget for openings. -/
theorem pays_simulate (K : Cheap c 1 back) (x : J.extra.Call) (w : J.Inner' h) {m : ℕ} (r : Room w.sim.1.runs m) :
    Pays c (fun y m' => Room y.2.sim.1.runs m' ∧ (Starts x → Room w.sim.1.runs m')) (simulate back x w) (batchCost x + m) :=
  (Pays.serve (fun y d => mono (spent_base K _ _ y d) (Nat.one_mul _).le) (pays_layers x w r) _).map fun _ _ e => e
end ExactSeeds.Robust.Join.Proof.Counting
