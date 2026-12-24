import SeedEngine.Proof.Join

/-! # Join at work: an honest run passes, the bound is met, and MACs must read the name -/
noncomputable section
namespace SeedEngine.Witness
open Finset Function Classical Common Proof
open scoped ENNReal

variable {H : Type} [Fintype H] (S : Joining H)

/-- The listed holders join on `x`, the program adds their MACs toward `v` to `y`, and `v` tests the sum under `x'`. -/
def joinThenTest (x x' : S.Name) (v : H) : List H → S.M → Prog S.Act S.Ans Prop
  | [], y => call (Joining.Act.test x' v y)
  | j :: l, y => .ask (.join x j) fun a : H → S.M => joinThenTest x x' v l (y + a v)

private theorem val_joinThenTest (b : Prop) (x x' v) (w : Join.Table S) (l : List H) (y : S.M) (J : Set (S.Name × H)) :
    Join.val b (joinThenTest S x x' v l y) w J = ind (y + (l.map fun j => w x j v).sum = ∑ j ∈ (S.targets x').erase v, w x' j v ∧
      (b → ∀ j ∈ (S.targets x').erase v, (x', j) ∈ J ∨ (x' = x ∧ j ∈ l))) := by
  induction l generalizing y J with
  | nil => exact (Join.val_test ..).trans ((mean_pure _ _).trans (by simp))
  | cons j l ih =>
    rw [joinThenTest, Join.val_join, ih]
    refine ind_congr (and_congr (by simp [add_assoc]) (imp_congr_right fun _ => forall₂_congr fun i _ => ?_))
    simp only [Set.mem_insert_iff, Prod.mk.injEq, List.mem_cons]
    tauto

private theorem law_val (b : Prop) (A : Prog S.Act S.Ans Prop) :
    (S.game b).law A True = mean (unif (Join.Table S)) fun w => Join.val b A w ∅ := by
  rw [Env.law_true]; exact mean_map _ _ _

/-- **An honest Join passes.** If all other targets join on a name, the sum of their MACs passes the test with chance one, in both
games. -/
theorem join_passes (strict : Prop) (x : S.Name) (v : H) :
    (S.game strict).law (joinThenTest S x x v ((S.targets x).erase v).toList 0) True = 1 := by
  rw [law_val]
  exact (mean_congr _ fun w _ => (val_joinThenTest ..).trans (ind_pos ⟨by simp, fun _ j hj => .inr ⟨rfl, mem_toList.2 hj⟩⟩)).trans
    (mean_const _ 1)

/-- **The bound is met.** If another honest target exists and nobody has joined, one test of any reply holds with chance `1 / |M|`
in the protocol, and never in the strict game. -/
theorem join_guess (x : S.Name) {v j : H} (hj : j ∈ (S.targets x).erase v) (y : S.M) :
    (S.game False).law (call (Joining.Act.test x v y)) True = 1 / Fintype.card S.M ∧
    (S.game True).law (call (Joining.Act.test x v y)) True = 0 := by
  have e (b : Prop) (w) := val_joinThenTest S b x x v w [] y ∅
  simp only [joinThenTest] at e
  simp only [law_val, e]
  refine ⟨?_, (mean_ind_eq_zero _ _).2 fun w _ h => by simpa using h.2 trivial j hj⟩
  simpa using Join.guess (J := ∅) (K := fun _ => True) (fun _ _ _ _ _ => Iff.rfl) (v := v) _ hj id y

/-- A control: the game with MACs that do not read the name. -/
def nameless (strict : Prop) : Env S.Act S.Ans where
  σ := (H → H → S.M) × Set (S.Name × H)
  start := (unif _).map (·, ∅)
  answer
    | .join x j, s => .pure (s.1 j, s.1, insert (x, j) s.2)
    | .test x v y, s =>
      .pure (y = ∑ j ∈ (S.targets x).erase v, s.1 j v ∧ (strict → ∀ j ∈ (S.targets x).erase v, (x, j) ∈ s.2), s)

/-- Two names and two targets, with four MACs. -/
abbrev joinPair : Joining (Fin 2) where
  Name := Bool
  M := ZMod 4
  targets _ := univ

/-- **MACs must read the name.** If they do not, a test under one name holds with chance one after a join on another name, where
the strict game refuses it. -/
theorem nameless_passes : (nameless joinPair False).law (joinThenTest joinPair false true 1 [0] 0) True = 1 ∧
    (nameless joinPair True).law (joinThenTest joinPair false true 1 [0] 0) True = 0 := by
  constructor <;> simp [Env.law_true, nameless, joinThenTest, lawWith, call]

/-- **Control.** The claim on Join fails for MACs that ignore the name. -/
theorem nameless_fails : ¬ ∀ (H : Type) [Fintype H] (S : Joining H) (A : Prog S.Act S.Ans Prop) (Q : ℕ), A.Calls S.tests Q →
    (nameless S False).law A True ≤ (nameless S True).law A True + Q / Fintype.card S.M := fun h => by
  have := h _ joinPair (joinThenTest joinPair false true 1 [0] 0) 1 ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  rw [nameless_passes.1, nameless_passes.2, show Fintype.card joinPair.M = 4 from rfl] at this
  norm_num at this

end SeedEngine.Witness
