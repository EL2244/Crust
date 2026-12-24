import Refine.SeedEngine.Proof.Program.Parts
/-! # Guards, and the places that are sealed by the word of a program -/
noncomputable section
namespace Refine.SeedEngine.Batch.Build
open Aeneas Aeneas.Std Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
variable {P Q : Plan} {c : Program}

/-- No more places are sealed by the word of the program than it has. -/
def Noted (P : Plan) : Prop := ∀ S ∈ P.seals, S.forced.val.length ≤ P.steps.val.length
theorem Noted.plain (h : P.seals = none) : Noted P := fun _ e => by rw [h] at e; cases e
theorem Noted.of_eq (h : Noted P) (e : Q.seals = P.seals) (l : P.steps.val.length ≤ Q.steps.val.length) : Noted Q :=
  fun S a => (h S (e ▸ a)).trans l
theorem Noted.enrolled (h : Noted P) (hl : P.steps.val.length + 1 < 2 ^ 32) (e : Q.seals = enrolled P)
    (l : P.steps.val.length < Q.steps.val.length) : Noted Q := fun S a => by
  rw [e, Build.enrolled] at a
  obtain ⟨T, b, rfl⟩ := Option.mem_map.1 a
  have := h T b
  split
  · rw [snoc_val _ (by omega)]; simp; omega
  · omega
theorem Noted.addStep (h : Noted c.plan) (hl : c.plan.steps.val.length + 1 < 2 ^ 32) (s : Step) : Noted (addStep s c).2.plan :=
  h.enrolled hl rfl (by rw [addStep_steps, snoc_val _ hl]; simp)
theorem Noted.guard (U : U32) (lean : Bool) (c : Program) : Noted (guard U lean c).plan := by
  rintro _ ⟨⟩; simp
theorem Noted.seal (h : Noted c.plan) (on : Bool) : Noted («seal» on c).plan := fun S a => by
  obtain ⟨T, b, rfl⟩ := Option.mem_map.1 a
  exact h T b
theorem enrolled_none (h : P.seals = none) : enrolled P = none := by rw [enrolled, h]; rfl

/-- What only guard changes, among the calls and their parts: whether the plan is firm, and the guards. -/
def kindOf (P : Plan) : Option firm.Firm × Option (U32 × Bool) := (P.firm, P.seals.map fun S => (S.guards, S.lean))
theorem kindOf_enrolled (e1 : Q.firm = P.firm) (e2 : Q.seals = enrolled P) : kindOf Q = kindOf P := by
  rw [kindOf, kindOf, e1, e2, enrolled, Option.map_map]
  congr 2; funext S; simp only [Function.comp]; split <;> rfl
theorem kindOf_addStep (s : Step) (c : Program) : kindOf (addStep s c).2.plan = kindOf c.plan := kindOf_enrolled rfl rfl
theorem kindOf_seal (on : Bool) (c : Program) : kindOf («seal» on c).plan = kindOf c.plan := by
  simp only [kindOf, «seal», need_plan, Option.map_map]; rfl
theorem firm_of_kind (e : kindOf Q = kindOf P) : Q.firm = P.firm := congrArg Prod.fst e
theorem seals_of_kind (e : kindOf Q = kindOf P) :
    Q.seals.map (fun S => (S.guards, S.lean)) = P.seals.map fun S => (S.guards, S.lean) := congrArg Prod.snd e
theorem guards_of_kind (e : kindOf Q = kindOf P) : guards Q = guards P := by
  have := seals_of_kind e
  unfold guards
  cases a : Q.seals <;> cases b : P.seals <;> simp_all
theorem plain_of_kind (e : kindOf Q = kindOf P) (h : P.seals = none) : Q.seals = none := by simpa [h] using seals_of_kind e

section
variable (c)
@[simp] theorem addNode_firm (x : Node) : (addNode x c).2.plan.firm = c.plan.firm := rfl
@[simp] theorem addNode_seals (x : Node) : (addNode x c).2.plan.seals = c.plan.seals := rfl
@[simp] theorem addShown_firm (r k t b) : (addShown r k t b c).2.plan.firm = c.plan.firm := rfl
@[simp] theorem addShown_seals (r k t b) : (addShown r k t b c).2.plan.seals = c.plan.seals := rfl
@[simp] theorem addStep_firm (s : Step) : (addStep s c).2.plan.firm = c.plan.firm := rfl
@[simp] theorem addStep_seals (s : Step) : (addStep s c).2.plan.seals = enrolled c.plan := rfl
@[simp] theorem addLine_firm (r k f w u s i) : (addLine r k f w u s i c).plan.firm = c.plan.firm := rfl
@[simp] theorem addLine_seals (r k f w u s i) : (addLine r k f w u s i c).plan.seals = c.plan.seals := rfl
@[simp] theorem told_firm (s : Step) : (told s c).2.plan.firm = c.plan.firm := rfl
@[simp] theorem told_seals (s : Step) : (told s c).2.plan.seals = enrolled c.plan := rfl
@[simp] theorem masked_firm (s y k) : (masked s y k c).2.plan.firm = c.plan.firm := by rw [masked_eq]; rfl
@[simp] theorem masked_seals (s y k) : (masked s y k c).2.plan.seals = enrolled c.plan := by rw [masked_eq]; rfl
end

end Refine.SeedEngine.Batch.Build
