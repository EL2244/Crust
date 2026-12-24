import Refine.SeedEngine.Witness.DecideCheck
import Refine.SeedEngine.Statement.Safe
/-! # The rules on regions, blinds and the order of wires can be decided -/
noncomputable section
namespace Refine.SeedEngine.Batch.Witness
open Aeneas Aeneas.Std Rust seed_engine
open seed_engine.program hiding Ring Unit

instance (x : Family) : Decidable (∀ p V, x = .Known p V → p.val < 32) := by
  cases x with
  | Known p V => exact decidable_of_iff (p.val < 32) (by simp)
  | _ => exact isTrue (by simp)
/-- The end of the pieces of one wire against the start of those of another. -/
def Before (x y : Op) (n : ℕ) : Prop := ∀ r a a', x = .Drawn r a → y = .Drawn r a' → a.val + n ≤ a'.val
instance (x y : Op) (n : ℕ) : Decidable (Before x y n) := by
  cases x with
  | Drawn r a =>
    cases y with
    | Drawn r' a' => exact decidable_of_iff (r = r' → a.val + n ≤ a'.val) ⟨fun h _ _ _ e e' => by cases e; cases e'; exact h rfl, fun h e => h r a a' rfl (e ▸ rfl)⟩
    | _ => exact isTrue (by simp [Before])
  | _ => exact isTrue (by simp [Before])
def Behind (x y : Op) (n : ℕ) (p : Usize → Prop) : Prop := ∀ r a a', x = .Second r a → y = .Second r a' → p r → a.val + n ≤ a'.val
instance (x y : Op) (n : ℕ) (p : Usize → Prop) [DecidablePred p] : Decidable (Behind x y n p) := by
  cases x with
  | Second r a =>
    cases y with
    | Second r' a' => exact decidable_of_iff (r = r' → p r → a.val + n ≤ a'.val) ⟨fun h _ _ _ e e' => by cases e; cases e'; exact h rfl, fun h e => h r a a' rfl (e ▸ rfl)⟩
    | _ => exact isTrue (by simp [Behind])
  | _ => exact isTrue (by simp [Behind])
/-- The rules on regions of numbers are left undecided: the plans below have none. -/
instance (P : Plan) (r : ℕ) : Decidable (WideRegion P r) := Classical.dec _
instance (P : Plan) (r : ℕ) : Decidable (LargeRegion P r) := Classical.dec _
set_option synthInstance.maxSize 2048 in
instance (P : Plan) : Decidable (DrawOk P) := @decidable_of_iff _
  (_ ∧ _ ∧ _ ∧ _ ∧ (∀ w' < P.nodes.val.length, ∀ w < w', Before (node P w).op (node P w').op (pieces (node P w))) ∧
    ∀ w' < P.nodes.val.length, ∀ w < w', Behind (node P w).op (node P w').op (pieces (node P w)) fun r => (region P r.val).unit ≠ .Small)
  ⟨fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, fun w w' r i i' x y => e w' y w x r i i', fun w w' r i i' x y => f w' y w x r i i'⟩,
    fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, fun w' y w x r i i' => e w w' r i i' x y, fun w' y w x r i i' => f w w' r i i' x y⟩⟩
  (by dsimp only; infer_instance)

variable (P : Plan) (a b : ℕ)
instance : Decidable (ReadersOk P) := by unfold ReadersOk; infer_instance
instance (r : Ring) : Decidable (∃ t, GapIn P r t) := decidable_of_iff (∃ t < P.ties.val.length, gapRing (modOf' P t) = r)
  (by rw [← modOf_eq]; rfl)
instance (f : Folds) : Decidable (BlindsOk P f) := by
  have h : BlindsOk P f ↔ BlindsOk P f := .rfl
  conv at h => rhs; unfold BlindsOk; rw [@ite_inst _ (∃ t, GapIn P f.ring t)]
  exact decidable_of_iff' _ h
instance : Decidable (RunOk P) := decidable_of_iff (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
  ⟨fun ⟨a, b, c, d, e, f, g⟩ => ⟨a, b, c, d, e, f, g⟩, fun ⟨a, b, c, d, e, f, g⟩ => ⟨a, b, c, d, e, f, g⟩⟩
instance (o : Op) (p : Usize → Prop) [DecidablePred p] : Decidable (∃ G a, (o = .Drawn G a ∨ o = .Second G a) ∧ p G) := by
  cases o with
  | Drawn G a | Second G a => exact decidable_of_iff (p G) (by simp)
  | _ => exact isFalse (by simp)
instance (o : Op) (p : Usize → Prop) [DecidablePred p] : Decidable (∀ G a, o = .Drawn G a → p G) := by
  cases o with
  | Drawn G a => exact decidable_of_iff (p G) (by simp)
  | _ => exact isTrue (by simp)
instance (o : Op) (p : Prop) [Decidable p] : Decidable (∀ G a, o = .Drawn G a ∨ o = .Second G a → p) := by
  cases o with
  | Drawn G a | Second G a => exact decidable_of_iff p (by simp)
  | _ => exact isTrue (by simp)
instance (o : Kind) : Decidable (∃ i, o = .Input i ∧ i.val = a) := by
  cases o with
  | Input i => exact decidable_of_iff (i.val = a) (by simp)
  | _ => exact isFalse (by simp)
deriving instance DecidableEq for Form, View, Dot
instance : Decidable (Knows P a b) := by unfold Knows; infer_instance
instance (f : Family) : Decidable (Owns f a) := by cases f <;> unfold Owns <;> infer_instance
instance (u : Use) : Decidable (DrawnFrom P a u) := by unfold DrawnFrom; infer_instance
instance : Decidable (StandsBy P a b) := by unfold StandsBy; infer_instance
set_option synthInstance.maxSize 2048 in
instance : Decidable (FlowOk P) := @decidable_of_iff _ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
  ⟨fun ⟨a, b, c, d, e, f, g, h, i⟩ => ⟨a, b, c, d, e, f, g, h, i⟩, fun ⟨a, b, c, d, e, f, g, h, i⟩ => ⟨a, b, c, d, e, f, g, h, i⟩⟩
  (by dsimp only; infer_instance)

end Refine.SeedEngine.Batch.Witness
