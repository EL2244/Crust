import Quantum.Proof.ReprogramPlan
import Quantum.Proof.Prune
import Common.Prog
import Common.Oracle
/-! # Counts of sets pass along paths -/
noncomputable section
namespace Quantum.Reset
open Classical Common
open scoped ENNReal
variable {X D Y α : Type}

/-- What ReprogramMany.Sets asks of one path. -/
def Capped (ε : ℝ≥0∞) : List ((x : ReprogramMany.Call X D) × x.Reply Y) → Option (ReprogramMany.Call X D) → ℕ → Prop
  | [], some (.set p), m => 0 < m ∧ ∀ x, (p.map fun z => x ∈ z.1) True ≤ ε
  | [], _, _ => True
  | ⟨.ask _, _⟩ :: l, e, m => Capped ε l e m
  | ⟨.set p, z⟩ :: l, e, m => z ∈ p.support → Capped ε l e (m - 1)
theorem good_filter (ε : ℝ≥0∞) (l : List ((x : ReprogramMany.Call X D) × x.Reply Y)) (e m) :
    Capped ε (l.filter fun y => !isAsk y.1) e m ↔ Capped ε l e m := by
  induction l generalizing m with
  | nil => rfl
  | cons y l ih =>
    rcases y with ⟨x | p, r⟩
    · rw [List.filter_cons_of_neg (by simp [isAsk])]; exact ih m
    · rw [List.filter_cons_of_pos (by simp [isAsk])]; exact imp_congr_right fun _ => ih _
theorem good_of_sets {ε : ℝ≥0∞} {P : ReprogramMany.Player X D Y α} {l e} (w : Walk P l e) {m} (h : ReprogramMany.Sets ε P m) :
    Capped ε l e m := by
  induction w generalizing m with
  | stop p => trivial
  | wait x k =>
    cases x with
    | ask x => trivial
    | set p => exact ⟨h.1, h.2.1⟩
  | ask x k r l e _ ih =>
    cases x with
    | ask x => exact ih (h r)
    | set p => exact fun hz => ih (h.2.2 r hz)
  | draw p k b l e hb _ ih => exact ih (h b hb)
theorem sets_of_good {ε : ℝ≥0∞} (P : ReprogramMany.Player X D Y α) {m} (h : ∀ l e, Walk P l e → Capped ε l e m) :
    ReprogramMany.Sets ε P m := by
  induction P generalizing m with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b fun l e w => h l e (.draw p k b l e hb w)
  | ask x k ih =>
    cases x with
    | ask x => exact fun y => ih y fun l e w => h (⟨.ask x, y⟩ :: l) e (.ask _ k y l e w)
    | set p =>
      have := h [] _ (.wait _ k)
      exact ⟨this.1, this.2, fun z hz => ih z fun l e w => h (⟨.set p, z⟩ :: l) e (.ask _ k z l e w) hz⟩
theorem sets_of_paths {ε : ℝ≥0∞} {P' P : ReprogramMany.Player X D Y α} (a : Paths isAsk P' P) {m} (h : ReprogramMany.Sets ε P m) :
    ReprogramMany.Sets ε P' m := sets_of_good P' fun l e w => by
  obtain ⟨l', w', eq⟩ := a l e w
  rw [← good_filter, eq, good_filter]; exact good_of_sets w' h
theorem filter_set (l : List ((x : ReprogramMany.Call X D) × x.Reply Y)) :
    l.filter (fun y => isSet y.1) = (l.filter fun y => !isAsk y.1).filter fun y => isSet y.1 := by
  rw [List.filter_filter]
  exact List.filter_congr fun y _ => by rcases y with ⟨x | p, r⟩ <;> simp [isAsk, isSet]
theorem calls_of_paths {P' P : ReprogramMany.Player X D Y α} (a : Paths isAsk P' P) {m} (h : Law.Calls isSet P m) :
    Law.Calls isSet P' m := (walkCalls _ _ _ _ _ _).2 fun l e w => by
  obtain ⟨l', w', eq⟩ := a l e w
  rw [filter_set, eq, ← filter_set]; exact (walkCalls _ _ _ _ _ _).1 h l' e w'
end Quantum.Reset
