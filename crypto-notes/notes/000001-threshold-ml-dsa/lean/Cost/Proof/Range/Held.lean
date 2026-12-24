import Cost.Proof.Range.Plan
/-! # The law of the reduction with its drawn values in the state -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Range
open Classical Common RangeKeys Val Cost.Mldsa Cost.Ladder Finset Function
open ShortLived (Row rows)
open _root_.Nilas (stock)
open Cost.Short (pairOf)
open Cost.Nilas (lib Little world keyPair entries depth below)
open Data (code)
variable {F : Form} {G : Setting}
def merged (T : DrawnAt G) (S : (z : Side G) → Option z.Ans) : DrawnAt G
  | .cm e op => S (.cm e op) | .pad e d => S (.pad e d) | z => T z
theorem keeps_own {Z Z' : Type} {V : Z → Type} {V' : Z' → Type} (ν : (z : Z') → PMF (V' z)) (z : Z') (T) :
    keeps (V := V) ν (.inr z) T = (T z).elim ((fun v => (v, update T z (some v))) <$> sample (ν z)) fun v => pure (v, T) := by
  rw [keeps]; cases T z <;> rfl
theorem held_keeps {α : Type} (p : Lower G α) : ∀ T S, Prod.fst <$> p.serve (keeps (V := ShortLived.Move.Reply) Own.law) (merged T S) =
    (fun r => r.1.1) <$> (p.serve held T).serve (keeps (V := ShortLived.Move.Reply) Side.law) S := by
  induction p with
  | ret a => exact fun _ _ => rfl
  | draw l k ih => exact fun T S => congrArg _ (funext fun b => ih b T S)
  | ask x k ih =>
    intro T S
    have own (z : Own G) (h : ∀ e op, z ≠ .cm e op) (h' : ∀ e d, z ≠ .pad e d) (v) : update (merged T S) z v = merged (update T z v) S := funext fun y => by
      by_cases e : y = z
      · subst e; cases y <;> first | exact absurd rfl (h _ _) | exact absurd rfl (h' _ _) | simp only [merged, update_self]
      · rw [update_of_ne e]; cases y <;> simp only [merged, update_of_ne e]
    have cm (e op v) : update (merged T S) (.cm e op) v = merged T (update S (.cm e op) v) := funext fun y => by
      by_cases u : y = .cm e op
      · subst u; simp only [merged, update_self]
      · rw [update_of_ne u]
        cases y <;> simp only [merged] <;> rw [update_of_ne] <;> intro w <;> cases w <;> exact u rfl
    have pad (e d v) : update (merged T S) (.pad e d) v = merged T (update S (.pad e d) v) := funext fun y => by
      by_cases u : y = .pad e d
      · subst u; simp only [merged, update_self]
      · rw [update_of_ne u]
        cases y <;> simp only [merged] <;> rw [update_of_ne] <;> intro w <;> cases w <;> exact u rfl
    rcases x with m | ⟨e, op⟩ | ⟨e, d⟩ | e | e | e
    · exact congrArg _ (funext fun r => ih r T S)
    · change _ <$> Prog.bind (keeps _ (.inr (Own.cm e op)) _) _ = _ <$> Prog.bind (keeps _ (.inr (Side.cm e op)) _) _
      rw [keeps_own, keeps_own, merged]
      cases S (.cm e op) with
      | some v => exact ih v T S
      | none => exact congrArg _ (funext fun v => (congrArg (fun U => Prod.fst <$> (k v).serve _ U) (cm ..)).trans (ih v T _))
    · change _ <$> Prog.bind (keeps _ (.inr (Own.pad e d)) _) _ = _ <$> Prog.bind (keeps _ (.inr (Side.pad e d)) _) _
      rw [keeps_own, keeps_own, merged]
      cases S (.pad e d) with
      | some v => exact ih v T S
      | none => exact congrArg _ (funext fun v => (congrArg (fun U => Prod.fst <$> (k v).serve _ U) (pad ..)).trans (ih v T _))
    all_goals
      change _ <$> Prog.bind (keeps _ (.inr _) _) _ = _ <$> (Prog.bind ((T _).elim _ _) _).serve _ _
      rw [keeps_own]; simp only [merged]
      cases T _ with
      | some v => exact ih v T S
      | none => exact congrArg _ (funext fun v => (congrArg (fun U => Prod.fst <$> (k v).serve _ U) (own _ (by rintro _ _ ⟨⟩) (by rintro _ _ ⟨⟩) _)).trans (ih v _ S))
theorem heldAt : HeldAt := fun G α p => .of_eq (by
  have e : (fun _ => none : DrawnAt G) = merged (fun _ => none) fun _ => none := funext fun z => by cases z <;> rfl
  rw [aside, aside, Common.serve_map, Functor.map_map, ← held_keeps, ← e])
theorem heldLaw : HeldLaw F := heldAt F.G
end Cost.Range
