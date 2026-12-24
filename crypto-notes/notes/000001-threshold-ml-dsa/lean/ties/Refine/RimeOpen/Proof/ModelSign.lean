import Refine.RimeOpen.Proof.Model
/-! # Sign at fixed functions -/
noncomputable section
namespace Rime.Tie.OpenTie
variable [Form]
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime Rime.Encoding Rime.Open
open Common hiding fixed
attribute [local irreducible] gaussianSample outcome steerAt Rime.le live sumTest valuesAt pickAt
variable {φ : Fns} {ℓ : Line} {κ : Caps (rowOf ℓ).n} (O : Oracles φ κ) {δ : Type}
variable (g : Group (G φ κ)) (a : Held (G φ κ)) (v : δ) (c : Content ℓ) (sd : Fin ℓ.n → Seed)
theorem step_sign (k : Token ℓ (φ.world κ)) (sig : Fin ℓ.n → B 4627) :
    (step O g a v (.sign k.u sd sig) (ofToken k (some c))).1 = let w := valuesAt O g a k; let p := pickAt O g k.S c sd
      if Opens O g k.S c sd ∧ Cosigned g a k.S c sig ∧ (∃ m, (p m).isSome) ∧ sumTest (placeOf ℓ a.i k.S.1) (answersAt O g a k.S c w p ℓ.K)
      then some fun m => (resultAt O g a k.S c w p m).1 else none := by
  have o : (value (askAt O a) v (each ℓ.n fun j => if j ∈ k.S.1 then Open.H (.cm g.gid j k.S (sd j)) else pure (c.cms j, 0))) =
      fun j => if j ∈ k.S.1 then hs O (.cm g.gid j k.S (sd j)) else (c.cms j, 0) := by
    simp only [value_each, value_ite]; rfl
  have s : (∑ j, (if j ∈ k.S.1 then hs O (.cm g.gid j k.S (sd j)) else (c.cms j, 0) : Dig × (Index ℓ → Wrap ℓ.t)).2) =
      ∑ j ∈ k.S.1, (hs O (.cm g.gid j k.S (sd j))).2 := by
    simp only [apply_ite Prod.snd]; rw [Finset.sum_ite_mem, Finset.univ_inter]
  have t : (∀ j, (if j ∈ k.S.1 then hs O (.cm g.gid j k.S (sd j)) else (c.cms j, 0) : Dig × (Index ℓ → Wrap ℓ.t)).1 = c.cms j) ↔
      Opens O g k.S c sd := ⟨fun h j hj => by simpa [hj] using h j, fun h j => by split; exacts [h j ‹_›, rfl]⟩
  rw [step, runAs_eq]
  simp only [Open.step, ofToken, if_true]
  rw [value_bind, o, value_ite]
  by_cases c1 : Opens O g k.S c sd ∧ Cosigned g a k.S c sig
  swap
  · rw [if_neg fun h => c1 ⟨t.1 h.1, h.2⟩, if_neg fun h => c1 ⟨h.1, h.2.1⟩]; rfl
  rw [if_pos ⟨t.2 c1.1, c1.2⟩, value_bind, s, at_picks, value_bind, at_values, value_bind, at_own, value_bind,
    at_each O a v (r := resultAt O g a k.S c (valuesAt O g a k) (pickAt O g k.S c sd)) fun m => by
      unfold resultAt; generalize pickAt O g k.S c sd m = o
      cases o with
      | none => rfl
      | some y => rw [Option.elim_some, Option.elim_some, value_bind, at_H, value_pure], value_pure]
  have e : answersAt O g a k.S c (valuesAt O g a k) (pickAt O g k.S c sd) ℓ.K = (List.finRange ℓ.K).filterMap fun m =>
      answerOf (pickAt O g k.S c sd m) (resultAt O g a k.S c (valuesAt O g a k) (pickAt O g k.S c sd) m) := by
    rw [answersAt, List.take_of_length_le (List.length_finRange ..).le]
  rw [e]
  exact if_congr ⟨fun h => ⟨c1.1, c1.2, h⟩, fun h => h.2.2⟩ rfl rfl
end Rime.Tie.OpenTie
