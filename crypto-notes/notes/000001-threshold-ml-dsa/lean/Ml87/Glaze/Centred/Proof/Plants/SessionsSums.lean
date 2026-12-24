import Ml87.Glaze.Common.Tools.Given
import Ml87.Glaze.Centred.Proof.Keys.Algebra
import Ml87.Glaze.Centred.Statement.Keys
-- A copy of `Glaze.Centred.Proof.Plants.SessionsSums` at the constants of ML-DSA-87.
/-! # The shift that the corrupt openings name -/
noncomputable section
namespace Glaze.Game.Generated.Plants.Keyed
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest OnEngine Named
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {C : Finset (Party Γ.ρ)} {U : PieceSet Γ.ρ} (x : Drawn Γ.ρ)

theorem known_sum : ∑ V, x.2.1.piece V = ∑ V, (known U (early U.1 C x)).piece V + x.2.1.piece U := by
  have e (V) : (known U (early U.1 C x)).piece V = if V = U then 0 else x.2.1.piece V := by
    split
    · next e => subst e; simp [known, Keys.anyOf_none.2]
    · next e =>
      obtain ⟨l, a, b⟩ : ∃ l ∈ U.1, l ∉ V.1 := not_subset.1 fun s => e (Subtype.ext (eq_of_subset_of_card_le s (by rw [U.2, V.2])).symm)
      obtain ⟨l', c, m⟩ := Keys.anyOf_some (P := (· ∈ U.1 \ V.1)) (mem_sdiff.2 ⟨a, b⟩)
      simp only [known, c]
      simp [early, (mem_sdiff.1 m).1, Deal.heldBy, (mem_sdiff.1 m).2]
  simp only [e]
  rw [← sum_erase_add _ _ (mem_univ U), ← sum_erase_add _ _ (mem_univ U), if_pos rfl, add_zero]
  exact congrArg (· + _) (sum_congr rfl fun V m => (if_neg (ne_of_mem_erase m)).symm)
theorem secret_shift (w : Pair) : (shift x.2.1 (w - x.2.1.estimate ∅)).secret = ∑ V, x.2.1.piece V - w := by simp [Deal.secret, shift]
/-- The image of the hidden piece follows from `t`. -/
theorem hidden_eq (w : Pair) : image x.1.2 (shift x.2.1 (w - x.2.1.estimate ∅)).secret + image x.1.2 (w - ∑ V, (known U (early U.1 C x)).piece V) =
    image x.1.2 (x.2.1.piece U) := by
  rw [secret_shift, ← image_add, known_sum (U := U) (C := C)]; congr 1; abel
/-- The openings give the `t` of the game. -/
theorem outcome_eq (s : Keys.Sizes Γ.ρ) (sub : C ⊆ U.1) (op : Party Γ.ρ → Opened₅) (p : Party Γ.ρ → Residue) {v u t} (sum : ∑ l ∈ Cᶜ, p l = v) :
    let d := known U (early U.1 C x); let A := x.1.2
    let seen (l) := ∑ V : PieceSet Γ.ρ with ¬ V.1ᶜ ⊆ C, lagrange V (point l) • image A (d.piece V)
    let δ := (atZero fun l => if l ∈ C then (op l).2.1 - seen l else 0).getD 0
    let w := centredPair (v + ∑ l ∈ C, (op l).1) + ∑ V : PieceSet Γ.ρ with V.1ᶜ ⊆ C, d.piece V - (0, centred δ)
    outcome A (fun l => if l ∈ C then op l else (p l, seen l + lagrange U (point l) • image A (x.2.1.piece U), 0)) = some (u, t) →
      t = image A (shift x.2.1 (w - x.2.1.estimate ∅)).secret := by
  intro d A seen δ w h
  have first : ∑ l, (if l ∈ C then op l else (p l, seen l + lagrange U (point l) • image A (x.2.1.piece U), 0)).1 = v + ∑ l ∈ C, (op l).1 := by
    rw [← sum_add_sum_compl C, add_comm, ← sum]
    exact congrArg₂ _ (sum_congr rfl fun l m => by rw [if_neg (mem_compl.1 m)]) (sum_congr rfl fun l m => by rw [if_pos m])
  have split : (fun l => (if l ∈ C then op l else (p l, seen l + lagrange U (point l) • image A (x.2.1.piece U), 0)).2.1) =
      (fun l => if l ∈ C then (op l).2.1 - seen l else 0) + (seen + fun l => lagrange U (point l) • image A (x.2.1.piece U)) := funext fun l => by
    by_cases m : l ∈ C
    · simp [m, Keys.lagrange_mem (sub m)]
    · simp [m]
  have lies : Keys.Lies (seen + fun l => lagrange U (point l) • image A (x.2.1.piece U)) _ := (Keys.lies_sum s _ _).add (Keys.lies_one s U _)
  simp only [outcome, first, split, Keys.atZero_add s lies] at h
  rcases e : atZero fun l => if l ∈ C then (op l).2.1 - seen l else 0 with _ | y
  · simp [e] at h
  simp only [e, Option.map_some, Option.bind_eq_bind, Option.bind_some] at h
  split at h <;> cases h
  have : image A (0, centred y) = y := by simp [image, modq_centred, modq_zero, app_zero]
  simp only [secret_shift, known_sum (U := U) (C := C), w, δ, e, Option.getD_some, ← sum_filter_add_sum_filter_not univ (fun V : PieceSet Γ.ρ => V.1ᶜ ⊆ C) d.piece, d,
    image_sub, image_add, this, image_sum]
  abel
theorem given_sum {i} (hi : i ∉ C) {v : Residue} (zero : Γ.ρ.α₀ = none → v = 0) {p}
    (h : p ∈ (given (Common.unif (Party Γ.ρ → Residue)) fun p => (Γ.ρ.α₀ = none → p = 0) ∧ ∑ l ∈ Cᶜ, p l = v).support) : ∑ l ∈ Cᶜ, p l = v := by
  refine (given_passes (event_ne_zero_iff.2 ⟨Pi.single i v, ?_, PMF.mem_support_uniformOfFintype _⟩) h).2
  exact ⟨fun e => by simp [zero e], by simp [Pi.single_apply, hi]⟩

end Glaze.Game.Generated.Plants.Keyed
