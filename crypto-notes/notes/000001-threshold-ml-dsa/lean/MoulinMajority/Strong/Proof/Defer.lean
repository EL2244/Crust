import Moulin.IdealSigner.Proof.Released.Defer
/-! # Values drawn early on one side and late on the other -/
noncomputable section
namespace MoulinMajority.Strong.Spare
open Common Classical Function
open Common.Hop (val val_ret val_draw val_ask)
open Moulin.IdealSigner.Released (val_le_one)
open scoped ENNReal

section Values
variable {Q α σ τ ι : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)}
  {fin : α → σ → ℝ≥0∞} {fin' : α → τ → ℝ≥0∞}
theorem val_dead (Dead : σ → Prop) (zero : ∀ a s, Dead s → fin a s = 0) (stay : ∀ x s, Dead s → ∀ r ∈ (h x s).support, Dead r.2)
    (p : Prog Q R α) : ∀ s, Dead s → val h fin p s = 0 := by
  induction p with
  | ret a => intro s d; rw [val_ret, zero a s d]
  | draw q k ih => intro s d; rw [val_draw]; exact le_zero_iff.1 (mean_le _ fun b _ => (ih b s d).le)
  | ask x k ih => intro s d; rw [val_ask]; exact le_zero_iff.1 (mean_le _ fun r hr => (ih r.1 r.2 (stay x s d r hr)).le)
/-- The index j names a state on the left and a distribution of states on the right, with a factor and an error. -/
theorem val_defer (π : ι → σ) (κ : ι → PMF τ) (c e : ι → ℝ≥0∞) (Inv : ι → Prop) (Dead : σ → Prop) (one : ∀ a s, fin a s ≤ 1)
    (one' : ∀ a s, fin' a s ≤ 1) (zero : ∀ a s, Dead s → fin a s = 0) (stay : ∀ x s, Dead s → ∀ r ∈ (h x s).support, Dead r.2)
    (last : ∀ a j, Inv j → fin a (π j) ≤ c j * mean (κ j) (fin' a) + e j)
    (step : ∀ x (F : R x × σ → ℝ≥0∞) (F' : R x × τ → ℝ≥0∞), (∀ r, F r ≤ 1) → (∀ r, F' r ≤ 1) → (∀ r, Dead r.2 → F r = 0) →
      (∀ y j, Inv j → F (y, π j) ≤ c j * mean (κ j) (fun t => F' (y, t)) + e j) →
      ∀ j, Inv j → mean (h x (π j)) F ≤ c j * mean (κ j) (fun t => mean (h' x t) F') + e j)
    (p : Prog Q R α) : ∀ j, Inv j → val h fin p (π j) ≤ c j * mean (κ j) (val h' fin' p) + e j := by
  induction p with
  | ret a => intro j i; simpa only [val_ret, funext (val_ret h' fin' a)] using last a j i
  | draw q k ih =>
    intro j i
    simp only [val_draw, funext (val_draw h' fin' q k), Hop.avg_eq_mean]
    rw [mean_comm (κ j), ← mean_mul, ← mean_add_const]; exact mean_mono _ fun b _ => ih b j i
  | ask x k ih =>
    intro j i
    simp only [val_ask, funext (val_ask h' fin' x k), Hop.avg_eq_mean]
    exact step x (fun r => val h fin (k r.1) r.2) (fun r => val h' fin' (k r.1) r.2) (fun r => val_le_one one _ _)
      (fun r => val_le_one one' _ _) (fun r d => val_dead Dead zero stay (k r.1) r.2 d) (fun y j' i' => ih y j' i') j i
end Values

/-! ## A value that passes a test, drawn ahead of its place -/
section Ahead
variable {Y : Type} [Fintype Y] [Nonempty Y] (E : Y → Prop)
theorem mean_given (g : Y → ℝ≥0∞) : mean (unif Y) (fun x => ind (E x)) * mean (given (unif Y) E) g =
    mean (unif Y) fun x => ind (E x) * g x := by
  by_cases h : ∃ a ∈ {a | E a}, a ∈ (unif Y).support
  · have s : mean (unif Y) (fun x => ind (E x)) = ∑' a, Set.indicator {a | E a} (unif Y) a :=
      tsum_congr fun a => by by_cases e : E a <;> simp [e, ind]
    have s0 : mean (unif Y) (fun x => ind (E x)) ≠ 0 := fun z => let ⟨a, e, m⟩ := h; (mean_ind_eq_zero _ _).1 z a m e
    have s1 := mean_ind_ne_top (unif Y) E
    rw [given, dif_pos h]
    generalize mean (unif Y) (fun x => ind (E x)) = P at *
    rw [mean, mean, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun a => ?_
    rw [PMF.filter_apply, ← s, mul_comm _ (_)⁻¹, mul_assoc, ← mul_assoc, ENNReal.mul_inv_cancel s0 s1, one_mul]
    by_cases e : E a <;> simp [e, ind]
  · have n (a) : ¬ E a := fun e => h ⟨a, e, by simp⟩
    simp only [ind_neg (n _), mean_const, zero_mul]
theorem given_split (g : Y → ℝ≥0∞) : mean (given (unif Y) E) g =
    mean (unif Y) fun x => if E x then g x else mean (given (unif Y) E) g := by
  have : (fun x => if E x then g x else mean (given (unif Y) E) g) =
      fun x => ind (E x) * g x + ind (¬ E x) * mean (given (unif Y) E) g := funext fun x => by by_cases e : E x <;> simp [e, ind]
  rw [this, mean_add, mean_mul_const, ← mean_given, ← add_mul, mean_ind_add_not, one_mul]
variable {n : ℕ} (f : (Fin n → Y) → Option (Fin n))
/-- A value that passes may trade places with the first value of a list that passes. -/
theorem trade (yes : ∀ o j, f o = some j → E (o j)) (keep : ∀ o j x, f o = some j → E x → f (update o j x) = some j)
    (ψ : Y → (Fin n → Y) → ℝ≥0∞) :
    mean (unif (Fin n → Y)) (fun o => mean (given (unif Y) E) fun x => (f o).elim 0 fun j => ψ (o j) (update o j x)) =
      mean (given (unif Y) E) fun x => mean (unif (Fin n → Y)) fun o => (f o).elim 0 fun _ => ψ x o := by
  by_cases z : mean (unif Y) (fun x => ind (E x)) = 0
  · have none (o) : f o = none := by
      rcases e : f o with _ | j
      · rfl
      · exact ((mean_ind_eq_zero _ _).1 z _ (by simp) (yes o j e)).elim
    simp only [none, Option.elim, mean_const]
  let σ (u : (Fin n → Y) × Y) : (Fin n → Y) × Y := if E u.2 then (f u.1).elim u fun j => (update u.1 j u.2, u.1 j) else u
  have inv : Involutive σ := fun u => by
    by_cases e : E u.2
    · rcases c : f u.1 with _ | j
      · simp only [σ, if_pos e, c, Option.elim]
      · simp only [σ, if_pos e, c, Option.elim, if_pos (yes _ _ c), keep _ _ _ c e, update_idem, update_eq_self, update_self]
    · simp only [σ, if_neg e]
  refine (ENNReal.mul_right_inj z (mean_ind_ne_top _ _)).1 ?_
  rw [← mean_mul, mean_given]
  simp only [mean_given]
  simp only [← mean_mul]
  rw [mean_comm (unif Y), ← mean_unif_prod (fun u : (Fin n → Y) × Y => ind (E u.2) * (f u.1).elim 0 fun j => ψ (u.1 j) (update u.1 j u.2)),
    ← mean_unif_prod (fun u : (Fin n → Y) × Y => ind (E u.2) * (f u.1).elim 0 fun _ => ψ u.2 u.1), ← mean_unif_equiv inv.toPerm]
  refine congrArg _ (funext fun u => ?_)
  show ind (E (σ u).2) * _ = _
  by_cases e : E u.2
  · rcases c : f u.1 with _ | j
    · simp only [Involutive.coe_toPerm, σ, if_pos e, c, Option.elim]
    · simp only [Involutive.coe_toPerm, σ, if_pos e, c, Option.elim, keep _ _ _ c e, update_idem, update_eq_self, update_self,
        ind_pos e, ind_pos (yes _ _ c)]
  · simp only [Involutive.coe_toPerm, σ, if_neg e, ind_neg e, zero_mul]
end Ahead
end MoulinMajority.Strong.Spare
