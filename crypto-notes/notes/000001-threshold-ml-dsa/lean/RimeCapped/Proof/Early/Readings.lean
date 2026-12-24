import RimeCapped.Proof.Early.Filter
import RimeCapped.Proof.Basics
/-! # The law of a hidden vector after a draw and after a refinement, and a player with its own table of H -/
noncomputable section
namespace RimeCapped.Early
open Classical Finset Function Common
open scoped ENNReal
variable {Q α β γ κ σ : Type} {R : Q → Type}

/-! ## A player that keeps the table of H itself -/
def alone : Beside R α → (Bytes → Option Out) → Prog Q R α
  | .ret a, _ => .ret a
  | .draw l k, T => .draw l fun b => alone (k b) T
  | .ask (.inl y) k, T => match T y with
    | some o => alone (k o) T
    | none => .draw (unif Out) fun o => alone (k o) (update T y (some o))
  | .ask (.inr x) k, T => .ask x fun r => alone (k r) T
theorem law_beside (h : (x : Q) → σ → PMF (R x × σ)) (p : Beside R α) (s : σ) (T : Bytes → Option Out) :
    law (beside h p s) T = (lawWith h (alone p T) s).map Prod.fst := by
  induction p generalizing s T with
  | ret a => exact (PMF.pure_map _ _).symm
  | draw l k ih =>
    rw [alone, lawWith, PMF.map_bind]
    exact congrArg l.bind (funext fun b => ih b s T)
  | ask x k ih =>
    rcases x with y | x
    · show law (.ask y fun o => beside h (k o) s) T = _
      rw [law, alone]
      cases T y with
      | some o => exact ih o s T
      | none => simp only [lawWith, PMF.map_bind]; exact congrArg _ (funext fun o => ih o s _)
    · rw [alone, lawWith, PMF.map_bind]
      exact congrArg (h x s).bind (funext fun r => ih r.1 r.2 T)

/-! ## Laws given a value -/
theorem mul_mean_given' (p : PMF β) (f : β → γ) (v : γ) (φ : β → ℝ≥0∞) :
    p.map f v * mean (given p (f · = v)) φ = mean p fun x => ind (f x = v) * φ x := by
  rw [← mean_ind_eq, mean_map, mean_ind, mul_mean_given]
  exact mean_congr _ fun r _ => by by_cases h : f r = v <;> simp [ind, h]
/-- A reply that does not read the cell leaves its law as it is. -/
theorem after_pure (p : PMF β) (a : α) : after (p.bind fun b => pure (a, b)) a = p :=
  eq_of_mul_mean (c := (p.bind fun b => pure (a, b)).map Prod.fst a) (c' := 1) (by simp [PMF.map_bind, pure, PMF.pure_map])
    (PMF.apply_ne_top _ _) fun φ => by rw [mul_mean_after]; simp

variable [Inhabited β] (d : PMF (Option β)) (idx : β → κ) (n : ℕ) (z : β)
/-- A loop of draws, with the index that it shows and the vector that it hides. -/
def shown : PMF (Option (Option κ) × β) := (fun o => (some (o.map idx), o.getD z)) <$> tries d n
theorem after_shown {k : κ} (h : some (some k) ∈ ((shown d idx n z).map Prod.fst).support) :
    after (shown d idx n z) (some (some k)) = given (sure d) (idx · = k) :=
  eq_of_mul_mean (c' := (1 - d none ^ n) * (sure d).map idx k) h (PMF.apply_ne_top _ _) fun φ => by
    rw [mul_mean_after, mul_assoc, mul_mean_given', shown, mean_map', mean_tries]
    simp
theorem beneath_shown {u : PMF κ} {e : ℝ} {δ : ℝ≥0∞} (h : Within e (idx <$> sure d) u) (hδ : tries d n none ≤ δ) :
    Beneath (.ofReal e) δ ((shown d idx n z).map Prod.fst) ((fun k => some (some k)) <$> u) := fun F hF => by
  rw [tries_none] at hδ
  have e1 : mean ((shown d idx n z).map Prod.fst) F =
      d none ^ n * F (some none) + (1 - d none ^ n) * mean (idx <$> sure d) fun k => F (some (some k)) := by
    rw [shown, mean_map, mean_map', mean_tries, mean_map']; rfl
  rw [e1, mean_map' u]
  refine ⟨?_, (h.2.mean_le _).trans ?_⟩
  · rw [add_comm]
    exact add_le_add ((mul_le_of_le_one_left' tsub_le_self).trans (h.1.mean_le _)) ((mul_le_of_le_one_right' (hF _)).trans hδ)
  · gcongr
    calc _ ≤ (1 - d none ^ n + d none ^ n) * mean (idx <$> sure d) fun k => F (some (some k)) := le_mul_of_one_le_left' le_tsub_add
      _ ≤ _ := by
        rw [add_mul]
        gcongr
        · exact le_add_self
        · exact (mul_le_of_le_one_right' (mean_le_one _ fun _ => hF _)).trans hδ

variable (Y : PMF α) (idx : α → κ) (fin : α → PMF γ)
theorem full_index : (·.2.1) <$> (Y.bind fun y => (y, idx y, ·) <$> fin y) = idx <$> Y := ext_mean fun φ => by simp
variable {k : κ} (hk : Y.map idx k ≠ 0)
include hk
theorem given_bind : (given Y (idx · = k)).bind fin = (·.2.2) <$> given (Y.bind fun y => (y, idx y, ·) <$> fin y) (·.2.1 = k) :=
  eq_of_mul_mean hk (PMF.apply_ne_top _ _) fun φ => by
    rw [mean_bind, mean_map', mul_mean_given', mul_mean_given' _ fun v : α × κ × γ => v.2.1]
    simp [mean_mul]
theorem after_given {o : γ} (h : o ∈ (((given Y (idx · = k)).bind fun b => (·, b) <$> fin b).map Prod.fst).support) :
    after ((given Y (idx · = k)).bind fun b => (·, b) <$> fin b) o =
      (·.1) <$> given (Y.bind fun y => (y, idx y, ·) <$> fin y) (·.2 = (k, o)) :=
  eq_of_mul_mean (mul_ne_zero hk h) (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)) fun φ => by
    rw [mul_assoc, mul_mean_after, mean_bind, mul_mean_given', mean_map', mul_mean_given' _ fun v : α × κ × γ => v.2]
    simp [ind_and, mul_assoc, mean_mul]
end RimeCapped.Early
