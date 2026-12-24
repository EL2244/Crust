import Common.Hops.Proof.On
import Common.Tools.Mean
/-! # Draws that are made late -/
noncomputable section
namespace Graupel.Lock
open Classical Function Common Common.Hop
open scoped ENNReal
variable {Q α β σ τ K H : Type} {R : Q → Type}
theorem avg_comm (p : PMF α) (p' : PMF β) (F : α → β → ℝ≥0∞) :
    avg p (fun a => avg p' (F a)) = avg p' fun b => avg p fun a => F a b := mean_comm p p' F
theorem avg_then (p : PMF β) (f : β → PMF α) (φ : α → ℝ≥0∞) : avg (p.bind f) φ = avg p fun b => avg (f b) φ := avg_bind ..
theorem avg_congr {p : PMF α} {F F' : α → ℝ≥0∞} (h : ∀ a ∈ p.support, F a = F' a) : avg p F = avg p F' :=
  le_antisymm (avg_le_avg fun a ha => (h a ha).le) (avg_le_avg fun a ha => (h a ha).ge)
theorem val_proj {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {fin : α → σ → ℝ≥0∞}
    {fin' : α → τ → ℝ≥0∞} (π : τ → σ) (last : ∀ a t, fin a (π t) = fin' a t)
    (step : ∀ x t, h x (π t) = (h' x t).map fun r => (r.1, π r.2)) (p : Prog Q R α) (t : τ) :
    val h fin p (π t) = val h' fin' p t := by
  induction p generalizing t with
  | ret a => rw [val_ret, val_ret, last]
  | draw q k ih => rw [val_draw, val_draw]; exact congrArg _ (funext fun b => ih b t)
  | ask x k ih => rw [val_ask, val_ask, step, avg_map]; exact congrArg _ (funext fun r => ih r.1 r.2)
variable (μ : PMF H)
def fill : List K → ((K → H) → ℝ≥0∞) → (K → H) → ℝ≥0∞
  | [], Φ, g => Φ g
  | k :: P, Φ, g => avg μ fun y => fill P Φ (update g k y)
theorem fill_const (P : List K) (c : ℝ≥0∞) (g : K → H) : fill μ P (fun _ => c) g = c := by
  induction P generalizing g with
  | nil => rfl
  | cons k P ih => simp only [fill, ih, avg_const]
theorem fill_avg (P : List K) (q : PMF β) (Φ : β → (K → H) → ℝ≥0∞) (g : K → H) :
    fill μ P (fun g => avg q fun b => Φ b g) g = avg q fun b => fill μ P (Φ b) g := by
  induction P generalizing g with
  | nil => rfl
  | cons k P ih => simp only [fill, ih]; exact avg_comm ..
theorem fill_append (P : List K) (k : K) (Φ : (K → H) → ℝ≥0∞) (g : K → H) :
    fill μ (P ++ [k]) Φ g = fill μ P (fun g => avg μ fun y => Φ (update g k y)) g := by
  induction P generalizing g with
  | nil => rfl
  | cons j P ih => simp only [List.cons_append, fill, ih]
theorem fill_first {P : List K} {k : K} (h : k ∈ P) (Φ : (K → H) → ℝ≥0∞) (g : K → H) :
    fill μ P Φ g = avg μ fun y => fill μ (P.filter (· ≠ k)) Φ (update g k y) := by
  induction P generalizing g with
  | nil => cases h
  | cons j P ih =>
    by_cases e : j = k
    · subst e
      rw [List.filter_cons_of_neg (by simp), fill]
      by_cases m : j ∈ P
      · simp only [ih m, update_idem, avg_const]
      · rw [List.filter_eq_self.2 fun a ha => by simpa using fun e : a = j => m (e ▸ ha)]
    · rw [List.filter_cons_of_pos (by simpa using e)]
      simp only [fill, ih ((List.mem_cons.1 h).resolve_left fun z => e z.symm), update_comm e]
      exact avg_comm ..
theorem fill_keep {P : List K} {k : K} (h : k ∉ P) (Ψ : H → (K → H) → ℝ≥0∞) (g : K → H) :
    fill μ P (fun g' => Ψ (g' k) g') g = fill μ P (Ψ (g k)) g := by
  induction P generalizing g with
  | nil => rfl
  | cons j P ih =>
    have e : k ≠ j := fun z => h (z ▸ List.mem_cons_self)
    simp only [fill, ih fun m => h (List.mem_cons_of_mem _ m), update_of_ne e]
def Defers (waits : τ → K → Prop) (h : τ × (K → H) → PMF (β × τ × (K → H))) (h' : τ → PMF (β × τ)) (t : τ) : Prop :=
  ((∀ g, h (t, g) = (h' t).map fun r => (r.1, r.2, g)) ∧ ∀ r ∈ (h' t).support, ∀ k, waits r.2 k → waits t k) ∨
  (∃ k, (∀ g, h (t, g) = (h' t).bind fun r => μ.map fun y => (r.1, r.2, update g k y)) ∧
    ∀ r ∈ (h' t).support, ∀ j, waits r.2 j → waits t j ∨ j = k) ∨
  ∃ (k : K) (use : H → PMF (β × τ)), waits t k ∧ h' t = μ.bind use ∧
    (∀ g, h (t, g) = (use (g k)).map fun r => (r.1, r.2, g)) ∧
    ∀ y, ∀ r ∈ (use y).support, ∀ j, waits r.2 j → waits t j ∧ j ≠ k
theorem val_defer (waits : τ → K → Prop) {h : (x : Q) → τ × (K → H) → PMF (R x × τ × (K → H))}
    {h' : (x : Q) → τ → PMF (R x × τ)} {fin : α → τ × (K → H) → ℝ≥0∞} {fin' : α → τ → ℝ≥0∞}
    (last : ∀ a t g, fin a (t, g) = fin' a t) (step : ∀ x t, Defers μ waits (h x) (h' x) t) (p : Prog Q R α)
    (t : τ) (P : List K) (g : K → H) (covers : ∀ k, waits t k → k ∈ P) :
    fill μ P (fun g => val h fin p (t, g)) g = val h' fin' p t := by
  induction p generalizing t P g with
  | ret a => simp only [val_ret, last, fill_const]
  | draw q k ih => simp only [val_draw, fill_avg]; exact congrArg _ (funext fun b => ih b t P g covers)
  | ask x c ih =>
    simp only [val_ask]
    obtain ⟨e, w⟩ | ⟨k, e, w⟩ | ⟨k, use, wk, e', e, w⟩ := step x t
    · simp only [e, avg_map, comp_def, fill_avg]
      exact avg_congr fun r hr => ih r.1 r.2 P g fun k hk => covers k (w r hr k hk)
    · simp only [e, avg_then, avg_map, comp_def]
      rw [fill_avg]
      refine avg_congr fun r hr => (fill_append μ P k _ g).symm.trans (ih r.1 r.2 _ g fun j hj => ?_)
      exact (w r hr j hj).elim (fun a => List.mem_append_left _ (covers j a)) fun a => by simp [a]
    · simp only [e, e', avg_then, avg_map, comp_def]
      rw [fill_first μ (covers k wk)]
      refine congrArg _ (funext fun y => ?_)
      rw [fill_keep μ (k := k) (by simp) (fun y g => avg (use y) fun r => val h fin (c r.1) (r.2, g)), update_self, fill_avg]
      exact avg_congr fun r hr => ih r.1 r.2 _ _ fun j hj =>
        List.mem_filter.2 ⟨covers j (w y r hr j hj).1, by simpa using (w y r hr j hj).2⟩
end Graupel.Lock
