import Graupel.Proof.FloodSplit
noncomputable section
namespace Graupel.Proof.Flood
open Classical Finset Common Real
open scoped ENNReal
variable {β γ E : Type} {a x : ℝ}

theorem coined_map (U : PMF E) (K : E → PMF β) (f : β → γ) :
    (coined U K).map (fun v => (v.1, f v.2)) = coined U fun e => (K e).map f := by
  simp only [coined, PMF.map_bind, PMF.map_comp, Function.comp_def]
theorem each_coined : ∀ {η : ℕ} (U : Fin η → PMF E) (K : Fin η → E → PMF β),
    (each η fun j => coined (U j) (K j)).map (fun v => (fun j => (v j).1, fun j => (v j).2)) =
      coined (each η U) fun e => each η fun j => K j (e j)
  | 0, U, K => by
    show (PMF.pure _).map _ = coined (PMF.pure _) fun _ => PMF.pure _
    rw [coined, PMF.pure_map, PMF.pure_bind, PMF.pure_map]
    exact congrArg _ (Subsingleton.elim _ _)
  | n + 1, U, K => by
    have ih := each_coined (fun j => U j.succ) fun j => K j.succ
    have e (p : E × β) : (fun v : Fin (n + 1) → E × β => (fun j => (v j).1, fun j => (v j).2)) ∘ Fin.cons (α := fun _ => E × β) p =
        (fun w : (Fin n → E) × (Fin n → β) => (Fin.cons (α := fun _ => E) p.1 w.1, Fin.cons (α := fun _ => β) p.2 w.2)) ∘
          fun v => (fun j => (v j).1, fun j => (v j).2) := by
      funext v; ext j <;> exact Fin.cases rfl (fun _ => rfl) j
    rw [each_succ, PMF.map_bind]
    simp only [PMF.map_comp, e]
    simp only [← PMF.map_comp, ih]
    simp only [coined, each_succ, PMF.bind_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def,
      Fin.cons_zero, Fin.cons_succ]
    exact congrArg _ (funext fun _ => PMF.bind_comm _ _ _)
theorem shown_coined {η : ℕ} (U : PMF E) (K : Fin η → E → PMF ℤ) :
    shownSum (fun j => coined U (K j)) = coined (each η fun _ => U) fun e => total fun j => K j (e j) := by
  simp only [total, ← coined_map, ← each_coined (fun _ => U) K, PMF.map_comp, Function.comp_def, shownSum]
theorem Div.coined (ha : 1 < a) (U : PMF E) {K K' : E → PMF β} (h : ∀ e, Div a (K e) (K' e) x) :
    Div a (Graupel.coined U K) (Graupel.coined U K') x :=
  zero_add x ▸ (Div.self ha U).bind ha fun e => (h e).map ha _
theorem value_of {s₀ : ℝ} {last : ℝ → ℕ → ℝ → PMF ℤ} {more : ℝ → ℝ} (h2 : 2 ≤ s₀)
    (hl : ∀ (b s : ℝ) (η : ℕ) (X : ℝ), 2 ≤ b → s₀ ≤ s → 1 ≤ η → Div b (gauss (s * √η) X) (last s η X) (more b)) :
    Value s₀ last more := fun E U φ η L c a κ s C x ha hs h1 h sum samp => by
  have b1 : 1 < 4 * a := by linarith
  have e1 : 1 ≤ √(η : ℝ) := one_le_sqrt.2 (by exact_mod_cast h1)
  have l₀ := (Div.each b1 samp).map b1 fun v => (fun j => (v j).1, ∑ j, (v j).2)
  have l₁ := Div.coined b1 (each η fun _ => U) fun e =>
    (total_within (h2.trans hs) (fun j => c j + φ (e j)) h1 h).div (a := 4 * a) (by linarith)
  have l₂ := Div.coined b1 (each η fun _ => U) fun e =>
    shift_one b1 (s₀ := s) (s := s * √η) (by linarith) (by nlinarith) (C + ∑ j, φ (e j)) x
  have l₃ := Div.coined b1 (each η fun _ => U) fun e => hl (4 * a) s η (C + ∑ j, φ (e j)) (by linarith) hs h1
  rw [← shown_coined U fun j e => gauss s (c j + φ e)] at l₁
  simp only [sum_add_distrib, sum, add_right_comm C x] at l₁
  refine (Div.four ha l₀ l₁ l₂ l₃).mono (by linarith) (le_of_eq ?_)
  simp [three]
theorem plain : Plain := value_of le_rfl fun _ _ _ _ hb _ _ => Div.self (by linarith) _
theorem place : Place := fun _ _ hN => value_of (by norm_num) fun _ _ _ X hb hs h => (fold_within hs h hN X).div hb
end Graupel.Proof.Flood
