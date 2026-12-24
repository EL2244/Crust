import Common.Hops.Main
/-! # Two hosts that are linked until both stop with one value -/
noncomputable section
namespace Ogive
open Classical Function Common Common.Hop
open scoped ENNReal
variable {Q α σ τ ρ β : Type} {R : Q → Type}

theorem avg_congr_on {p : PMF β} {F F' : β → ℝ≥0∞} (h : ∀ b ∈ p.support, F b = F' b) : avg p F = avg p F' :=
  le_antisymm (avg_le_avg fun b m => (h b m).le) (avg_le_avg fun b m => (h b m).ge)
/-- Both steps read one draw, give one answer and end in related states. -/
def Linked (Rel : σ → τ → Prop) (p : PMF (ρ × σ)) (p' : PMF (ρ × τ)) : Prop :=
  ∃ (β : Type) (q : PMF β) (u : β → ρ × σ) (v : β → ρ × τ), p = q.map u ∧ p' = q.map v ∧ ∀ b ∈ q.support, (u b).1 = (v b).1 ∧ Rel (u b).2 (v b).2
theorem Linked.pure {Rel : σ → τ → Prop} {r : ρ} {s : σ} {t : τ} (h : Rel s t) : Linked Rel (.pure (r, s)) (.pure (r, t)) :=
  ⟨Unit, .pure (), fun _ => (r, s), fun _ => (r, t), by rw [PMF.pure_map], by rw [PMF.pure_map], fun _ _ => ⟨rfl, h⟩⟩
theorem Linked.map {Rel : σ → τ → Prop} (q : PMF β) {u : β → ρ × σ} {v : β → ρ × τ}
    (h : ∀ b, (u b).1 = (v b).1 ∧ Rel (u b).2 (v b).2) : Linked Rel (q.map u) (q.map v) := ⟨β, q, u, v, rfl, rfl, fun b _ => h b⟩
theorem Linked.avg_eq {Rel : σ → τ → Prop} {p : PMF (ρ × σ)} {p' : PMF (ρ × τ)} (h : Linked Rel p p') {F : ρ × σ → ℝ≥0∞} {F' : ρ × τ → ℝ≥0∞}
    (e : ∀ r s t, Rel s t → F (r, s) = F' (r, t)) : avg p F = avg p' F' := by
  obtain ⟨β, q, u, v, rfl, rfl, k⟩ := h
  rw [avg_map, avg_map]
  refine avg_congr_on fun b m => ?_
  exact (e (u b).1 (u b).2 (v b).2 (k b m).2).trans (congrArg F' (Prod.ext (k b m).1 rfl))
variable {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {fin : α → σ → ℝ≥0∞} {fin' : α → τ → ℝ≥0∞}
/-- Once the value is fixed, it is the mean. -/
theorem val_const (Done : σ → Prop) {c : ℝ≥0∞} (stay : ∀ x s, Done s → ∀ r ∈ (h x s).support, Done r.2) (last : ∀ a s, Done s → fin a s = c)
    (p : Prog Q R α) : ∀ s, Done s → val h fin p s = c := by
  induction p with
  | ret a => exact fun s d => (val_ret ..).trans (last a s d)
  | draw q k ih => exact fun s d => by rw [val_draw, avg_congr_on fun b _ => ih b s d, avg_const]
  | ask x k ih => exact fun s d => by rw [val_ask, avg_congr_on fun r m => ih r.1 r.2 (stay x s d r m), avg_const]
/-- At each call from related states, both hosts stop with one value c or their steps are linked. Then the means are equal. -/
theorem val_eq_of_stop (Rel : σ → τ → Prop) (Done : ℝ≥0∞ → σ → Prop) (Done' : ℝ≥0∞ → τ → Prop)
    (stay : ∀ c x s, Done c s → ∀ r ∈ (h x s).support, Done c r.2) (stay' : ∀ c x t, Done' c t → ∀ r ∈ (h' x t).support, Done' c r.2)
    (fixed : ∀ c a s, Done c s → fin a s = c) (fixed' : ∀ c a t, Done' c t → fin' a t = c)
    (step : ∀ x s t, Rel s t → (∃ c, (∀ r ∈ (h x s).support, Done c r.2) ∧ ∀ r ∈ (h' x t).support, Done' c r.2) ∨ Linked Rel (h x s) (h' x t))
    (last : ∀ a s t, Rel s t → fin a s = fin' a t) (p : Prog Q R α) : ∀ s t, Rel s t → val h fin p s = val h' fin' p t := by
  induction p with
  | ret a => exact fun s t e => by rw [val_ret, val_ret, last a s t e]
  | draw q k ih => exact fun s t e => by rw [val_draw, val_draw, avg_congr_on fun b _ => ih b s t e]
  | ask x k ih =>
    intro s t e
    rw [val_ask, val_ask]
    rcases step x s t e with ⟨c, d, d'⟩ | l
    · rw [avg_congr_on fun r m => val_const (Done c) (stay c) (fixed c) (k r.1) r.2 (d r m),
        avg_congr_on fun r m => val_const (Done' c) (stay' c) (fixed' c) (k r.1) r.2 (d' r m), avg_const, avg_const]
    · exact l.avg_eq fun r s t e => ih r s t e
end Ogive
