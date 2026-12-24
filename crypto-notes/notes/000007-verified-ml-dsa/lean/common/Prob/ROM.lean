import Prob.Vec
set_option autoImplicit true
set_option relaxedAutoImplicit true
namespace Skel
open Dist Prog

variable {X Y α β : Type} [DecidableEq X]

theorem look_append (l τ : Table X Y) (x : X) : look (l ++ τ) x = (look l x).or (look τ x) := by
  induction l with
  | nil => simp [look]
  | cons e l ih => obtain ⟨x', y⟩ := e; simp only [List.cons_append, look]; split <;> simp [ih]

theorem look_ne_none {τ : Table X Y} {x : X} (h : look τ x ≠ none) : ∃ e ∈ τ, e.1 = x := by
  induction τ with
  | nil => simp [look] at h
  | cons e τ ih =>
    obtain ⟨x', y⟩ := e
    by_cases hx : x' = x
    · exact ⟨(x', y), by simp, hx⟩
    · simp only [look, hx, if_false] at h
      obtain ⟨e, he, hx⟩ := ih h
      exact ⟨e, by simp [he], hx⟩

/-- Sample every point of a list. -/
def fill (uY : List Y) : List X → Table X Y → Dist (Table X Y)
  | [], τ => Dist.pure τ
  | x :: xs, τ => (lazy uY τ x).bind (fun r => fill uY xs r.2)

theorem lazy_eq_eager {uY : List Y} (hY : uY ≠ []) (T : Prog X Y α) (xs : List X) (τ : Table X Y)
    (g : α → Rat) :
    (T.run (lazy uY) τ).E (fun r => g r.1)
      = (fill uY xs τ).E (fun τ' => (T.run (lazy uY) τ').E (fun r => g r.1)) := by
  induction xs generalizing τ with
  | nil => simp [fill]
  | cons x xs ih =>
    rw [run_lazy_presample hY T τ x]; simp only [fill, E_bind]
    exact E_congr _ (fun r => ih r.2)

theorem lazy_look {uY : List Y} {τ : Table X Y} {x : X} {r : Y × Table X Y}
    (h : (lazy uY τ x).Supp r) : look r.2 x ≠ none ∧ ∀ z, look τ z ≠ none → look r.2 z ≠ none := by
  unfold lazy at h
  split at h
  · rename_i y hy; rw [supp_pure h]; exact ⟨by simp [hy], fun _ h => h⟩
  · obtain ⟨y, _, e⟩ := supp_map h
    rw [e]; exact ⟨by simp [look], fun z hz => by simp only [look]; split <;> simp [hz]⟩

theorem fill_total {uY : List Y} (xs : List X) (τ : Table X Y) {τ' : Table X Y}
    (h : (fill uY xs τ).Supp τ') :
    (∀ x ∈ xs, look τ' x ≠ none) ∧ ∀ z, look τ z ≠ none → look τ' z ≠ none := by
  induction xs generalizing τ with
  | nil => rw [supp_pure h]; exact ⟨by simp, fun _ h => h⟩
  | cons x xs ih =>
    obtain ⟨r, hr, h⟩ := supp_bind h
    have a := lazy_look hr
    have b := ih r.2 h
    refine ⟨fun z hz => ?_, fun z hz => b.2 z (a.2 z hz)⟩
    rcases List.mem_cons.mp hz with rfl | hz
    · exact b.2 _ a.1
    · exact b.1 z hz

end Skel
