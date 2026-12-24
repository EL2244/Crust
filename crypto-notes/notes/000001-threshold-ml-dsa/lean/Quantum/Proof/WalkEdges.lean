import Quantum.Proof.WalkDefs
/-! # Edges -/
noncomputable section
open Classical Finset
namespace Common.Walk
open Compressed
variable {C V B B' B'' : Type} [Fintype C] [Fintype V] [Nonempty V] [Fintype B] [Fintype B'] [Fintype B'']
variable {op : C → Prop} {r r' k : ℕ}

theorem bil_add {Ed Ed' : DB C V → C → V → Prop} {g g' : ℝ} (h : Bil Ed g) (h' : Bil Ed' g') :
    Bil (fun E j u => Ed E j u ∨ Ed' E j u) (g + g') := by
  intro x y hx hy
  have b := add_le_add (h x y hx hy) (h' x y hx hy)
  refine le_trans ?_ (le_of_eq_of_le rfl (b.trans (le_of_eq (by ring))))
  rw [← sum_add_distrib]
  refine sum_le_sum fun E _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun u _ => ?_
  have hM : (0 : ℝ) ≤ x E j * y (E.put j u) / √(Fintype.card V) := by
    have := hx E j; have := hy (E.put j u); positivity
  by_cases h1 : Ed E j u <;> by_cases h2 : Ed' E j u <;> simp [h1, h2, hM]
/-- Rows of measure x and columns of at most y edges. -/
theorem bil_count (Ed : DB C V → C → V → Prop) (x : ℝ) (y : ℕ) (hx : 0 ≤ x) (h0 : ∀ E j u, Ed E j u → E j = none)
    (hr : ∀ E j, (chance {u | Ed E j u} : ℝ) ≤ x)
    (hc : ∀ D : DB C V, (univ.filter fun j => ∃ u, D j = some u ∧ Ed (D.drop j) j u).card ≤ y) : Bil Ed √(x * y) := by
  have := Bil.schur Ed (fun _ _ => 1) x y hx (Nat.cast_nonneg _) (fun E j u h => ⟨h0 E j u h, one_pos⟩)
    (fun E j => ?_) (fun D => ?_)
  · exact this
  · refine le_trans (le_of_eq ?_) (hr E j)
    rw [chance_eq, sum_div]
    refine sum_congr rfl fun u _ => ?_
    by_cases hu : Ed E j u <;> simp [hu]
  · refine le_trans (le_of_eq ?_) (Nat.cast_le.mpr (hc D))
    rw [← sum_filter]
    simp
theorem rate_mono (A : DB C V → Prop) (Rc : DB C V) (s : ℕ) (g : ℝ) (hc : Bil (Cre A Rc s) g)
    (hm : ∀ E j u, Rc j = none → E j = none → A E → A (E.put j u)) : Rate (ind A) Rc s g 0 := by
  intro T φ hT hφ
  have hrem : Rem A Rc 0 := by
    intro E j hj hE hA
    have : {u | ¬ A (E.put j u)} = (∅ : Set V) := by
      ext u; simp [hm E j u hj hE hA]
    rw [this]; simp [chance]
  have := form_level A Rc s g 0 le_rfl hc hrem T φ hT hφ
  have e : ∑ D, ind A D * ‖φ D‖ ^ 2 = ∑ D, if A D then ‖φ D‖ ^ 2 else 0 := by
    refine sum_congr rfl fun D _ => ?_
    by_cases h : A D <;> simp [ind, h]
  rw [e]
  have h2 : ind A = fun D => if A D then (1 : ℝ) else 0 := rfl
  rw [h2]
  simpa using this
end Common.Walk
