import Refine.RimeEarned.Statement.Fixed
/-! # Parts that tile the samples count all hits -/
noncomputable section
namespace Refine.RimeEarned.FixedSet.Certify
open Classical Finset Fips204

theorem hits_join (φ ρ x key label) {a b e : ℕ} (z : ℕ) (h : a ≤ b) (h' : b ≤ e) :
    hits φ ρ x key label a b z + hits φ ρ x key label b e z = hits φ ρ x key label a e z := by
  unfold hits
  rw [← card_union_of_disjoint ((Ico_disjoint_Ico_consecutive a b e).mono (filter_subset _ _) (filter_subset _ _)),
    ← filter_union, Ico_union_Ico_eq_Ico h h']
theorem tiles_sum (φ) (s : Search) (z : ℕ) : ∀ (l : List (ℕ × ℕ)) (a : ℕ), s.Tiles φ a (l.map fun x => s.part φ x.1 x.2) →
    (l.map fun x => (s.part φ x.1 x.2).hits z).sum = hits φ s.u.t.d.ρ s.x (s.u.key φ) (s.label φ) a s.u.t.d.ρ.nc z
  | [], a, h => by
    have h : a = s.u.t.d.ρ.nc := h
    rw [h, hits, Ico_self, filter_empty]; rfl
  | x :: l, a, ⟨_, h1, h2, h3⟩ => by
    rw [List.map_cons, List.sum_cons, tiles_sum φ s z l _ h3, ← h1]
    exact hits_join _ _ _ _ _ _ (min_le_right _ _) (min_le_right _ _)
theorem tiled (φ) (s : Search) (l : List (ℕ × ℕ)) (h : s.Tiles φ 0 (l.map fun x => s.part φ x.1 x.2)) (z : ℕ) :
    (l.map fun x => (s.part φ x.1 x.2).hits z).sum = (s.part φ 0 s.u.t.d.ρ.nc).hits z :=
  (tiles_sum φ s z l 0 h).trans (by simp only [Search.part, min_self, Nat.zero_min])
end Refine.RimeEarned.FixedSet.Certify
