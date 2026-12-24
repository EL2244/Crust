import Refine.Yedoma.Proof.Give.Forms
/-! # The dots of Fetch and Shift -/
noncomputable section
namespace Refine.Yedoma.Sign
open Aeneas Aeneas.Std Rust yedoma Classical _root_.ExactSeeds Shares Refine.Yedoma.Proof.Give
attribute [-simp] List.getElem!_eq_getElem?_getD

theorem side_at {R : Type} [CommRing R] (v : Usize → ℕ → R) (w : Usize) (row n outer i b o : ℕ) (h : i * row + b < n / outer) :
    (Script.plain w row).at v n outer i b o = v w ((i * row + b) * outer + o) := by
  have e : (0 : ℤ) + i * row + b * 1 = ((i * row + b : ℕ) : ℤ) := by push_cast; ring
  simp only [Side.at, Script.plain, e, Int.toNat_natCast]
  rw [if_pos ⟨by positivity, by exact_mod_cast h⟩]
theorem flat_list {α β : Type} [Inhabited α] (g : β → List α) {w : ℕ} {l : List β} (hg : ∀ c ∈ l, (g c).length = w) {i r : ℕ} {x}
    (hi : l[i]? = some x) (hr : r < w) : (l.flatMap g)[i * w + r]! = (g x)[r]! := by
  induction l generalizing i with
  | nil => cases hi
  | cons y l ih =>
    have := hg y (.head _)
    rw [List.flatMap_cons, List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD]
    cases i with
    | zero => cases hi; rw [List.getElem?_append_left (by omega), Nat.zero_mul, Nat.zero_add]
    | succ i =>
      rw [List.getElem?_append_right (by rw [this]; nlinarith), this, show (i + 1) * w + r - w = i * w + r by rw [Nat.succ_mul]; omega,
        ← List.getElem!_eq_getElem?_getD, ← List.getElem!_eq_getElem?_getD]
      exact ih (fun c m => hg c (.tail _ m)) hi

section Points
variable [X : Engine] {k : Share} {m : ℕ} {s : Script} {held : List Held} {gate : List ℕ} {a r : ℕ}
theorem top_lane {first n T} (e : points k m s held gate (.top a r first n) = .inl T) (R : Type) [CommRing R] (z : ℕ → R) (i) (hi : i < n) :
    point z m T i = point z m held[a]!.low.w1[r]! (first + i) := by
  cases e
  exact Finset.sum_congr rfl fun c hc => by rw [plane_planes _ (Finset.mem_range.1 hc) hi]; simp [hi]
theorem band_lane {first n M} (e : points k m s held gate (.band first n) = .inr M) (le : first + n ≤ s.doubts.length) (i) (hi : i < n) :
    M[i]! = gate[s.doubts[first + i]!]! := by
  cases e
  rw [getElem!_pos _ i (by simp; omega), getElem!_pos s.doubts (first + i) (by omega)]; simp
/-- The dots of Fetch and Shift at slot j of the test, on any vectors a and b that the party's items hold there. -/
theorem dot_lanes (P : ExactSeeds.Part) (j : ℕ) {I O Z i} (fits : (held[a]!.near (Script.number P)).Fits s.p (partKind (Script.number P)))
    (hi : (s.tries[a]!.facts.heldIn s.p (Script.number P) r)[i]? = some j) (e1 : points k m s held gate (.inner a (Script.number P) r) = .inr I)
    (e2 : points k m s held gate (.outer a (Script.number P) r) = .inr O) (e3 : points k m s held gate (.masks a (Script.number P) r) = .inr Z) :
    let (y, cols) := (held[a]!.near (Script.number P), (s.tries[a]!.facts.heldIn s.p (Script.number P) r).length)
    Z[i]! = y.zeta[j]! ∧ ∀ (v : Usize → ℕ → Fp) b l (A B : ℕ → Fp), (∀ c, v b c = (I[c]! : ℕ)) → (∀ c, v l c = (O[c]! : ℕ)) →
      (∀ c < P.width, B c = (y.b[P.width * j + c]! : ℕ)) → (∀ h < P.height, A h = (y.a[P.height * j + h]! : ℕ)) →
      (∀ h : Fin P.height, (Script.plain l 0).at v (P.height * cols) cols 0 h i = A h) ∧
      (∀ e (E : ℕ → ℕ → Fp), (∀ h < P.height, ∀ c < P.width, v e (P.width * h + c) = E h c) → ∀ h : Fin P.height,
        dotAt v (Script.plain e P.width) (Script.plain b P.width) ⟨1, P.height, cols, P.width⟩ (P.height * P.width) (cols * P.width)
          (h * cols + i) = ∑ c ∈ Finset.range P.width, B c * E h c) ∧
      ∀ w (F : Fin P.height → Fp), (∀ h : Fin P.height, v w (h * cols + i) = F h) →
        dotAt v (Script.plain l 0) (Script.plain w 0) ⟨cols, 1, 1, P.height⟩ (P.height * cols) (P.height * cols) i = ∑ h : Fin P.height, A h * F h := by
  dsimp only
  cases e1; cases e2; cases e3
  have sz : 2 ^ (partShape (Script.number P)).inner = P.width ∧ (partShape (Script.number P)).rows = P.height ∧ 0 < P.width := by
    cases P <;> simp [partShape, partKind, shape, Shape.rows, Script.number, ExactSeeds.Part.width, ExactSeeds.Part.height]
  generalize hL : s.tries[a]!.facts.heldIn s.p (Script.number P) r = L at hi ⊢
  have lt : ∀ c ∈ L, c < (partShape (Script.number P)).slots := fun c m => by
    rw [← hL] at m; exact List.mem_range.1 (List.mem_filter.1 m).1
  obtain ⟨il, ij⟩ := List.getElem?_eq_some_iff.1 hi
  have lb : (held[a]!.near (Script.number P)).b.length = (partShape (Script.number P)).slots * P.width := sz.1 ▸ fits.2.2.1.1
  refine ⟨by rw [getElem!_pos _ i (by simpa using il)]; simp [ij], fun v b l A B hb hl ub ua => ?_⟩
  have c (h : Fin P.height) : (h : ℕ) < P.height * L.length / L.length := by rw [Nat.mul_div_cancel _ (by omega)]; exact h.2
  have left (h : Fin P.height) : (Script.plain l 0).at v (P.height * L.length) L.length 0 h i = A h := by
    rw [side_at v l 0 _ L.length _ h i (by simpa using c h), ua h h.2, hl]
    simp only [Nat.mul_zero, Nat.zero_add, sz.2.1]
    rw [flat_list _ (w := L.length) (by simp) (List.getElem?_range h.2) il, getElem!_pos _ i (by simpa using il)]
    simp [ij]
  refine ⟨left, fun e E he h => ?_, fun w F hw => ?_⟩
  · have d : (h * L.length + i) / L.length = h ∧ (h * L.length + i) % L.length = i := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.add_mul_mod_self_right, Nat.div_eq_of_lt il, Nat.mod_eq_of_lt il]; simp
    simp only [dotAt, Nat.div_one, Nat.mod_one, d]
    refine Finset.sum_congr rfl fun c hc => ?_
    have hc := Finset.mem_range.1 hc
    rw [side_at v e P.width _ 1 h c 0 (by have := h.2; rw [Nat.div_one]; nlinarith), side_at v b P.width _ 1 i c 0 (by rw [Nat.div_one]; nlinarith),
      mul_comm, ub c hc, hb]
    simp only [Nat.mul_one, Nat.add_zero, sz.1]
    rw [Nat.mul_comm (h : ℕ), he h h.2 c hc, flat_list _ (w := P.width) (fun c m => by
      have := lt c m; simp only [List.length_take, List.length_drop, lb]; exact min_eq_left (by
        rw [Nat.mul_comm P.width, ← Nat.sub_mul]; exact Nat.le_mul_of_pos_left _ (by omega))) hi hc]
    congr 2
    simp only [List.getElem!_eq_getElem?_getD, List.getElem?_take, if_pos hc, List.getElem?_drop]
  · simp only [dotAt, Nat.div_eq_of_lt il, Nat.mod_eq_of_lt il, Nat.zero_div, Nat.zero_mod]
    rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [left h, side_at v w 0 _ L.length _ h i (by simpa using c h)]
    simp only [Nat.mul_zero, Nat.zero_add, hw]
end Points

theorem dots : GivesDots := by
  intro X k m s held gate a r
  refine ⟨fun _ _ _ e => top_lane e, fun _ _ _ e => band_lane e, fun Γ G x u A =>
    ⟨fun first n T z p b e i hi h => (top_lane e _ z i hi).trans h.symm, fun first n M e le h i hi p hp ep => ?_⟩, ?_⟩
  · simp only [Shares.Engine.Seen.line, if_pos hp, h, vector, band_lane e le i hi, ← ep, List.getElem!_eq_getElem?_getD,
      List.getD_eq_getElem?_getD]; rfl
  intro Γ G x u ⟨P, j⟩ I O Z i
  dsimp only
  intro fits hi e1 e2 e3
  obtain ⟨z, dot⟩ := dot_lanes P j fits hi e1 e2 e3
  refine ⟨z, fun h A => by rw [z]; exact h, fun v e b l w hb hl ub ua => ?_⟩
  obtain ⟨left, inner, outer⟩ := dot v b l _ _ hb hl ub ua
  refine ⟨inner e _, outer w _, fun he => ?_⟩
  rw [Finset.sum_range]
  exact Finset.sum_congr rfl fun g _ => by rw [left g, inner e _ he g]; rfl

end Refine.Yedoma.Sign
