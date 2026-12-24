import LargeTables.Proof.Rings.Basic

/-! # Filling, values of shapes, lanes and maps between rings -/
noncomputable section
namespace LargeTables
open Finset Function Classical SeedEngine Polynomial
namespace Ring
variable {H σ : Type} {k k' : Ring H σ} {S S' B : Finset H} {d : ℕ} {y y' : H → k.P} {m m' : σ → k.P} {U : Finset σ}

theorem nodes_apart (k : Ring H σ) (T : Finset (σ ⊕ H)) : ∀ u ∈ T, ∀ v ∈ T, u ≠ v → IsUnit (Sum.elim k.slots.a k.pts.x u - Sum.elim k.slots.a k.pts.x v) := by
  rintro (s | j) - (t | l) - ne
  exacts [k.slots.apart s t fun e => ne (e ▸ rfl), k.slots.slot s l, (k.slots.slot t).symm j, k.pts.apart j l fun e => ne (e ▸ rfl)]
theorem fill_eq (U : Finset σ) (B : Finset H) (m : σ → k.P) (y : H → k.P) (j : H) : k.fill U B m y j =
    (Interp.through (Sum.elim k.slots.a k.pts.x) (U.disjSum B) (Sum.elim m y)).eval (k.pts.x j) := by
  rw [Interp.eval_through, fill, lagrange]; refine sum_congr rfl fun _ _ => ?_
  rw [mul_comm]; congr; exact Subsingleton.elim ..
/-- The filled points lie on a polynomial with these slots. -/
theorem has_fill (U : Finset σ) (B : Finset H) (m : σ → k.P) (y : H → k.P) (S : Finset H) :
    ∃ m', (∀ s ∈ U, m' s = m s) ∧ k.Has (.id _) S (#B + #U - 1) (k.fill U B m y) m' :=
  ⟨_, fun s hs => Interp.eval_through_node _ _ (k.nodes_apart _) (Sum.elim m y) (j := .inl s) (by simpa using hs),
    Interp.through (Sum.elim k.slots.a k.pts.x) (U.disjSum B) (Sum.elim m y),
    (Interp.natDegree_through ..).trans (by rw [card_disjSum]; omega), fun j _ => (fill_eq ..).symm, fun _ => rfl⟩
theorem fill_mem (U : Finset σ) (m : σ → k.P) (y : H → k.P) {l : H} (hl : l ∈ B) : k.fill U B m y l = y l := by
  rw [fill_eq]; exact Interp.eval_through_node _ _ (k.nodes_apart _) (Sum.elim m y) (j := .inr l) (by simpa using hl)
theorem fill_congr (hm : ∀ s ∈ U, m s = m' s) (hy : ∀ l ∈ B, y l = y' l) : k.fill U B m y = k.fill U B m' y' := by
  funext j; refine sum_congr rfl ?_
  rintro (s | l) hu
  · rw [Sum.elim_inl, Sum.elim_inl m', hm s (by simpa using hu)]
  · rw [Sum.elim_inr, Sum.elim_inr _ y', hy l (by simpa using hu)]
theorem fill_add (U : Finset σ) (B : Finset H) (m m' : σ → k.P) (y y' : H → k.P) (j : H) :
    k.fill U B (m + m') (y + y') j = k.fill U B m y j + k.fill U B m' y' j := by
  simp only [fill, lagrange, ← sum_add_distrib]
  refine sum_congr rfl ?_
  rintro (s | l) - <;> simp [add_mul]
theorem fill_zero (U : Finset σ) (B : Finset H) (j : H) : k.fill U B 0 0 j = 0 := by
  refine sum_eq_zero ?_
  rintro (s | l) - <;> simp
/-- Points on a polynomial of degree under #U + #B are filled from their slots and their points on B. -/
theorem Has.eq_fill (h : k.Has (.id _) S d y m) (hB : B ⊆ S) (hU : U.Nonempty) (hd : d ≤ #B + #U - 1) {j : H} (hj : j ∈ S) : y j = k.fill U B m y j := by
  obtain ⟨m', e, h'⟩ := has_fill U B m y S
  have := card_pos.2 hU
  exact ((h.mono hd).ext (U := U) h' hB (by omega) (fun s hs => (e s hs).symm) fun l hl => (fill_mem U m y hl).symm).1 j hj

/-! ## Values of shapes -/
theorem Has.values {h : k.Shape} (hy : k.Has (.id _) S d y m) (hS : S' ⊆ S) (hd : d < #S') :
    h.values S' y = fun s => if s ∈ h.used then m s else 0 := funext fun s => by rw [Shape.values, hy.extend hS hd]
theorem Shape.values_add (h : k.Shape) (S : Finset H) (y y' : H → k.P) : h.values S (fun j => y j + y' j) = h.values S y + h.values S y' :=
  funext fun s => by simp only [Shape.values, extend_add, Pi.add_apply]; split_ifs <;> simp
theorem Shape.values_sub (h : k.Shape) (S : Finset H) (y y' : H → k.P) : h.values S (fun j => y j - y' j) = h.values S y - h.values S y' :=
  funext fun s => by simp only [Shape.values, extend_sub, Pi.sub_apply]; split_ifs <;> simp
theorem Shape.values_congr (h : k.Shape) (e : ∀ j ∈ S, y j = y' j) : h.values S y = h.values S y' :=
  funext fun s => by simp only [Shape.values, extend_congr e]
theorem Shape.values_off (h : k.Shape) (S : Finset H) (y : H → k.P) {s : σ} (hs : s ∉ h.used) : h.values S y s = 0 := if_neg hs
theorem Shape.values_on (h : k.Shape) (S : Finset H) (y : H → k.P) {s : σ} (hs : s ∈ h.used) : h.values S y s = k.extend S y (k.slots.a s) := if_pos hs
theorem Shape.mem_domain [Fintype σ] {h : k.Shape} : m ∈ h.domain ↔ (∀ s ∉ h.used, m s = 0) ∧ ∀ i, guarded (h.guards i) m = 0 := Iff.rfl
theorem Shape.smul_mem [Fintype σ] {h : k.Shape} (c : k.A) (hm : m ∈ h.domain) : c • m ∈ h.domain :=
  ⟨fun s hs => by simp [hm.1 s hs], fun i => by
    have := hm.2 i
    simp only [guarded, Pi.smul_apply, mul_smul_comm, map_smul, ← smul_sum] at this ⊢
    rw [this, smul_zero]⟩
/-- A filled wire fits the degree of its shape and has the given values. -/
theorem fill_shape [Fintype H] [Fintype σ] {f : ℕ} (h : k.Shape) (hB : #B = f) (hd : h.deg f < Fintype.card H) (y : H → k.P) (hm : ∀ s ∉ h.used, m s = 0) :
    k.Fits univ (h.deg f) (k.fill h.used B m y) ∧ h.values univ (k.fill h.used B m y) = m := by
  obtain ⟨m', e, h'⟩ := has_fill h.used B m y univ
  rw [hB] at h'
  refine ⟨h'.fits, (h'.values subset_rfl hd).trans (funext fun s => ?_)⟩
  split_ifs with hs
  exacts [e s hs, (hm s hs).symm]
theorem Shape.deg_le [Fintype σ] (h : k.Shape) (f : ℕ) : h.deg f ≤ f + Fintype.card σ - 1 := by
  have := card_le_univ h.used; unfold Shape.deg; omega
/-- The public wire with these slots. -/
theorem has_known [Fintype σ] (m : σ → k.P) (S : Finset H) :
    k.Has (.id _) S (Fintype.card σ - 1) (fun j => ∑ s, k.slots.basis s (k.pts.x j) * m s) m := by
  refine ⟨Interp.through k.slots.a univ m, Interp.natDegree_through .., fun j _ => Interp.eval_through .., fun s =>
    Interp.eval_through_node _ _ (fun a _ b _ => k.slots.apart a b) m (mem_univ s)⟩

/-! ## Lanes -/
variable (k)
theorem tr_basis_dual (y : k.P) (t : Fin k.w) : k.tr (y * k.dual t) = k.basis.repr y t := by
  conv_lhs => rw [← k.basis.sum_repr y]
  simp only [sum_mul, smul_mul_assoc, map_sum, map_smul, k.pairs, smul_eq_mul, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true]
theorem tr_dual_basis (y : k.P) (t : Fin k.w) : k.tr (k.basis t * y) = k.dual.repr y t := by
  conv_lhs => rw [← k.dual.sum_repr y]
  simp only [mul_sum, mul_smul_comm, map_sum, map_smul, k.pairs, smul_eq_mul, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, if_true]
theorem tr_lane (b : k.Lane) (y : k.P) : k.tr (k.lane b * y) = k.out y b := by
  conv_rhs => rw [← k.basis.sum_repr y]
  simp only [lane, sum_mul, smul_mul_assoc, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact sum_congr rfl fun t _ => by rw [mul_comm (k.dual t), tr_basis_dual, mul_comm]
theorem out_inn (x : k.Lane → k.A) : k.out (k.inn x) = x := by simpa [k.inn_one] using k.out_mul x 1
theorem out_one : k.out 1 = 1 := by simpa [k.inn_one] using k.out_inn 1
theorem out_algebraMap (a : k.A) (b : k.Lane) : k.out (algebraMap k.A k.P a) b = a := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, k.out_one]; simp
/-- The form tr is perfect: an element that pairs to zero with all others is zero. -/
theorem eq_zero_of_tr {y : k.P} (h : ∀ z, k.tr (y * z) = 0) : y = 0 :=
  k.basis.ext_elem fun t => by rw [← tr_basis_dual, h, map_zero, Finsupp.zero_apply]
variable {k}

/-! ## Maps -/
theorem Has.moved (e : Map k k') (h : k.Has (.id _) S d y m) : k'.Has (.id _) S d (fun j => e.map (y j)) fun s => e.map (m s) :=
  h.map e.map e.point e.slot
/-- A reduction as a map of points. -/
def Down.map (e : Down k k') : Map k k' :=
  ⟨e.red.toAddMonoidHom, fun j y => by simp [e.point], fun s y => by simp [e.slot]⟩
theorem Has.red (e : Down k k') (h : k.Has (.id _) S d y m) : k'.Has (.id _) S d (fun j => e.red (y j)) fun s => e.red (m s) := h.moved e.map
theorem Map.extend (e : Map k k') (S : Finset H) (y : H → k.P) (s : σ) :
    k'.extend S (fun j => e.map (y j)) (k'.slots.a s) = e.map (k.extend S y (k.slots.a s)) := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp [Ring.extend]
  · have := card_pos.2 hS
    exact ((has_through (.id _) S y).moved e).extend subset_rfl (by omega) s
theorem Down.extend (e : Down k k') (S : Finset H) (y : H → k.P) (s : σ) :
    k'.extend S (fun j => e.red (y j)) (k'.slots.a s) = e.red (k.extend S y (k.slots.a s)) := e.map.extend S y s
end Ring
end LargeTables
