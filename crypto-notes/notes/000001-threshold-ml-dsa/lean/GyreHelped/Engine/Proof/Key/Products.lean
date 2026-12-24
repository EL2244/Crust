import GyreHelped.Engine.Statement.KeyCircuit
/-! # Batch 2 gives the signing layer's σ

Each kept show of batch 2 gives back, in the clear, the value of its pairs: the mask cancels. The pairs of coordinate `c` sum to
coordinate `c` of the product in the lock field, and the slot structure turns the products into `σ`. -/
noncomputable section
namespace GyreHelped.Engine.Key
open Classical Finset Function Common Polynomial
open GyreHelped.Layer (LockField)
open scoped BigOperators

/-- Lists of length `m` laid end to end: entry `i m + j` is entry `j` of list `i`. -/
theorem getD_flatten {β : Type} (m : ℕ) (d : β) : ∀ (ls : List (List β)), (∀ l ∈ ls, l.length = m) →
    ∀ (i j : ℕ), j < m → ls.flatten.getD (i * m + j) d = (ls.getD i []).getD j d
  | [], _, i, j, _ => by simp
  | l :: ls, hl, i, j, hj => by
    have hl0 : l.length = m := hl l List.mem_cons_self
    rcases i with _ | i
    · rw [List.flatten_cons, zero_mul, zero_add, List.getD_cons_zero, List.getD_append _ _ _ _ (by omega)]
    · rw [List.flatten_cons, List.getD_append_right _ _ _ _ (by rw [hl0]; nlinarith), List.getD_cons_succ, hl0,
        show (i + 1) * m + j - m = i * m + j by rw [Nat.add_mul, one_mul]; omega]
      exact getD_flatten m d ls (fun l' h' => hl l' (List.mem_cons_of_mem _ h')) i j hj

theorem length_flatten_const {β : Type} (m : ℕ) : ∀ (ls : List (List β)), (∀ l ∈ ls, l.length = m) →
    ls.flatten.length = ls.length * m
  | [], _ => by simp
  | l :: ls, hl => by
    rw [List.flatten_cons, List.length_append, hl l List.mem_cons_self,
      length_flatten_const m ls (fun l' h' => hl l' (List.mem_cons_of_mem _ h')), List.length_cons, Nat.add_mul, one_mul,
      Nat.add_comm]

theorem getD_map_finRange {β : Type} {n : ℕ} (h : Fin n → β) (d : β) (i : Fin n) :
    ((List.finRange n).map h).getD i d = h i := by
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_finRange]
  rfl

theorem length_prodShows {S : Type} [AddCommGroup S] [Module Fq S] {L : LockField} (sl : Slots L) (N : ℕ)
    (K : Fin N → Fin L.ℓ → Fin sl.d → S) (base : Fin 256 → Fin sl.d → S) :
    (prodShows sl N K base).length = N * 256 * sl.d := by
  rw [prodShows, List.flatMap_def, length_flatten_const (256 * sl.d), List.length_map, List.length_finRange, Nat.mul_assoc]
  intro l hl
  obtain ⟨i, _, rfl⟩ := List.mem_map.1 hl
  rw [List.flatMap_def, length_flatten_const sl.d, List.length_map, List.length_finRange]
  intro l' hl'
  obtain ⟨p, _, rfl⟩ := List.mem_map.1 hl'
  rw [List.length_map, List.length_finRange]

theorem getD_prodShows {S : Type} [AddCommGroup S] [Module Fq S] {L : LockField} (sl : Slots L) (N : ℕ)
    (K : Fin N → Fin L.ℓ → Fin sl.d → S) (base : Fin 256 → Fin sl.d → S) (i : Fin N) (p : Fin 256) (c : Fin sl.d)
    (dflt : Show S) :
    (prodShows sl N K base).getD (prodPlace sl.d i p c) dflt = sl.mulShow (K i (sl.slot p)) (base p) 0 c := by
  have e : prodPlace sl.d i p c = i * (256 * sl.d) + (p * sl.d + c) := by unfold prodPlace; ring
  have hin (i : Fin N) : ∀ l ∈ (List.finRange 256).map (fun p => (List.finRange sl.d).map fun c =>
      sl.mulShow (K i (sl.slot p)) (base p) 0 c), l.length = sl.d := by
    intro l hl
    obtain ⟨p, _, rfl⟩ := List.mem_map.1 hl
    rw [List.length_map, List.length_finRange]
  rw [prodShows, List.flatMap_def, e, getD_flatten (256 * sl.d) dflt _ ?_ _ _ (by nlinarith [p.2, c.2]),
    getD_map_finRange, List.flatMap_def, getD_flatten sl.d dflt _ (hin i) _ _ c.2, getD_map_finRange, getD_map_finRange]
  intro l hl
  obtain ⟨i, _, rfl⟩ := List.mem_map.1 hl
  rw [List.flatMap_def, length_flatten_const sl.d _ (hin i), List.length_map, List.length_finRange]

/-- In the clear, batch 2 gives each product as the value of its pairs. -/
theorem products_run {L : LockField} (sl : Slots L) (N : ℕ) (K : Fin N → Fin L.ℓ → Fin sl.d → Fin 1 → Fq)
    (base : Fin 256 → Fin sl.d → Fin 1 → Fq) (τ : ℕ → Fin 1 → Fq) (i : Fin N) (p : Fin 256) (c : Fin sl.d) :
    (products LinearMap.id sl N K base τ).run.2 i p c =
      ((sl.mulShow (K i (sl.slot p)) (base p) 0 c).pairs.map fun q => q.1 * q.2).sum := by
  have hi : prodPlace sl.d i p c < N * 256 * sl.d := by
    unfold prodPlace; nlinarith [i.2, p.2, c.2]
  have hl := length_prodShows sl N K base
  have e : (products LinearMap.id sl N K base τ).run.2 i p c =
      ((((prodShows sl N K base).mapIdx fun u x => (⟨x.pairs, x.lin - τ u⟩ : Show (Fin 1 → Fq))).map Show.value).mapIdx
        fun u ou => kept LinearMap.id (τ u) ou).getD (prodPlace sl.d i p c) 0 := rfl
  rw [e, List.getD_eq_getElem _ _ (by simpa [hl] using hi), List.getElem_mapIdx, List.getElem_map, List.getElem_mapIdx]
  have hs := getD_prodShows sl N K base i p c ⟨[], 0⟩
  rw [List.getD_eq_getElem _ _ (by rw [hl]; exact hi)] at hs
  rw [hs]
  simp only [kept, Show.value, Slots.mulShow, LinearMap.id_apply]
  abel

/-- Coordinate `c` of a product in the lock field, by the structure constants. -/
theorem coords_mul {L : LockField} (sl : Slots L) (x y : Fin sl.d → Fq) (c : Fin sl.d) :
    sl.coords (sl.elt x * sl.elt y) c = ∑ a, x a * ∑ b, sl.mulCoef a b c * y b := by
  have e : sl.elt x * sl.elt y = ∑ a, ∑ b, (x a * y b) • (sl.basis a * sl.basis b) := by
    rw [Slots.elt, Slots.elt, Module.Basis.equivFun_symm_apply, Module.Basis.equivFun_symm_apply, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => smul_mul_smul_comm _ _ _ _
  rw [e, Slots.coords, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_sum, Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul, Slots.mulCoef]
  ring

theorem elt_coords {L : LockField} (sl : Slots L) (y : L.F) : sl.elt (sl.coords y) = y :=
  sl.basis.equivFun.symm_apply_apply y

/-- On values, a helper's `Σ̂` is the slot structure's. -/
theorem baseAt_lane {L : LockField} (sl : Slots L) (A : Mat) (v : Vec 5 Fq) (p : Fin 256) (c : Fin sl.d) :
    sl.baseAt A (fun x (_ : Fin 1) => v x) p c = fun _ => sl.coords (sl.base A v p) c := by
  funext e
  have hv : v = ∑ x, v x • (Pi.single x 1 : Vec 5 Fq) := by
    funext y; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hv]
  rw [Slots.baseAt, Finset.sum_apply, map_sum, Finset.sum_apply, Slots.coords, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [map_smul, Pi.smul_apply, smul_eq_mul]
  ring

set_option maxRecDepth 10000 in
theorem baseAt_lane' {L : LockField} (sl : Slots L) (A : Mat) (v : Vec 5 Fq) (p : Fin 256) :
    sl.baseAt A (fun x (_ : Fin 1) => v x) p = fun b (_ : Fin 1) => sl.coords (sl.base A v p) b := by
  funext b
  exact baseAt_lane sl A v p b

/-- The value of a product's show on the lanes of two field elements. -/
theorem mulShow_value {L : LockField} (sl : Slots L) (x y : Fin sl.d → Fq) (c : Fin sl.d) (e : Fin 1) :
    (((sl.mulShow (fun a (_ : Fin 1) => x a) (fun b (_ : Fin 1) => y b) 0 c).pairs.map
      fun (q : (Fin 1 → Fq) × (Fin 1 → Fq)) => q.1 * q.2).sum) e = sl.coords (sl.elt x * sl.elt y) c := by
  simp only [Slots.mulShow, List.map_map]
  rw [← List.ofFn_eq_map, List.sum_ofFn, Finset.sum_apply, coords_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Function.comp, Pi.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- **Batch 2 gives the signing layer's `σ`.** -/
theorem sigma_of_products : Products := by
  intro L sl N A s K τ i k c
  funext e
  rw [sigmaOf, Finset.sum_apply]
  have h1 (p : Fin 256) : (sl.weight k p • (products LinearMap.id sl N (fun i a c _ => sl.coords (K i a) c)
      (sl.baseAt A fun x _ => modq s.1 x) τ).run.2 i p c) e =
      sl.weight k p * sl.coords (K i (sl.slot p) * sl.base A (modq s.1) p) c := by
    rw [Pi.smul_apply, smul_eq_mul, products_run]
    congr 1
    rw [baseAt_lane', mulShow_value, elt_coords, elt_coords]
  rw [Finset.sum_congr rfl fun p _ => h1 p, Slots.sigma_eq, Slots.coords, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul]
  rfl
end GyreHelped.Engine.Key
