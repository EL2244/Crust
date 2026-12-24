import RobustTables.Statement.Coded.Forms

/-! # Accounts on finite data: rows in one ring -/
noncomputable section
namespace RobustTables.Coded
open Finset Function Common RobustTools Classical
variable {W W' K η : Type} [CommRing K]

theorem Lin.eval_rename (f : W → W') (a : Lin W K) (u : W' → K) : (a.rename f).eval u = a.eval (u ∘ f) := by
  simp only [Lin.eval, Lin.rename, List.map_map]; rfl
theorem Lin.eval_add (a b : Lin W K) (u : W → K) : (a.add b).eval u = a.eval u + b.eval u := by
  simp only [Lin.eval, Lin.add, List.map_append, List.sum_append]; ring
theorem Row.eval_read (pt : η → W → K) (q : Row W K) (v : η) : (q.read pt).eval v = q.eval (pt v) := by
  simp only [Quad.eval, Row.read, Row.eval, List.map_map]; rfl
/-- The points of a hand and of inputs on all wires. -/
abbrev both (pt : η → W → K) (v : η × (ℕ → K)) : W ⊕ ℕ → K := Sum.elim (pt v.1) v.2
theorem Row.less_read (pt : η → W → K) (q : Row W K) (i : ℕ) : (q.read pt).less i = (q.less i).read (both pt) := by
  simp only [Quad.less, Row.read, Row.less, Row.each, List.map_map, Quad.mk.injEq]
  refine ⟨List.map_congr_left fun y _ => ?_, funext fun v => ?_⟩
  · simp only [comp_apply, Lin.eval_rename]; rfl
  · rw [Lin.eval_add, Lin.eval_rename]
    simp only [Lin.eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, both, Sum.elim_inr]
    have : (Sum.elim (pt v.1) v.2 ∘ Sum.inl) = pt v.1 := rfl
    rw [this]; ring
namespace Sheet
variable (x : Sheet W K) (pt : η → W → K)
theorem all_read : (x.read pt).all = (x.all.map (·.read (both pt))).zipIdx := by
  simp only [Claim.all, Sheet.read, Sheet.all, List.map_append]
  congr 2
  apply List.ext_getElem
  · simp
  · intro i h h'
    simp [Row.less_read]
theorem all_read' : (x.read pt).all = x.all.zipIdx.map fun y => (y.1.read (both pt), y.2) := by
  rw [all_read, List.zipIdx_map]; rfl
theorem length_all : (x.read pt).all.length = x.all.length := by simp [all_read]
theorem products_read : (x.read pt).products =
    x.all.zipIdx.flatMap fun y => y.1.prods.map fun z => (y.2, fun v => z.1.eval (both pt v), fun v => z.2.eval (both pt v)) := by
  simp only [Claim.products, all_read', List.flatMap_map, Row.read, List.map_map]; rfl
theorem length_flat {β : Type} (g : Row (W ⊕ ℕ) K × ℕ → Lin (W ⊕ ℕ) K × Lin (W ⊕ ℕ) K → β) :
    (x.all.zipIdx.flatMap fun y => y.1.prods.map (g y)).length = x.count := by
  simp only [List.length_flatMap, List.length_map, Sheet.count]
  congr 1
  conv_rhs => rw [← List.zipIdx_map_fst 0 x.all, List.map_map]
  rfl
theorem length_products : (x.read pt).products.length = x.count := by rw [products_read]; exact x.length_flat _
theorem plain_iff : (x.read pt).Plain ↔ x.count = 0 := by rw [Claim.Plain, ← List.length_eq_zero_iff, length_products]
theorem ok_iff (cap : ℕ) : (x.read pt).Ok cap ↔ x.ok cap := by
  have hb : (x.read pt).blocks = x.blocks := rfl
  simp only [Claim.Ok, length_all, plain_iff, length_products, hb, Sheet.ok]
  split_ifs with h <;> simp
theorem holds_iff (v : η × (ℕ → K)) : (x.read pt).Holds v ↔ x.holds (both pt v) := by
  simp only [Claim.Holds, all_read', Sheet.holds, List.all_eq_true, decide_eq_true_eq, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, Row.eval_read]
  constructor
  · intro h q hq
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
    exact h (x.all[i], i) (List.mk_mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem hi))
  · intro h y hy
    exact h _ (List.fst_mem_of_mem_zipIdx hy)
theorem wires_read (h : η × (Mask → K)) (e : List K) : both pt ((x.read pt).wires h fun i => e.getD i 0) = x.wires (pt h.1) h.2 e := by
  simp only [both, Claim.wires, Sheet.wires, Sheet.read, List.length_map]
end Sheet

/-! ## Degree -/
section Degree
variable {A : Submodule K (η → K)}
theorem affine_zero : Affine (J := ℕ) A fun _ => 0 := ⟨0, A.zero_mem, 0, fun _ _ => by simp⟩
theorem affine_add {φ ψ : η × (ℕ → K) → K} (a : Affine A φ) (b : Affine A ψ) : Affine A fun v => φ v + ψ v := by
  obtain ⟨a, ha, l, e⟩ := a; obtain ⟨b, hb, l', e'⟩ := b
  exact ⟨a + b, A.add_mem ha hb, l + l', fun u v => by simp only [e, e', Pi.add_apply, LinearMap.add_apply]; ring⟩
theorem affine_mul (k : K) {φ : η × (ℕ → K) → K} (a : Affine A φ) : Affine A fun v => k * φ v := by
  obtain ⟨a, ha, l, e⟩ := a
  exact ⟨k • a, A.smul_mem k ha, k • l, fun u v => by simp only [e, Pi.smul_apply, LinearMap.smul_apply, smul_eq_mul]; ring⟩
theorem affine_wire {pt : η → W → K} (hp : ∀ y, (pt · y) ∈ A) (y : W ⊕ ℕ) : Affine A fun v => both pt v y := by
  rcases y with y | i
  · exact ⟨_, hp y, 0, fun _ _ => by simp [both]⟩
  · exact ⟨0, A.zero_mem, LinearMap.proj i, fun _ _ => by simp [both]⟩
theorem affine_eval (one : 1 ∈ A) {pt : η → W → K} (hp : ∀ y, (pt · y) ∈ A) (a : Lin (W ⊕ ℕ) K) : Affine A fun v => a.eval (both pt v) := by
  obtain ⟨k, l⟩ := a
  simp only [Lin.eval]
  refine affine_add ⟨k • 1, A.smul_mem k one, 0, fun _ _ => by simp⟩ ?_
  induction l with
  | nil => exact affine_zero
  | cons y l ih => simpa only [List.map_cons, List.sum_cons] using affine_add (affine_mul y.1 (affine_wire hp y.2)) ih
theorem Sheet.straight (one : 1 ∈ A) {pt : η → W → K} (hp : ∀ y, (pt · y) ∈ A) (x : Sheet W K) : ∀ y ∈ (x.read pt).all, y.1.All (Affine A) := by
  intro y hy
  rw [Sheet.all_read'] at hy
  obtain ⟨z, -, rfl⟩ := List.mem_map.1 hy
  refine ⟨fun w hw => ?_, affine_eval one hp _⟩
  obtain ⟨u, -, rfl⟩ := List.mem_map.1 hw
  exact ⟨affine_eval one hp _, affine_eval one hp _⟩
end Degree

end RobustTables.Coded
