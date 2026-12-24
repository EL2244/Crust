import Refine.LargeEngine.Statement.Frames
import Refine.LargeEngine.Proof.Traced
/-! # Rows that fix all unknowns -/
noncomputable section
namespace Refine.LargeEngine.Proof.Informs
open Finset Classical Refine.SeedEngine
open large_engine.base (Ring)
variable {α : Type} {p d : ℕ} {row : α → ℕ → ℤ}

/-- Unknowns on which all rows of l vanish modulo p are zero. -/
def Fixes (p d : ℕ) (row : α → ℕ → ℤ) (l : List α) : Prop :=
  ∀ a : ℕ → ℤ, (∀ x ∈ l, ∑ u ∈ range d, (row x u : ZMod p) * a u = 0) → ∀ u < d, (a u : ZMod p) = 0
theorem Fixes.mono {l l' : List α} (h : Fixes p d row l) (sub : ∀ x ∈ l, x ∈ l') : Fixes p d row l' :=
  fun a ha => h a fun x hx => ha x (sub x hx)
theorem Fixes.congr {row' : α → ℕ → ℤ} {l : List α} (h : Fixes p d row l) (e : ∀ x ∈ l, ∀ u < d, (row x u : ZMod p) = row' x u) :
    Fixes p d row' l :=
  fun a ha => h a fun x hx => (sum_congr rfl fun u hu => by rw [e x hx u (mem_range.1 hu)]).trans (ha x hx)
/-- Unit rows fix the unknowns. -/
theorem fixes_of_units {l : List α} (h : ∀ k < d, ∃ x ∈ l, ∀ u, row x u = if u = k then 1 else 0) : Fixes p d row l := by
  intro a ha k hk
  obtain ⟨x, hx, e⟩ := h k hk
  simpa [e, hk] using ha x hx

/-- The row of x as a vector. -/
def rowOf (p d : ℕ) (row : α → ℕ → ℤ) (x : α) : Fin d → ZMod p := fun u => row x u
theorem Fixes.vector {l : List α} (h : Fixes p d row l) (a : Fin d → ZMod p) (ha : ∀ x ∈ l, rowOf p d row x ⬝ᵥ a = 0) : a = 0 := by
  let b : ℕ → ℤ := fun u => if h : u < d then (a ⟨u, h⟩).cast else 0
  have e (u : Fin d) : (b u : ZMod p) = a u := by simp [b]
  funext u
  rw [← e u]
  refine h b (fun x hx => ?_) u u.2
  rw [← ha x hx, sum_range]
  exact sum_congr rfl fun u _ => by rw [e u]; rfl
theorem fixes_of_vector {l : List α} (h : ∀ a : Fin d → ZMod p, (∀ x ∈ l, rowOf p d row x ⬝ᵥ a = 0) → a = 0) : Fixes p d row l := by
  intro a ha u hu
  refine congrFun (h (fun u => a u) fun x hx => ?_) ⟨u, hu⟩
  rw [← ha x hx, sum_range]
  rfl
/-- The span of the rows of l. -/
def spanOf (p d : ℕ) (row : α → ℕ → ℤ) (l : List α) : Submodule (ZMod p) (Fin d → ZMod p) :=
  Submodule.span (ZMod p) (rowOf p d row '' {y | y ∈ l})
theorem span_dot {l : List α} {a v : Fin d → ZMod p} (ha : ∀ x ∈ l, rowOf p d row x ⬝ᵥ a = 0) (hv : v ∈ spanOf p d row l) : v ⬝ᵥ a = 0 := by
  induction hv using Submodule.span_induction with
  | mem v hv => obtain ⟨x, hx, rfl⟩ := hv; exact ha x hx
  | zero => simp
  | add _ _ _ _ h h' => rw [add_dotProduct, h, h', add_zero]
  | smul _ _ _ h => rw [smul_dotProduct, h, smul_zero]
theorem span_mono {l l' : List α} (h : ∀ x ∈ l, x ∈ l') : spanOf p d row l ≤ spanOf p d row l' :=
  Submodule.span_mono (Set.image_mono h)
theorem mem_spanOf {l : List α} {x : α} (h : x ∈ l) : rowOf p d row x ∈ spanOf p d row l := Submodule.subset_span ⟨x, h, rfl⟩

/-- One step of the choice. -/
def pick (p d : ℕ) (row : α → ℕ → ℤ) (T : List α) (x : α) : List α :=
  if T.length < d ∧ rowOf p d row x ∉ spanOf p d row T then T ++ [x] else T
theorem independentOf_eq (l : List α) : independentOf p d row l = l.foldl (pick p d row) [] := rfl
theorem independentOf_snoc (l : List α) (x : α) : independentOf p d row (l ++ [x]) = pick p d row (independentOf p d row l) x := by
  rw [independentOf_eq, List.foldl_append]; rfl
theorem independentOf_sublist (l : List α) : (independentOf p d row l).Sublist l := by
  induction l using List.reverseRecOn with
  | nil => exact .slnil
  | append_singleton l x ih =>
    rw [independentOf_snoc, pick]
    split
    exacts [ih.append_right _, ih.trans (List.sublist_append_left ..)]
/-- Once d items are taken, nothing more is. -/
theorem independentOf_append {l : List α} (h : (independentOf p d row l).length = d) (l' : List α) :
    independentOf p d row (l ++ l') = independentOf p d row l := by
  induction l' using List.reverseRecOn with
  | nil => rw [List.append_nil]
  | append_singleton l' x ih => rw [← List.append_assoc, independentOf_snoc, ih, pick, if_neg fun c => by omega]

variable [Fact p.Prime]
theorem taken (l : List α) : let T := independentOf p d row l
    T.length ≤ d ∧ T.length ≤ Module.finrank (ZMod p) (spanOf p d row T) ∧ (T.length < d → ∀ x ∈ l, rowOf p d row x ∈ spanOf p d row T) := by
  induction l using List.reverseRecOn with
  | nil => simp [independentOf]
  | append_singleton l x ih =>
    obtain ⟨le, rank, all⟩ := ih
    rw [independentOf_snoc, pick]
    by_cases c : (independentOf p d row l).length < d ∧ rowOf p d row x ∉ spanOf p d row (independentOf p d row l)
    · rw [if_pos c]
      have sub := span_mono (p := p) (d := d) (row := row) fun y (hy : y ∈ independentOf p d row l) => List.mem_append_left [x] hy
      have new := mem_spanOf (p := p) (d := d) (row := row) (List.mem_append_right (independentOf p d row l) (List.mem_singleton_self x))
      have := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne sub fun e => c.2 (e ▸ new))
      refine ⟨by simp; omega, by simp; omega, fun _ y hy => ?_⟩
      rcases List.mem_append.1 hy with hy | hy
      exacts [sub (all c.1 y hy), List.mem_singleton.1 hy ▸ new]
    · rw [if_neg c]
      refine ⟨le, rank, fun lt y hy => ?_⟩
      rcases List.mem_append.1 hy with hy | hy
      exacts [all lt y hy, List.mem_singleton.1 hy ▸ not_not.1 fun n => c ⟨lt, n⟩]
/-- Fewer than d rows do not fix d unknowns. -/
theorem Fixes.le_length {l : List α} (h : Fixes p d row l) : d ≤ l.length := by
  let M : Matrix (Fin l.length) (Fin d) (ZMod p) := fun i => rowOf p d row l[i]
  have inj : Function.Injective M.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    refine fun a ha => h.vector a fun x hx => ?_
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    exact congrFun ha ⟨i, hi⟩
  simpa using LinearMap.finrank_le_finrank_of_injective inj
/-- If the rows of l fix the unknowns, d items are taken and their rows fix the unknowns. -/
theorem Fixes.taken {l : List α} (h : Fixes p d row l) : (independentOf p d row l).length = d ∧ Fixes p d row (independentOf p d row l) := by
  obtain ⟨le, rank, all⟩ := Informs.taken (p := p) (d := d) (row := row) l
  have fix : Fixes p d row (independentOf p d row l) := by
    refine fixes_of_vector fun a ha => ?_
    rcases le.lt_or_eq with lt | e
    · exact h.vector a fun x hx => span_dot ha (all lt x hx)
    · have top : spanOf p d row (independentOf p d row l) = ⊤ :=
        Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) (by simpa [e] using rank))
      funext u
      simpa using span_dot ha (v := Pi.single u 1) (top ▸ Submodule.mem_top)
  exact ⟨le_antisymm le fix.le_length, fix⟩
/-- If the first d rows fix the unknowns, they are taken. -/
theorem Fixes.first {l : List α} (h : Fixes p d row (l.take d)) : independentOf p d row l = l.take d := by
  conv_lhs => rw [← List.take_append_drop d l, independentOf_append h.taken.1]
  exact (independentOf_sublist _).eq_of_length_le (by rw [h.taken.1]; simp)
/-- A square matrix whose rows fix the unknowns is a unit. -/
theorem unit_of_fixes {M : Mat} (h : Fixes p M.rows M.val (List.range M.rows)) : IsUnit (M.modulo p) := by
  rw [← Matrix.mulVec_injective_iff_isUnit, ← Matrix.coe_mulVecLin, ← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  exact fun a ha => h.vector a fun x hx => congrFun ha ⟨x, List.mem_range.1 hx⟩
omit [Fact p.Prime] in
theorem Fixes.places {l : List α} (h : Fixes p d row l) (z : α) : Fixes p d (fun i => row (l.getD i z)) (List.range l.length) := by
  refine fun a ha => h a fun x hx => ?_
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  simpa [hi] using ha i (List.mem_range.2 hi)

theorem det_modulo (M : Mat) (N : ℕ) :
    (M.modulo N).det = (Matrix.det (fun r c => M.val r c : Matrix (Fin M.rows) (Fin M.rows) ℤ) : ℤ) :=
  ((Int.castRingHom (ZMod N)).map_det _).symm
instance primeSize {ρ : Ring} : Fact (size (primeOf ρ)).Prime := by
  cases ρ <;> first | exact Nat.fact_prime_two | exact (inferInstance : Fact q.Prime)
/-- A matrix is a unit if it is one modulo 2 or q. -/
theorem unit_lifts (ρ : Ring) {M : Mat} (h : IsUnit (M.modulo (size (primeOf ρ)))) : IsUnit (M.modulo (pub ρ)) := by
  by_cases e : ρ = .Q
  · subst e; exact h
  have two : size (primeOf ρ) = 2 := by cases ρ <;> first | rfl | exact absurd rfl e
  rw [Matrix.isUnit_iff_isUnit_det, det_modulo] at h ⊢
  refine odd_unit e ?_
  have := mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 h.ne_zero
  rw [two] at this
  omega

end Refine.LargeEngine.Proof.Informs
