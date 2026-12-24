import Refine.LargeEngine.Statement.Folded
import Refine.LargeEngine.Proof.Chk
/-! # Bilinear forms on blocks -/
noncomputable section
namespace Refine.LargeEngine.Folding
open Finset Proof
open large_engine.base (Ring)
variable {ρ : Ring}

/-- The pairing, the product with a functional, and both in turn, as linear maps. -/
def pairs (ρ : Ring) : Ten ρ →ₗ[Chk ρ] Ten ρ →ₗ[Chk ρ] Chk ρ :=
  LinearMap.mk₂ _ (pairing ρ) pairing_add_left pairing_smul_left pairing_add_right pairing_smul_right
def duals (θ : Ten ρ) : Ten ρ →ₗ[Chk ρ] Ten ρ where
  toFun := dual θ
  map_add' a b := funext fun _ => by simp [dual, add_mul, sum_add_distrib]
  map_smul' x a := funext fun _ => by simp [dual, mul_sum, mul_assoc]
def form (θ : Ten ρ) : Ten ρ →ₗ[Chk ρ] Ten ρ →ₗ[Chk ρ] Chk ρ := (pairs ρ).comp (duals θ)
theorem pairs_eq (a b : Ten ρ) : pairing ρ a b = pairs ρ a b := rfl
theorem duals_eq (θ a : Ten ρ) : dual θ a = duals θ a := rfl
theorem form_eq (θ a b : Ten ρ) : pairing ρ (dual θ a) b = form θ a b := rfl

/-- The coordinates of a point, as an element. -/
def flat (ρ : Ring) (f : ℕ → ℤ) : Ten ρ := fun c => f c
section
variable (h : ρ ≠ .Huge)
include h
theorem cast_mul_elem (y : Pt ρ) (f : ℕ → ℤ) (d : ℕ) :
    (coord ρ (y * elem ρ f) d : Chk ρ) = ∑ k ∈ range (coords ρ), (coord ρ (y * zed ρ ^ k) d : Chk ρ) * f k := by
  rw [chk_cast h (b := ∑ k ∈ range (coords ρ), coord ρ (y * zed ρ ^ k) d * f k) (by rw [coord_mul_elem]; push_cast; rfl)]
  push_cast; rfl
theorem form_point (θ a : Ten ρ) (f : ℕ → ℤ) : form θ a (flat ρ f) = pairs ρ θ (scaled ρ a (elem ρ f)) := by
  simp only [← form_eq, ← pairs_eq, pairing, dual, applied, scaled, flat, mul_comm (elem ρ f), cast_mul_elem h, sum_mul, mul_sum, ← pow_add]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun d _ => sum_congr rfl fun k _ => by ring
theorem form_times (θ : Ten ρ) (g : Grid) (f : ℕ → ℤ) : form θ (tensor ρ g) (flat ρ f) = pairs ρ θ (tensor ρ (g.times ρ (elem ρ f))) := by
  rw [form_point h, scaled_tensor h]
theorem form_lanes (θ : Ten ρ) (g k : Grid) (hg : g.count ≤ degreeOf ρ) :
    ∑ t ∈ range g.count, ex ρ ^ t * form θ (flat ρ (g.val · t)) (flat ρ (k.val · t)) = pairs ρ θ (tensor ρ (g.mul ρ k)) := by
  simp only [form_point h, ← smul_eq_mul, ← map_smul, ← map_sum]
  congr 1
  funext d
  rw [tensor_short (g := g.mul ρ k) hg, Finset.sum_apply]
  refine sum_congr rfl fun t _ => ?_
  show ex ρ ^ t * _ = (coord ρ (g.point ρ 0 t * k.point ρ 0 t) d : Chk ρ) * _
  rw [mul_comm (g.point ρ 0 t), point_zero g, cast_mul_elem h, point_zero, mul_comm]
  exact congrArg (· * _) (sum_congr rfl fun c _ => mul_comm _ _)
end

/-! ## Blocks -/
theorem cover (n : ℕ) {b : ℕ} (h : 0 < b) : n ≤ b * upTo n b := by
  have := Nat.lt_mul_div_succ (n + b - 1) h
  rw [upTo, Nat.mul_succ] at *
  omega
section
variable {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module (Chk ρ) M] [Module (Chk ρ) N] (n each b : ℕ)
theorem map_over (φ : M →ₗ[Chk ρ] N) (r : ℕ) (f : ℕ → ℕ → M) : φ (overBlocks n each b r f) = overBlocks n each b r fun m i => φ (f m i) := by
  simp only [overBlocks, map_sum, apply_ite φ, map_zero]
theorem map_crossing (φ : M →ₗ[Chk ρ] N) (m m' : ℕ) (f : ℕ → ℕ → M) :
    φ (crossing n each m m' f) = crossing n each m m' fun x y => φ (f x y) := by
  simp only [crossing, map_sum, apply_ite φ, map_zero]
theorem smul_crossing (a : Chk ρ) (m m' : ℕ) (f : ℕ → ℕ → M) : a • crossing n each m m' f = crossing n each m m' fun x y => a • f x y := by
  simp only [crossing, smul_sum, smul_ite, smul_zero]
theorem cross_blocks (B : M →ₗ[Chk ρ] N →ₗ[Chk ρ] Chk ρ) (f : ℕ → ℕ → M) (g : ℕ → ℕ → N) :
    ∑ r ∈ range each, B (overBlocks n each b r f) (overBlocks n each b r g) =
      ∑ m ∈ range b, ∑ m' ∈ range b, crossing n each m m' fun x y => B (f m x) (g m' y) := by
  simp only [overBlocks, crossing, LinearMap.map_sum₂]
  rw [sum_comm]
  refine sum_congr rfl fun m _ => ?_
  simp only [map_sum]
  rw [sum_comm]
  refine sum_congr rfl fun m' _ => sum_congr rfl fun r _ => ?_
  by_cases h : m * each + r < n <;> by_cases h' : m' * each + r < n <;> simp [h, h']
end
section
variable {M : Type} [AddCommMonoid M] {n each b : ℕ}
theorem sum_cover {N : ℕ} (h : n ≤ N) (f : ℕ → M) : ∑ k ∈ range N, (if k < n ∧ k < n then f k else 0) = ∑ k ∈ range n, f k := by
  rw [← sum_subset (range_subset_range.2 h) fun k _ hk => if_neg fun e => hk (mem_range.2 e.1)]
  exact sum_congr rfl fun k hk => if_pos ⟨mem_range.1 hk, mem_range.1 hk⟩
theorem diagonal (h : n ≤ b * each) (f : ℕ → ℕ → M) : ∑ m ∈ range b, crossing n each m m f = ∑ k ∈ range n, f k k := by
  rw [← sum_cover h, sum_blocks]; rfl
theorem crossing_congr {m m' : ℕ} {f g : ℕ → ℕ → M} (e : ∀ x < n, ∀ y < n, f x y = g x y) : crossing n each m m' f = crossing n each m m' g :=
  sum_congr rfl fun _ _ => if_ctx_congr Iff.rfl (fun h => e _ h.1 _ h.2) fun _ => rfl
theorem sum_crossing {m m' : ℕ} (s : Finset ℕ) (f : ℕ → ℕ → ℕ → M) :
    ∑ t ∈ s, crossing n each m m' (f t) = crossing n each m m' fun x y => ∑ t ∈ s, f t x y := by
  simp only [crossing]
  rw [sum_comm]
  exact sum_congr rfl fun r _ => by split <;> simp
theorem over_add (r : ℕ) (f g : ℕ → ℕ → M) :
    overBlocks n each b r (fun m i => f m i + g m i) = overBlocks n each b r f + overBlocks n each b r g := by
  simp only [overBlocks, ← sum_add_distrib]
  exact sum_congr rfl fun m _ => by split <;> simp
/-- Entry p lies at one place of one block. -/
theorem over_single {r p : ℕ} (hr : r < each) (hp : p < n) (h : n ≤ b * each) (f : ℕ → M) :
    overBlocks n each b r (fun m i => if p = i then f m else 0) = if p % each = r then f (p / each) else 0 := by
  simp only [overBlocks]
  split
  · have e : p / each * each + r = p := by rw [← ‹p % each = r›]; exact Nat.div_add_mod' p each
    rw [sum_eq_single_of_mem (p / each) (mem_range.2 (Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega))), e, if_pos hp, if_pos rfl]
    intro m _ ne
    rw [if_neg (c := p = _) fun e => ne (by rw [e, block_div _ hr]), ite_self]
  · rename_i ne
    exact sum_eq_zero fun m _ => by rw [if_neg (c := p = _) fun e => ne (by rw [e, block_mod _ hr]), ite_self]
end
section
variable {α : Type}
theorem range_at {n r : ℕ} (h : r < n) (f : ℕ → α) (d : α) : ((List.range n).map f).getD r d = f r := by simp [h]
theorem rows_length {β : Type} (l : List β) (n : ℕ) (f : β → ℕ → α) : (l.flatMap fun r => (List.range n).map (f r)).length = l.length * n := by
  simp [List.length_flatMap]
theorem rows_at {β : Type} (l : List β) (z : β) {n r t : ℕ} (hr : r < l.length) (ht : t < n) (f : β → ℕ → α) (d : α) :
    (l.flatMap fun r => (List.range n).map (f r)).getD (r * n + t) d = f (l.getD r z) t := by
  induction l generalizing r with
  | nil => simp at hr
  | cons x l ih =>
    rw [List.flatMap_cons]
    cases r with
    | zero => rw [List.getD_append _ _ _ _ (by simpa using ht)]; simp [ht]
    | succ r =>
      rw [List.getD_append_right _ _ _ _ (by simp [Nat.succ_mul]; omega), List.getD_cons_succ, ← ih (by simpa using hr)]
      congr 1
      simp [Nat.succ_mul]; omega
end

end Refine.LargeEngine.Folding
