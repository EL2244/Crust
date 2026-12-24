import LowerBounds.Looks.Proof.Basic
/-! # The vector of a certificate, and the neighbours in the Johnson graph -/
noncomputable section
namespace LowerBounds.Looks
open Finset
open scoped BigOperators InnerProductSpace

variable {N T k : ℕ}

/-- The vector `y` of a certificate. -/
def dual (u : ℕ → Vec N T) : Vec N T := ∑ j ∈ orders N T, √(dim N j / N.choose (T - 1)) • u j

theorem gain_eq (u : ℕ → Vec N T) (S : Sets N T) (i : Fin N) (t : ℕ) :
    gain u S i t = ∑ U : Sets N (T - 1), dual u U * if i ∉ U.1 ∧ #(S.1 \ U.1) = t then 1 / (t : ℝ) else 0 := by
  rw [gain, PiLp.inner_apply]
  exact sum_congr rfl fun U _ => by simp [dual, mul_comm]

/-- The matrix of the pairs at distance `r`. -/
def apart (N k r : ℕ) : Matrix (Sets N k) (Sets N k) ℝ := Matrix.of fun U U' => if #(U.1 \ U'.1) = r then 1 else 0

/-- The eigenvalue `θ_j`. -/
def theta (N T j : ℕ) : ℝ := ((T : ℝ) - 1 - j) * (N - T + 1 - j) - j

theorem space_eq (N T j : ℕ) : space N T j = Module.End.eigenspace (Matrix.toEuclideanLin (apart N (T - 1) 1)) (theta N T j) := rfl

theorem mem_space {j : ℕ} {v : Vec N T} :
    v ∈ space N T j ↔ ∀ U, ∑ U' : Sets N (T - 1) with #(U.1 \ U'.1) = 1, v U' = theta N T j * v U := by
  rw [space_eq, Module.End.mem_eigenspace_iff]
  constructor
  · intro h U
    have := congrArg (fun w : Vec N T => w U) h
    simpa [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, apart, sum_filter] using this
  · intro h
    ext U
    simpa [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, apart, sum_filter] using h U

theorem apart_comm (U U' : Sets N k) : #(U.1 \ U'.1) = #(U'.1 \ U.1) :=
  Finset.card_sdiff_comm (U.2.trans U'.2.symm)

/-- The sum over all ways to swap one member for an outsider. -/
def swaps (f : Finset (Fin N) → ℝ) (X : Finset (Fin N)) : ℝ := ∑ x ∈ X, ∑ y ∈ Xᶜ, f (insert y (X.erase x))

/-- The neighbours of a set arise by one swap each. -/
theorem sum_neighbours (f : Finset (Fin N) → ℝ) (U : Sets N k) :
    ∑ U' : Sets N k with #(U.1 \ U'.1) = 1, f U'.1 = swaps f U.1 := by
  rw [swaps, ← sum_product']
  symm
  have card : ∀ p ∈ U.1 ×ˢ U.1ᶜ, #(insert p.2 (U.1.erase p.1)) = k := fun p hp => by
    obtain ⟨h1, h2⟩ := mem_product.1 hp
    rw [card_insert_of_notMem fun h => mem_compl.1 h2 (mem_of_mem_erase h), card_erase_of_mem h1, U.2]
    have := card_pos.2 ⟨_, h1⟩
    rw [U.2] at this
    omega
  have one : ∀ p ∈ U.1 ×ˢ U.1ᶜ, U.1 \ insert p.2 (U.1.erase p.1) = {p.1} ∧ insert p.2 (U.1.erase p.1) \ U.1 = {p.2} := fun p hp => by
    obtain ⟨h1, h2⟩ := mem_product.1 hp
    have h2 := mem_compl.1 h2
    constructor <;> ext a <;> simp only [mem_sdiff, mem_insert, mem_erase, mem_singleton] <;> grind
  refine sum_bij (fun p hp => ⟨_, card p hp⟩) (fun p hp => by simp [(one p hp).1]) (fun p hp p' hp' e => ?_) (fun U' hU => ?_)
    fun _ _ => rfl
  · have e' : insert p.2 (U.1.erase p.1) = insert p'.2 (U.1.erase p'.1) := congrArg Subtype.val e
    have a := one p hp
    rw [e', (one p' hp').1, (one p' hp').2, singleton_inj, singleton_inj] at a
    exact Prod.ext a.1.symm a.2.symm
  · have h1 := (mem_filter.1 hU).2
    have h2 := (apart_comm U U').symm.trans h1
    obtain ⟨x, hx⟩ := card_eq_one.1 h1
    obtain ⟨y, hy⟩ := card_eq_one.1 h2
    have hx' := fun a => (congrArg (a ∈ ·) hx).to_iff
    have hy' := fun a => (congrArg (a ∈ ·) hy).to_iff
    simp only [mem_sdiff, mem_singleton] at hx' hy'
    refine ⟨(x, y), mem_product.2 ⟨((hx' x).2 rfl).1, mem_compl.2 ((hy' y).2 rfl).2⟩, Subtype.ext ?_⟩
    ext a
    have := hx' a
    have := hy' a
    have := (hx' x).2 rfl
    have := (hy' y).2 rfl
    simp only [mem_insert, mem_erase]
    grind

end LowerBounds.Looks
