import Nunatak.Engine.Proof.Laws.Tools
import Nunatak.Proof.CoverFiber
/-! # Conditioning by counting

A uniform draw given a set whose sections all have one size, read on the first part: uniform on the projection. -/
noncomputable section
namespace Nunatak.Engine.Laws
open Classical Finset Function Common
open scoped ENNReal

section Count
variable {A B X Y : Type}

theorem unif_map_apply' [Fintype A] [Nonempty A] [DecidableEq B] (g : A → B) (b : B) :
    (unif A).map g b = ((univ.filter fun a => g a = b).card : ℝ≥0∞) / Fintype.card A := by
  rw [PMF.map_apply, tsum_fintype]
  simp only [unif, PMF.uniformOfFintype_apply]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  congr 3; ext a; simp [eq_comm]

/-- A map whose fibers all have one size sends the uniform law to the uniform law. -/
theorem unif_map_const_fiber [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] [DecidableEq B] (g : A → B) (c : ℕ)
    (hc : ∀ b, (univ.filter fun a => g a = b).card = c) : (unif A).map g = unif B := by
  have hA : Fintype.card A = c * Fintype.card B := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := g) (t := univ) (fun _ _ => mem_univ _)]
    simp only [hc, sum_const, card_univ, smul_eq_mul, mul_comm]
  have hc0 : c ≠ 0 := by
    intro h; rw [h, zero_mul] at hA; exact Fintype.card_ne_zero hA
  ext b
  have h0 : (c : ℝ≥0∞) ≠ 0 := by exact_mod_cast hc0
  have ht : (c : ℝ≥0∞) ≠ ⊤ := by simp
  rw [unif_map_apply', hc, unif_apply, hA, Nat.cast_mul, div_eq_mul_inv, ENNReal.mul_inv (Or.inl h0) (Or.inl ht),
    ← mul_assoc, ENNReal.mul_inv_cancel h0 ht, one_mul]

/-- **Sections of one size.** Given a set of pairs whose first parts lie in `P`, and whose section at each point of `P`
has `c ≠ 0` elements, a uniform pair given the set has its first part uniform given `P`. -/
theorem given_map_fst_of_count [Fintype X] [Nonempty X] [DecidableEq X] [Fintype Y] [Nonempty Y] (C : X × Y → Prop) (P : X → Prop)
    (c : ℕ) (hc : c ≠ 0) (hCP : ∀ p, C p → P p.1)
    (hcount : ∀ x, P x → (univ.filter fun y => C (x, y)).card = c) (hP : ∃ x, P x) :
    (given (unif (X × Y)) C).map Prod.fst = given (unif X) P := by
  obtain ⟨x₀, hx₀⟩ := hP
  have hC : ∃ p, C p := by
    have : 0 < (univ.filter fun y => C (x₀, y)).card := by rw [hcount x₀ hx₀]; omega
    obtain ⟨y, hy⟩ := Finset.card_pos.1 this
    exact ⟨(x₀, y), (mem_filter.1 hy).2⟩
  haveI : Nonempty {p // C p} := ⟨⟨hC.choose, hC.choose_spec⟩⟩
  haveI : Nonempty {x // P x} := ⟨⟨x₀, hx₀⟩⟩
  rw [Nunatak.given_unif_eq, Nunatak.given_unif_eq, PMF.map_comp]
  have e : (Prod.fst ∘ Subtype.val : {p // C p} → X) = Subtype.val ∘ fun p => (⟨p.1.1, hCP p.1 p.2⟩ : {x // P x}) := rfl
  rw [e, ← PMF.map_comp, unif_map_const_fiber _ c]
  intro ⟨x, hx⟩
  rw [← hcount x hx]
  refine Finset.card_bij (fun p _ => p.1.2) (fun p hp => ?_) (fun p hp p' hp' h => ?_) (fun y hy => ?_)
  · have := (mem_filter.1 hp).2
    simp only [Subtype.mk.injEq] at this
    simp only [mem_filter, mem_univ, true_and]
    rw [← this]; exact p.2
  · have h1 : p.1.1 = x := congrArg Subtype.val (mem_filter.1 hp).2
    have h2 : p'.1.1 = x := congrArg Subtype.val (mem_filter.1 hp').2
    exact Subtype.ext (Prod.ext (h1.trans h2.symm) h)
  · exact ⟨⟨(x, y), (mem_filter.1 hy).2⟩, by simp, rfl⟩
end Count
end Nunatak.Engine.Laws
