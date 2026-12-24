import Mathlib
/-! The part common to the quantum pivot-set and greedy-marginal statements: offsets psi_w from I(c). -/
set_option linter.unusedSectionVars false
open Classical
noncomputable section
namespace LowDegreeOracle.Stair.QuantumLocator
variable {F R W Z : Type*} [Field F] [CommRing R] [Algebra F R] [AddCommGroup Z] [Module F Z]
structure Setting (F R W : Type*) [Field F] [CommRing R] [Algebra F R] where
  ev : W → R →ₐ[F] F
  eq : W → R
  ev_eq : ∀ v w, ev v (eq w) = if v = w then 1 else 0
  (V A A' Wd : Submodule F R)
  hV : ∀ q ∈ A, ∀ p ∈ Wd, q * p ∈ V
  h0 : ∀ w, eq w ∈ Wd
  h1 : ∀ w, ∀ q ∈ A, q * eq w ∈ Wd
variable (s : Setting F R W)
/-- q in I(c) -/
def InI (φ : R →ₗ[F] Z) (q : R) : Prop := q ∈ s.A ∧ ∀ n ∈ s.Wd, (∀ v, s.ev v n = 0) → φ (q * n) = 0
/-- e in E_J, J = (ideal of the off-cube points, cube points) -/
def InE (I : Ideal R) (Jc : Set W) (e : R →ₗ[F] Z) : Prop :=
  ∀ p ∈ s.V, p ∈ I → (∀ w ∈ Jc, s.ev w p = 0) → e p = 0
variable {s} {φ φ' e : R →ₗ[F] Z} {q q' : R} {w : W} {I : Ideal R} {Jc : Set W}
theorem inI_congr (h : ∀ p ∈ s.V, (∀ v, s.ev v p = 0) → φ p = φ' p) (a : InI s φ q) : InI s φ' q :=
  ⟨a.1, fun n hn z => by rw [← h _ (s.hV q a.1 n hn) (fun v => by simp [z v]), a.2 n hn z]⟩
theorem off (a : InI s φ q) {r} (hr : r * s.eq w ∈ s.Wd) (r1 : s.ev w r = 1) :
    φ (q * (r * s.eq w)) = φ (q * s.eq w) := by
  have := a.2 _ (sub_mem hr (s.h0 w)) fun v => by
    by_cases c : v = w <;> simp [s.ev_eq, c, r1]
  rwa [mul_sub, map_sub, sub_eq_zero] at this
/-- psi_w does not depend on q -/
theorem wd (a : InI s φ q) (a' : InI s φ q') (h : s.ev w q = 1) (h' : s.ev w q' = 1) :
    φ (q * s.eq w) = φ (q' * s.eq w) := by
  rw [← off a (s.h1 w q' a'.1) h', ← off a' (s.h1 w q a.1) h, mul_left_comm]
/-- I(c) cap I_J is constant on the coset, and such a q fixes psi_w off J -/
theorem coset_invariance (he : InE s I Jc e) (a : InI s φ q) (hq : q ∈ I) :
    InI s (φ + e) q ∧ (w ∉ Jc → (φ + e) (q * s.eq w) = φ (q * s.eq w)) := by
  refine ⟨⟨a.1, fun n hn z => ?_⟩, fun hw => ?_⟩
  · simp [a.2 n hn z, he _ (s.hV q a.1 n hn) (I.mul_mem_right _ hq) (fun v _ => by simp [z v])]
  · simp [he _ (s.hV q a.1 _ (s.h0 w)) (I.mul_mem_right _ hq) (fun v hv => by
      have : v ≠ w := fun c => hw (c ▸ hv)
      simp [s.ev_eq, this])]
theorem coset_pair_product (h2 : ∀ q ∈ s.A, ∀ r ∈ s.A', q * r * s.eq w ∈ s.Wd) (he : InE s I Jc e) (hw : w ∉ Jc)
    (a : InI s φ q) (a' : InI s (φ + e) q') (h : s.ev w q = 1) (h' : s.ev w q' = 1)
    {r} (rA : r ∈ s.A') (rI : r ∈ I) (r1 : s.ev w r = 1) :
    (φ + e) (q' * s.eq w) = φ (q * s.eq w) := by
  rw [← off a (h2 q' a'.1 r rA) (by simp [h', r1]), ← off a' (h2 q a.1 r rA) (by simp [h, r1])]
  have z : e (q' * (q * r * s.eq w)) = 0 := he _ (s.hV _ a'.1 _ (h2 q a.1 r rA))
    (I.mul_mem_left _ (I.mul_mem_right _ (I.mul_mem_left _ rI))) fun v hv => by
      have : v ≠ w := fun c => hw (c ▸ hv)
      simp [s.ev_eq, this]
  rw [LinearMap.add_apply, z, add_zero]; congr 1; ring
end LowDegreeOracle.Stair.QuantumLocator
#print axioms LowDegreeOracle.Stair.QuantumLocator.inI_congr
#print axioms LowDegreeOracle.Stair.QuantumLocator.wd
#print axioms LowDegreeOracle.Stair.QuantumLocator.coset_invariance
#print axioms LowDegreeOracle.Stair.QuantumLocator.coset_pair_product
