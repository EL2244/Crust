import Mathlib
open Finset
namespace ParityNormalForm
abbrev F := ZMod 2

/-- bit read as an integer -/
def z (x : F) : ℤ := x.val

def gate (a b c : F) : Fin 4 → F := ![c, c + a, c + b, c + a + b + 1]

theorem gate_wt (a b c : F) : ∑ j, z (gate a b c j) = 1 + 2 * (if c ≠ a * b then 1 else 0) := by
  revert a b c; decide

theorem xor_int (D R : F) : z (D + R) = z D + (1 - 2 * z D) * z R := by
  revert D R; decide

/-- Circuit with free XOR: gate g reads a = A g w + α g, b = B g w + β g and outputs c = Cc g w + γ g.
The linear parts are fixed; the public input X enters only the constants α β γ o. -/
structure Circ (W Out : Type*) [AddCommGroup W] [Module F W] [AddCommGroup Out] [Module F Out] (N : ℕ) where
  A : Fin N → W →ₗ[F] F
  B : Fin N → W →ₗ[F] F
  Cc : Fin N → W →ₗ[F] F
  O : W →ₗ[F] Out

structure Pub (Out : Type*) (N : ℕ) where
  α : Fin N → F
  β : Fin N → F
  γ : Fin N → F
  o : Out

variable {W Out : Type*} [AddCommGroup W] [Module F W] [AddCommGroup Out] [Module F Out] {N : ℕ}
  (Γ : Circ W Out N) (X : Pub Out N)

/-- M depends on the circuit only -/
def Circ.M : W →ₗ[F] (Fin N × Fin 4 → F) :=
  LinearMap.pi fun p => ![Γ.Cc p.1, Γ.Cc p.1 + Γ.A p.1, Γ.Cc p.1 + Γ.B p.1, Γ.Cc p.1 + Γ.A p.1 + Γ.B p.1] p.2
/-- t depends on X only -/
def Pub.t : Fin N × Fin 4 → F := fun p => gate (X.α p.1) (X.β p.1) (X.γ p.1) p.2
def wt (E : Fin N × Fin 4 → F) : ℤ := ∑ p, z (E p)
def viol (w : W) : ℕ := (univ.filter fun g => Γ.Cc g w + X.γ g ≠ (Γ.A g w + X.α g) * (Γ.B g w + X.β g)).card
def out (w : W) : Out := Γ.O w + X.o

theorem E_eq (w : W) (p : Fin N × Fin 4) : (Γ.M w + X.t) p =
    gate (Γ.A p.1 w + X.α p.1) (Γ.B p.1 w + X.β p.1) (Γ.Cc p.1 w + X.γ p.1) p.2 := by
  obtain ⟨g, j⟩ := p
  fin_cases j <;> simp [Circ.M, Pub.t, gate] <;> ring

theorem wt_E (w : W) : wt (Γ.M w + X.t) = N + 2 * viol Γ X w := by
  unfold wt viol
  simp only [E_eq]
  rw [Fintype.sum_prod_type]
  simp only [gate_wt]
  rw [sum_add_distrib, ← mul_sum, card_filter]
  simp

theorem viol_le (w : W) : viol Γ X w ≤ N := by
  unfold viol; exact le_trans (card_filter_le _ _) (by simp)

/-- the integer sum ⟨1-2D,R⟩ + wt D - N, D = M d + t -/
def score (d : W) (R : Fin N × Fin 4 → F) : ℤ :=
  ∑ p, (1 - 2 * z ((Γ.M d + X.t) p)) * z (R p) + wt (Γ.M d + X.t) - N

theorem two (w : W) : w + w = 0 := by
  have : (1 + 1 : F) = 0 := by decide
  calc w + w = (1 + 1 : F) • w := by rw [add_smul, one_smul]
    _ = 0 := by rw [this, zero_smul]

theorem score_eq' (d ρ : W) : score Γ X d (Γ.M ρ) = 2 * viol Γ X (d + ρ) := by
  have h := wt_E Γ X (d + ρ)
  have e : Γ.M (d + ρ) + X.t = (Γ.M d + X.t) + Γ.M ρ := by rw [map_add]; abel
  rw [e] at h
  have h2 : wt ((Γ.M d + X.t) + Γ.M ρ) = wt (Γ.M d + X.t) +
      ∑ p, (1 - 2 * z ((Γ.M d + X.t) p)) * z (Γ.M ρ p) := by
    unfold wt; rw [← sum_add_distrib]
    exact sum_congr rfl fun p _ => xor_int _ _
  unfold score; linarith

/-- Score identity -/
theorem score_eq (w ρ : W) : score Γ X (w + ρ) (Γ.M ρ) = 2 * viol Γ X w := by
  rw [score_eq', add_assoc, two, add_zero]

/-- Hiding: ρ ↦ w+ρ is a bijection from ker O onto the coset of words with the same outputs,
so d is uniform on a set that depends on w only through its outputs. -/
theorem d_bij (w : W) : Set.BijOn (fun ρ => w + ρ) (LinearMap.ker Γ.O : Set W) {d | out Γ X d = out Γ X w} := by
  refine ⟨fun ρ h => ?_, fun _ _ _ _ h => add_left_cancel h, fun d h => ⟨d - w, ?_, by simp⟩⟩
  · have : Γ.O ρ = 0 := h
    simp [out, this]
  · have : Γ.O d + X.o = Γ.O w + X.o := h
    show Γ.O (d - w) = 0
    rw [map_sub, add_right_cancel this, sub_self]

open Classical in
/-- the same as equality of laws: every test f has the same total over ρ as over the coset -/
theorem d_uniform [Fintype W] (w : W) (f : W → ℝ) :
    ∑ ρ ∈ univ.filter (fun ρ => Γ.O ρ = 0), f (w + ρ) = ∑ d ∈ univ.filter (fun d => out Γ X d = out Γ X w), f d := by
  apply sum_bij (fun ρ _ => w + ρ)
  · intro ρ h; simp only [mem_filter, mem_univ, true_and] at h ⊢; simp [out, h]
  · intro _ _ _ _ h; exact add_left_cancel h
  · intro d h; simp only [mem_filter, mem_univ, true_and] at h
    obtain ⟨ρ, h1, h2⟩ := (d_bij Γ X w).2.2 h
    exact ⟨ρ, by simpa using h1, h2⟩
  · intro _ _; rfl

/-- Normal form: satisfiable with output y iff some public d with output y and some word R of the
fixed code M(ker O) have score 0. -/
theorem normal_form (y : Out) : (∃ w, viol Γ X w = 0 ∧ out Γ X w = y) ↔
    ∃ d R, out Γ X d = y ∧ R ∈ (LinearMap.ker Γ.O).map Γ.M ∧ score Γ X d R = 0 := by
  constructor
  · rintro ⟨w, h, hy⟩
    refine ⟨w, Γ.M 0, hy, ⟨0, Submodule.zero_mem _, rfl⟩, ?_⟩
    rw [score_eq', add_zero, h]; simp
  · rintro ⟨d, R, hy, ⟨ρ, hρ, rfl⟩, h⟩
    rw [score_eq'] at h
    refine ⟨d + ρ, by omega, ?_⟩
    have : Γ.O ρ = 0 := hρ
    simpa [out, this] using hy

/-- k proofs (own circuits and public inputs), one sum modulo q > 2kN: no cancellation. -/
theorem batch {k q : ℕ} (Γ : Fin k → Circ W Out N) (X : Fin k → Pub Out N) (d ρ : Fin k → W)
    (hq : 2 * k * N < q) :
    (((∑ i, score (Γ i) (X i) (d i) ((Γ i).M (ρ i)) : ℤ) : ZMod q) = 0) ↔ ∀ i, viol (Γ i) (X i) (d i + ρ i) = 0 := by
  simp only [score_eq']
  constructor
  · intro h
    have e : (∑ i, 2 * (viol (Γ i) (X i) (d i + ρ i) : ℤ)) = ((2 * ∑ i, viol (Γ i) (X i) (d i + ρ i) : ℕ) : ℤ) := by
      push_cast; rw [mul_sum]
    rw [e, Int.cast_natCast, ZMod.natCast_eq_zero_iff] at h
    have hb : ∑ i, viol (Γ i) (X i) (d i + ρ i) ≤ k * N :=
      le_trans (sum_le_sum fun i _ => viol_le (Γ i) (X i) _) (by simp)
    have h0 := Nat.eq_zero_of_dvd_of_lt h (by rw [mul_assoc] at hq; omega)
    intro i
    exact (sum_eq_zero_iff.mp (by omega : ∑ i, viol (Γ i) (X i) (d i + ρ i) = 0)) i (mem_univ _)
  · intro h; simp [h]

/-- One AND gate on the wires of w, whose output is the third wire. -/
def andGate : Circ (Fin 3 → F) F 1 :=
  ⟨fun _ => LinearMap.proj 0, fun _ => LinearMap.proj 1, fun _ => LinearMap.proj 2, LinearMap.proj 2⟩

/-- The condition q > 2kN is needed: at k = N = 1 and q = 2, a violated gate has sum 0. -/
theorem batch_needs_modulus :
    viol andGate ⟨0, 0, 0, 0⟩ (![1, 1, 0] + 0) = 1 ∧
    ((score andGate ⟨0, 0, 0, 0⟩ ![1, 1, 0] (andGate.M 0) : ℤ) : ZMod 2) = 0 := by
  have h : viol andGate ⟨0, 0, 0, 0⟩ (![1, 1, 0] + 0) = 1 := by simp [viol, andGate]
  exact ⟨h, by rw [score_eq', h]; decide⟩
end ParityNormalForm
#print axioms ParityNormalForm.score_eq
#print axioms ParityNormalForm.d_uniform
#print axioms ParityNormalForm.normal_form
#print axioms ParityNormalForm.batch
#print axioms ParityNormalForm.batch_needs_modulus
