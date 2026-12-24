import Mathlib
/-! Algebra of worlds, eps_(i+1) = y + rho eta, and what a witness gives.
All maps additive. Car = carriers, V = digit vectors, U/X = outputs of sentinel / reader duals,
U'/X' after Tr(. gam). -/
open Finset
namespace WorldAlgebra
variable {Car V U X U' X' A : Type*} [AddCommGroup Car] [AddCommGroup V] [AddCommGroup U]
  [AddCommGroup X] [AddCommGroup U'] [AddCommGroup X'] [AddCommGroup A]
variable (Γ : V →+ Car) (Sel : V →+ X) (ρ : ℕ → X →+ U) (x : Car →+ X)

def rb (ρ : ℕ → X →+ U) (i l l' : ℕ) (z : X) : U := ∑ j ∈ Ico l' (min l i), ρ j z
def msgO (om : ℕ → Car →+ U) (i l l' : ℕ) (v : V) : U := om l' (Γ v) + rb ρ i l l' (Sel v)
def msgX (i l' : ℕ) (v : V) : X := if l' ≤ i then Sel v else x (Γ v)
def merge (om : ℕ → Car →+ U) (i l : ℕ) : Car →+ U := if i < l then om l + (ρ i).comp x else om l

lemma rb_up (i l l' : ℕ) (h : i < l) (h' : l' ≤ i) (z : X) :
    rb ρ (i+1) l l' z = rb ρ i l l' z + ρ i z := by
  unfold rb; rw [min_eq_right h.le, min_eq_right (Nat.succ_le_of_lt h), sum_Ico_succ_top h']
lemma rb_emp (i l l' : ℕ) (h : i ≤ l') (z : X) : rb ρ i l l' z = 0 := by
  unfold rb; rw [Ico_eq_empty_of_le ((min_le_right _ _).trans h), sum_empty]
lemma rb_low (i l l' : ℕ) (h : l ≤ i) (z : X) : rb ρ (i+1) l l' z = rb ρ i l l' z := by
  unfold rb; rw [min_eq_left h, min_eq_left (h.trans i.le_succ)]

/-- merged duals carry world (i+1)'s messages on K[l,l',a]; b = [th_l < a]; noise adds. -/
theorem merged_K (om : ℕ → Car →+ U) (i l l' : ℕ) (hl : l' < l) (K : V →+ Car) (b : ℤ)
    (e : V → U) (ex : V → X) (v : V)
    (ho : om l (K v) = b • msgO Γ Sel ρ om i l l' v + e v)
    (hx : i < l → x (K v) = b • msgX Γ Sel x i l' v + ex v) :
    merge ρ x om i l (K v) = b • msgO Γ Sel ρ (merge ρ x om i) (i+1) l l' v
      + (e v + if i < l then ρ i (ex v) else 0) := by
  by_cases h : i < l
  · have hx := hx h
    by_cases h' : l' ≤ i
    · have n : ¬ i < l' := by omega
      simp only [merge, msgO, msgX, h, h', n, if_true, if_false, rb_up ρ i l l' h h',
        AddMonoidHom.add_apply, AddMonoidHom.comp_apply] at *
      rw [ho, hx]; simp only [map_add, map_zsmul, smul_add]; abel
    · have n : i < l' := by omega
      simp only [merge, msgO, msgX, h, h', n, if_true, if_false, rb_emp ρ i l l' n.le,
        rb_emp ρ (i+1) l l' n, AddMonoidHom.add_apply, AddMonoidHom.comp_apply] at *
      rw [ho, hx]; simp only [map_add, map_zsmul, smul_add]; abel
  · have n : ¬ i < l' := by omega
    simp only [merge, msgO, h, n, if_false, rb_low ρ i l l' (by omega)] at *
    rw [ho]; abel

variable (φ : U →+ U') (ψ : X →+ X') (ρ' : X' →+ U')

/-- J_(i+1): the same sum of anchor duals has message phi_(om') o Gam. -/
theorem merged_J (om : ℕ → Car →+ U) (i : ℕ) (hc : ∀ z, φ (ρ i z) = ρ' (ψ z))
    (dO : A →+ U') (dX : A →+ X') (F : A) (E : Car) (n : U') (nx : X')
    (ho : dO F = φ (om (i+1) E) + n) (hx : dX F = ψ (x E) + nx) :
    (dO + ρ'.comp dX) F = φ (merge ρ x om i (i+1) E) + (n + ρ' nx) := by
  simp [merge, ho, hx, hc]; abel

/-- eps_i on a view of level lv with anchor F and encoding m. -/
def eps (om : ℕ → Car →+ U) (d : ℕ → A →+ U') (i top lv : ℕ) (E : Car) (F : A) (m : X) : U' :=
  φ (om top E) - d lv F - φ (rb ρ i top lv m)
def mergeD (d : ℕ → A →+ U') (dX : A →+ X') (i l : ℕ) : A →+ U' :=
  if l = i + 1 then d l + ρ'.comp dX else d l

theorem eps_node (om : ℕ → Car →+ U) (d : ℕ → A →+ U') (dX : A →+ X') (i top : ℕ) (h : i < top)
    (hc : ∀ z, φ (ρ i z) = ρ' (ψ z)) (E : Car) (F : A) (m : X) :
    eps ρ φ (merge ρ x om i) (mergeD ρ' d dX i) (i+1) top (i+1) E F m
      = (φ (om top E) - d (i+1) F) + ρ' (ψ (x E) - dX F) := by
  simp [eps, merge, mergeD, h, rb_emp, hc]; abel
theorem eps_skip (om : ℕ → Car →+ U) (d : ℕ → A →+ U') (dX : A →+ X') (i top lv : ℕ) (h : i < top)
    (h' : lv ≤ i) (hc : ∀ z, φ (ρ i z) = ρ' (ψ z)) (E : Car) (F : A) (m : X) :
    eps ρ φ (merge ρ x om i) (mergeD ρ' d dX i) (i+1) top lv E F m
      = eps ρ φ om d i top lv E F m + ρ' (ψ (x E - m)) := by
  have : lv ≠ i + 1 := by omega
  simp [eps, merge, mergeD, h, this, rb_up ρ i top lv h h', hc]; abel
/-- above the top eta = 0. -/
theorem eps_top (om : ℕ → Car →+ U) (d : ℕ → A →+ U') (dX : A →+ X') (i top : ℕ) (h : top ≤ i)
    (E : Car) (F : A) (m : X) :
    eps ρ φ (merge ρ x om i) (mergeD ρ' d dX i) (i+1) top top E F m
      = eps ρ φ om d i top top E F m ∧ eps ρ φ om d i top top E F m = φ (om top E) - d top F := by
  have : top ≠ i + 1 := by omega
  have n : ¬ i < top := by omega
  simp [eps, merge, mergeD, this, n, rb]

/-- A witness (E' = carrier, v = digits of the on child, level lv ≤ i) gives: eps_i - y is a sum of THREE
noises, and eta = Tr(De gam) - noise. -/
theorem witness (om : ℕ → Car →+ U) (d : ℕ → A →+ U') (dX : A →+ X') (i top lv : ℕ) (h : i < top)
    (E E' : Car) (Fp Fc : A) (v : V) (n1 n3 : U') (n2 : U) (nx : X')
    (h1 : d (i+1) Fp = φ (om (i+1) E') + n1)
    (h2 : om (i+1) E' = msgO Γ Sel ρ om i (i+1) lv v + n2)
    (h3 : d lv Fc = φ (om lv (Γ v)) + n3) (h4 : dX Fp = ψ (x E') + nx) :
    eps ρ φ om d i top lv E Fc (Sel v) - (φ (om top E) - d (i+1) Fp) = n1 + φ n2 - n3 ∧
    ψ (x E) - dX Fp = ψ (x (E - E')) - nx := by
  have : rb ρ i top lv (Sel v) = rb ρ i (i+1) lv (Sel v) := by
    unfold rb; rw [min_eq_right h.le, min_eq_right i.le_succ]
  constructor
  · simp only [eps, this, h1, h2, h3, msgO, map_add]; abel
  · simp only [h4, map_sub]; abel

end WorldAlgebra
#print axioms WorldAlgebra.merged_K
#print axioms WorldAlgebra.merged_J
#print axioms WorldAlgebra.eps_node
#print axioms WorldAlgebra.eps_skip
#print axioms WorldAlgebra.eps_top
#print axioms WorldAlgebra.witness
