import Whiteout.Proof.Base.Residues
import Whiteout.Proof.Base.Types
import Whiteout.Proof.Smoothing.Bound
/-! # Ring identities -/

open scoped BigOperators Matrix
namespace Whiteout.Base.Ring

theorem red_rmul (a b : Fin 256 → ℤ) : Smoothing.red (Negacyclic.rmul a b) = Negacyclic.rmul (Smoothing.red a) (Smoothing.red b) := by
  funext i
  simp only [Smoothing.red, Negacyclic.rmul, Matrix.mulVec, dotProduct, Negacyclic.nega]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

theorem mulG_apply (a : Fin 256 → ℤ) (g : GG) (p : Fin 6 × Fin 256) :
    mulG a g p = Negacyclic.rmul (Smoothing.red a) (fun j => g (p.1, j)) p.2 := bd_mulVec (Smoothing.red a) g p

theorem mulV_apply (a : Fin 256 → ℤ) (g : VV) (p : Fin 5 × Fin 256) :
    mulV a g p = Negacyclic.rmul (Smoothing.red a) (fun j => g (p.1, j)) p.2 := bd_mulVec (Smoothing.red a) g p

theorem Abar_row (A : Negacyclic.Mat) (x : Ix → ℤ) (k : Fin 6) :
    (fun i => AbarOf A x (k, i)) =
      (∑ l, Negacyclic.rmul (A k l) (Smoothing.red fun j => x (.inl (l, j)))) + Smoothing.red fun j => x (.inr (k, j)) :=
  funext fun i => Smoothing.barA_mulVec A (Smoothing.red x) k i

theorem pr_mul (a : Fin 256 → ℤ) (x : Ix → ℤ) : prOf (mulZ a *ᵥ x) = mulV a (prOf x) := by
  funext p
  rw [mulV_apply]
  change (((mulZ a *ᵥ x) (.inl p) : ℤ) : Negacyclic.Fq) = _
  rw [mulZ_inl]
  exact congrFun (red_rmul a fun j => x (.inl (p.1, j))) p.2

theorem rmul_eq_nmul (a b : Fin 256 → ℤ) : Negacyclic.rmul a b = Rounding.nmul b a := by
  funext k
  simp only [Negacyclic.rmul, Matrix.mulVec, dotProduct, Negacyclic.nega, Rounding.nmul]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring
noncomputable def φ (w : Fin 256 → Negacyclic.Fq) : Rounding.Rq := Rounding.emb (Residues.rep w)
theorem red_rep (w : Fin 256 → Negacyclic.Fq) : Smoothing.red (Residues.rep w) = w := Residues.red_rep w

theorem emb_inj {f g : Fin 256 → ℤ} : Rounding.emb f = Rounding.emb g ↔ Smoothing.red f = Smoothing.red g :=
  (Rounding.emb_eq_iff f g).trans (Residues.red_eq_iff f g).symm
theorem φ_red (f : Fin 256 → ℤ) : φ (Smoothing.red f) = Rounding.emb f := emb_inj.2 (red_rep _)

theorem φ_inj : Function.Injective φ := fun a b h => by
  have := emb_inj.1 h
  rwa [red_rep, red_rep] at this

theorem φ_add (a b : Fin 256 → Negacyclic.Fq) : φ (a + b) = φ a + φ b := by
  unfold φ
  rw [← Rounding.emb_add]
  exact emb_inj.2 (by rw [red_add, red_rep, red_rep, red_rep])

theorem φ_sub (a b : Fin 256 → Negacyclic.Fq) : φ (a - b) = φ a - φ b := by
  rw [eq_sub_iff_add_eq, ← φ_add, sub_add_cancel]
theorem φ_zero : φ 0 = 0 := by simpa using φ_sub 0 0

theorem φ_sum {L : Type} (s : Finset L) (x : L → Fin 256 → Negacyclic.Fq) : φ (∑ l ∈ s, x l) = ∑ l ∈ s, φ (x l) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using φ_zero
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, φ_add, ih]

theorem φ_rmul (a b : Fin 256 → Negacyclic.Fq) : φ (Negacyclic.rmul a b) = φ a * φ b := by
  conv_lhs => rw [← red_rep a, ← red_rep b, ← red_rmul, φ_red, rmul_eq_nmul, Rounding.emb_nmul]
  exact mul_comm _ _

theorem φ_Abar (A : Negacyclic.Mat) (x : Ix → ℤ) (k : Fin 6) :
    φ (fun i => AbarOf A x (k, i)) =
      ∑ l, φ (A k l) * Rounding.emb (fun j => x (.inl (l, j))) + Rounding.emb fun j => x (.inr (k, j)) := by
  rw [Abar_row, φ_add, φ_sum, φ_red]
  simp only [φ_rmul, φ_red]

theorem φ_mulG (a : Fin 256 → ℤ) (g : GG) (k : Fin 6) :
    φ (fun i => mulG a g (k, i)) = Rounding.emb a * φ fun j => g (k, j) := by
  rw [show (fun i => mulG a g (k, i)) = Negacyclic.rmul (Smoothing.red a) fun j => g (k, j) from
    funext fun i => mulG_apply a g (k, i), φ_rmul, φ_red]

theorem GG_ext {g g' : GG} (h : ∀ k, φ (fun i => g (k, i)) = φ fun i => g' (k, i)) : g = g' :=
  funext fun p => congrFun (φ_inj (h p.1)) p.2

theorem emb_mulZ_inl (a : Fin 256 → ℤ) (x : Ix → ℤ) (l : Fin 5) :
    Rounding.emb (fun j => (mulZ a *ᵥ x) (.inl (l, j))) = Rounding.emb a * Rounding.emb fun j => x (.inl (l, j)) := by
  rw [show (fun j => (mulZ a *ᵥ x) (.inl (l, j))) = Negacyclic.rmul a fun j => x (.inl (l, j)) from
    funext fun j => mulZ_inl a x (l, j), rmul_eq_nmul, Rounding.emb_nmul, mul_comm]

theorem emb_mulZ_inr (a : Fin 256 → ℤ) (x : Ix → ℤ) (l : Fin 6) :
    Rounding.emb (fun j => (mulZ a *ᵥ x) (.inr (l, j))) = Rounding.emb a * Rounding.emb fun j => x (.inr (l, j)) := by
  rw [show (fun j => (mulZ a *ᵥ x) (.inr (l, j))) = Negacyclic.rmul a fun j => x (.inr (l, j)) from
    funext fun j => mulZ_inr a x (l, j), rmul_eq_nmul, Rounding.emb_nmul, mul_comm]

theorem ring_aux {R : Type} [CommRing R] (a e : R) (A y : Fin 5 → R) :
    ∑ l, A l * (a * y l) + a * e = a * (∑ l, A l * y l + e) := by
  rw [mul_add, Finset.mul_sum]; simp only [mul_left_comm]

theorem Abar_mul (A : Negacyclic.Mat) (a : Fin 256 → ℤ) (x : Ix → ℤ) :
    AbarOf A (mulZ a *ᵥ x) = mulG a (AbarOf A x) := by
  refine GG_ext fun k => ?_
  rw [φ_mulG, φ_Abar, φ_Abar, emb_mulZ_inr]
  simp only [emb_mulZ_inl]
  exact ring_aux _ _ _ _

end Whiteout.Base.Ring
