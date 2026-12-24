import Mathlib

/-! The rings R_k = A[Z]/(Z^k+1) and R = A[X]/(X^(tk)+1), coefficient vectors, the form Φ, the
projection [.], and the identity x = x0 + ξ. -/
open Finset Polynomial
namespace ExactLinearTest

section Asm
variable {S R : Type*} [CommRing S] [CommRing R]

/-- The sum of ι(v_i) x^i. -/
def asm (ι : S →+* R) (x : R) {k : ℕ} (v : Fin k → S) : R := ∑ i, ι (v i) * x ^ (i : ℕ)

/-- Shift up by one place; the last entry returns at place 0 times c. -/
def sh (c : S) : {k : ℕ} → (Fin k → S) → (Fin k → S)
  | 0, v => v
  | n + 1, v => Fin.cons (c * v (Fin.last n)) (Fin.init v)

theorem asm_sh (ι : S →+* R) (x : R) (c : S) {k : ℕ} (hx : x ^ k = ι c) (v : Fin k → S) :
    asm ι x (sh c v) = x * asm ι x v := by
  cases k with
  | zero => simp [asm]
  | succ n =>
    simp only [asm, sh]
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc, mul_add, mul_sum]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.init, map_mul, ← hx, Fin.val_zero, Fin.val_succ,
      Fin.val_castSucc, Fin.val_last]
    rw [add_comm]
    congr 1
    · exact sum_congr rfl fun i _ => by ring
    · ring

theorem asm_sh_iter (ι : S →+* R) (x : R) (c : S) {k : ℕ} (hx : x ^ k = ι c) (j : ℕ)
    (v : Fin k → S) : asm ι x ((sh c)^[j] v) = x ^ j * asm ι x v := by
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply', asm_sh ι x c hx, ih]; ring

theorem asm_add (ι : S →+* R) (x : R) {k : ℕ} (v w : Fin k → S) :
    asm ι x (v + w) = asm ι x v + asm ι x w := by
  simp [asm, add_mul, sum_add_distrib]

theorem asm_smul (ι : S →+* R) (x : R) {k : ℕ} (a : S) (v : Fin k → S) :
    asm ι x (a • v) = ι a * asm ι x v := by
  simp [asm, mul_sum, mul_assoc]

/-- asm as an additive map. -/
def asmHom (ι : S →+* R) (x : R) (k : ℕ) : (Fin k → S) →+ R :=
  AddMonoidHom.mk' (asm ι x) (asm_add ι x)

theorem asm_bij (f : S[X]) (hf : f.Monic) {k : ℕ} (hk : f.natDegree = k) :
    Function.Bijective (asm (AdjoinRoot.of f) (AdjoinRoot.root f) : (Fin k → S) → _) := by
  subst hk
  let b : Module.Basis (Fin f.natDegree) S (AdjoinRoot f) := (AdjoinRoot.powerBasis' hf).basis
  have hb : ∀ i, b i = AdjoinRoot.root f ^ (i : ℕ) := (AdjoinRoot.powerBasis' hf).basis_eq_pow
  have e : (asm (AdjoinRoot.of f) (AdjoinRoot.root f) : (Fin f.natDegree → S) → _)
      = b.equivFun.symm := by
    funext v
    rw [Module.Basis.equivFun_symm_apply]
    refine sum_congr rfl fun i _ => ?_
    rw [hb, Algebra.smul_def]; rfl
  rw [e]; exact b.equivFun.symm.bijective
end Asm

variable (A : Type*) [CommRing A]

/-- A[Z]/(Z^k + 1). -/
abbrev Rk (k : ℕ) := AdjoinRoot (X ^ k + 1 : A[X])
/-- The class of the variable. -/
noncomputable abbrev Zr (k : ℕ) : Rk A k := AdjoinRoot.root _
variable {A}
/-- The element of A[Z]/(Z^k + 1) with coefficient vector v. -/
noncomputable def vec (k : ℕ) {j : ℕ} (v : Fin j → A) : Rk A k := asm (AdjoinRoot.of _) (Zr A k) v

theorem Zr_pow (k : ℕ) : Zr A k ^ k = AdjoinRoot.of _ (-1) := by
  have h := AdjoinRoot.eval₂_root (X ^ k + 1 : A[X])
  simp only [eval₂_add, eval₂_X_pow, eval₂_one] at h
  rw [map_neg, map_one]; exact eq_neg_of_add_eq_zero_left h

theorem vec_bij [Nontrivial A] {k : ℕ} (hk : 0 < k) :
    Function.Bijective (vec k : (Fin k → A) → Rk A k) :=
  asm_bij _ (by simpa using monic_X_pow_add_C (1 : A) hk.ne')
    (by simp)

/-- Pairs of coefficient vectors of length j. -/
abbrev Pair (A : Type*) (j : ℕ) := (Fin j → A) × (Fin j → A)

/-- The coefficient vector of h0 g0 + Z h1 g1 (theorem vec_Mv): Φ_γ(h) over F_p, [h β] over Z. -/
def Mv {k m : ℕ} (g : Pair A k) (h : Pair A m) : Fin k → A :=
  ∑ j, h.1 j • (sh (-1))^[j] g.1 + ∑ j, h.2 j • (sh (-1))^[j + 1] g.2

theorem vec_Mv {k m : ℕ} (g : Pair A k) (h : Pair A m) :
    vec k (Mv g h) = vec k h.1 * vec k g.1 + Zr A k * vec k h.2 * vec k g.2 := by
  have e : ∀ v : Fin k → A, vec k v = asmHom (AdjoinRoot.of _) (Zr A k) k v := fun _ => rfl
  have s : ∀ (a : A) (j : ℕ) (v : Fin k → A), vec k (a • (sh (-1))^[j] v)
      = AdjoinRoot.of _ a * (Zr A k ^ j * vec k v) := fun a j v => by
    rw [vec, asm_smul, asm_sh_iter _ _ _ (Zr_pow k)]; rfl
  rw [e, Mv, map_add, map_sum, map_sum]
  simp only [← e, s]
  rw [vec.eq_1 k h.1, vec.eq_1 k h.2, asm, asm, mul_sum, sum_mul, sum_mul]
  congr 1 <;> exact sum_congr rfl fun i _ => by ring

/-- Z ↦ X^t, from R_k to R = A[X]/(X^(tk) + 1). -/
noncomputable def emb (t k : ℕ) : Rk A k →+* Rk A (k * t) :=
  AdjoinRoot.lift (AdjoinRoot.of _) (Zr A (k * t) ^ t) (by
    simp only [eval₂_add, eval₂_X_pow, eval₂_one]
    rw [← pow_mul, mul_comm t k, Zr_pow]; simp)

theorem emb_Z (t k : ℕ) : emb t k (Zr A k) = Zr A (k * t) ^ t := AdjoinRoot.lift_root _

/-- Every f in R is, in one way, the sum over j < t of X^j f_j(Z). -/
theorem split_bij [Nontrivial A] {t k : ℕ} (ht : 0 < t) (hk : 0 < k) :
    Function.Bijective (asm (emb t k) (Zr A (k * t)) : (Fin t → Rk A k) → Rk A (k * t)) := by
  let E : (Fin (k * t) → A) → (Fin t → Rk A k) := fun c j => vec k fun i => c (finProdFinEquiv (i, j))
  have hE : Function.Bijective E := by
    have h1 : Function.Bijective
        (fun (c : Fin (k * t) → A) (j : Fin t) (i : Fin k) => c (finProdFinEquiv (i, j))) := by
      refine Function.bijective_iff_has_inverse.mpr
        ⟨fun d x => d (finProdFinEquiv.symm x).2 (finProdFinEquiv.symm x).1, ?_, ?_⟩
      · intro c; funext x; simp only [Prod.mk.eta, Equiv.apply_symm_apply]
      · intro d; funext j i; simp only [Equiv.symm_apply_apply]
    exact ((vec_bij hk).comp_left).comp h1
  have hc : asm (emb t k) (Zr A (k * t)) ∘ E = vec (k * t) := by
    funext c
    simp only [Function.comp, E, vec, asm, map_sum, map_mul, map_pow, emb_Z, sum_mul]
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type_right]
    refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
    rw [finProdFinEquiv_apply_val, emb, AdjoinRoot.lift_of]; ring
  exact (Function.Bijective.of_comp_iff _ hE).mp (hc ▸ vec_bij (Nat.mul_pos hk ht))

/-- The parts (f_0, ..., f_(t-1)) of f, with t = s + 1. -/
noncomputable def parts [Nontrivial A] (s : ℕ) {k : ℕ} (hk : 0 < k) :
    Rk A (k * (s + 1)) ≃+ (Fin (s + 1) → Rk A k) :=
  (AddEquiv.ofBijective (asmHom (emb (s + 1) k) (Zr A _) (s + 1)) (split_bij s.succ_pos hk)).symm

theorem asm_parts [Nontrivial A] (s : ℕ) {k : ℕ} (hk : 0 < k) (f : Rk A (k * (s + 1))) :
    ∑ j, emb (s + 1) k (parts s hk f j) * Zr A _ ^ (j : ℕ) = f :=
  (parts s hk).symm_apply_apply f

/-- The projection [f] = f_0. -/
noncomputable def br [Nontrivial A] (s : ℕ) {k : ℕ} (hk : 0 < k) : Rk A (k * (s + 1)) →+ Rk A k :=
  (Pi.evalAddMonoidHom (fun _ => Rk A k) 0).comp (parts s hk).toAddMonoidHom

/-- For h = h0(Z) + X h1(Z): [h w] = h0 w_0 + Z h1 w_(t-1). -/
theorem br_mul [Nontrivial A] (s : ℕ) {k : ℕ} (hk : 0 < k) (h0 h1 : Rk A k)
    (w : Rk A (k * (s + 1))) :
    br s hk ((emb (s + 1) k h0 + Zr A _ * emb (s + 1) k h1) * w)
      = h0 * parts s hk w 0 + Zr A k * h1 * parts s hk w (Fin.last s) := by
  have hw : asm (emb (s + 1) k) (Zr A _) (parts s hk w) = w := asm_parts s hk w
  have : parts s hk ((emb (s + 1) k h0 + Zr A _ * emb (s + 1) k h1) * w)
      = h0 • parts s hk w + h1 • sh (Zr A k) (parts s hk w) := by
    rw [← AddEquiv.eq_symm_apply]
    show _ = asm (emb (s + 1) k) (Zr A _) _
    rw [asm_add, asm_smul, asm_smul, asm_sh _ _ _ (emb_Z _ _).symm, hw]; ring
  show parts s hk _ 0 = _
  rw [this]; simp [sh]; ring

section Star
variable {R V ι : Type*} [CommRing R] [AddCommGroup V] [Fintype ι]
open Matrix

/-- **Identity x = x0 + ξ**, for any additive projection [.] = b. -/
theorem star (b : R →+ V) (Am : Matrix ι ι R) (s e w a0 a1 r ε U : ι → R) (e0 e1 w' h' : R)
    (w'' Lv : V) (hw : w = Am *ᵥ s + e) (hw' : w' = a1 ⬝ᵥ s + e1) (hw'' : w'' = b (a0 ⬝ᵥ s + e0))
    (hU : U = a0 + h' • a1 + r ᵥ* Am + ε) :
    Lv - b (U ⬝ᵥ s) = (Lv - w'' - b (h' * w') - b (r ⬝ᵥ w))
      + (b e0 + b (h' * e1) + b (r ⬝ᵥ e) - b (ε ⬝ᵥ s)) := by
  subst hw hw' hw'' hU
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, smul_eq_mul, mul_add, map_add,
    dotProduct_mulVec]
  abel
end Star

end ExactLinearTest
