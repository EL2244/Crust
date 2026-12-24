import Mathlib
/-! Lemma C1 and the identities of the two sweeps in the proof of Theorem 1. -/
open Matrix
namespace LatticeEdgeLaws
variable {R : Type*} [CommRing R] {κ μ μ' : Type*} [Fintype κ] [Fintype μ] [Fintype μ']

lemma tr {a b : Type*} [Fintype a] [Fintype b] (A : Matrix a b R) (x : a → R) (y : b → R) :
    y ⬝ᵥ (Aᵀ *ᵥ x) = (A *ᵥ y) ⬝ᵥ x := by
  rw [dotProduct_mulVec, vecMul_transpose]

/-- the noise term of Lemma C1, before projection -/
def N0 (si e0i ei sj e0j ej : κ → R) (wi fi wj fj : μ → R) : R :=
  (ej + e0j) ⬝ᵥ si - wj ⬝ᵥ fi - (ei + e0i) ⬝ᵥ sj + wi ⬝ᵥ fj

/-- Reconstruction. π any additive map R → P; Di, Dj the encoded-value samples; hypotheses are the
key equations e + B w = u - b, with b_i = M s_i + e0_i, b_j = Mᵀ s_j + e0_j. -/
theorem rec_identity {P : Type*} [AddCommGroup P] (π : R →+ P)
    (M : Matrix κ κ R) (Bi Bj : Matrix κ μ R) (ui uj si e0i ei sj e0j ej : κ → R)
    (wi fi wj fj : μ → R) (gi gj Di Dj : P)
    (hi : ei + Bi *ᵥ wi = ui - (M *ᵥ si + e0i)) (hj : ej + Bj *ᵥ wj = uj - (Mᵀ *ᵥ sj + e0j)) :
    (π (uj ⬝ᵥ si) + gi + Di) + (-π (ui ⬝ᵥ sj) + gj + Dj)
      - π (wj ⬝ᵥ (Bjᵀ *ᵥ si + fi) - wi ⬝ᵥ (Biᵀ *ᵥ sj + fj))
    = (Di + Dj) + (π (N0 si e0i ei sj e0j ej wi fi wj fj) + gi + gj) := by
  have h1 : ui = M *ᵥ si + e0i + (ei + Bi *ᵥ wi) := by rw [hi]; abel
  have h2 : uj = Mᵀ *ᵥ sj + e0j + (ej + Bj *ᵥ wj) := by rw [hj]; abel
  have key : uj ⬝ᵥ si - ui ⬝ᵥ sj - (wj ⬝ᵥ (Bjᵀ *ᵥ si + fi) - wi ⬝ᵥ (Biᵀ *ᵥ sj + fj))
      = N0 si e0i ei sj e0j ej wi fi wj fj := by
    have : (Mᵀ *ᵥ sj) ⬝ᵥ si = (M *ᵥ si) ⬝ᵥ sj := by rw [dotProduct_comm, tr]
    rw [h1, h2]
    simp only [N0, add_dotProduct, dotProduct_add, tr, this]; ring
  rw [← key]; simp only [map_sub]; abel

/-- G_i = [(e_i+e0_i)ᵀ | -s_iᵀ | -w_iᵀ] applied to (s,e0,f) -/
def Gi (si e0i ei : κ → R) (wi : μ → R) (s e0 : κ → R) (f : μ → R) : R :=
  (ei + e0i) ⬝ᵥ s - si ⬝ᵥ e0 - wi ⬝ᵥ f

/-- u_iᵀ s_j = s_iᵀ b_j + w_iᵀ d_j + G_i(s_j,e0_j,f_j). -/
theorem keySweep (M : Matrix κ κ R) (Bi : Matrix κ μ R) (ui si e0i ei sj e0j : κ → R)
    (wi fj : μ → R) (hi : ei + Bi *ᵥ wi = ui - (M *ᵥ si + e0i)) :
    ui ⬝ᵥ sj = si ⬝ᵥ (Mᵀ *ᵥ sj + e0j) + wi ⬝ᵥ (Biᵀ *ᵥ sj + fj) + Gi si e0i ei wi sj e0j fj := by
  have h1 : ui = M *ᵥ si + e0i + (ei + Bi *ᵥ wi) := by rw [hi]; abel
  rw [h1]; simp only [Gi, add_dotProduct, dotProduct_add, tr]; ring

theorem keySweep_pad {P : Type*} [AddCommGroup P] (π : R →+ P)
    (M : Matrix κ κ R) (Bi : Matrix κ μ R) (ui si e0i ei sj e0j : κ → R)
    (wi fj : μ → R) (gj : P) (hi : ei + Bi *ᵥ wi = ui - (M *ᵥ si + e0i)) :
    -π (ui ⬝ᵥ sj) + gj = -π (si ⬝ᵥ (Mᵀ *ᵥ sj + e0j) + wi ⬝ᵥ (Biᵀ *ᵥ sj + fj))
      - (π (Gi si e0i ei wi sj e0j fj) - gj) := by
  rw [keySweep M Bi ui si e0i ei sj e0j wi fj hi, map_add]; abel

/-- pad identity: u_j = C x, c = Cᵀ s_i + f_c: pad_i = π(xᵀc) + h' with h' = -π(xᵀf_c) + g_i. -/
theorem padSweep_pad {P : Type*} [AddCommGroup P] (π : R →+ P) (C : Matrix κ μ' R)
    (x fc : μ' → R) (si : κ → R) (gi : P) :
    π ((C *ᵥ x) ⬝ᵥ si) + gi = π (x ⬝ᵥ (Cᵀ *ᵥ si + fc)) + (-π (x ⬝ᵥ fc) + gi) := by
  rw [dotProduct_add, tr, map_add]; abel

/-- sum identity: d_j arbitrary (uniform), b_j = u_j - e_j - B_j w_j, dummies s',e0',f',g'. -/
theorem padSweep_sum {P : Type*} [AddCommGroup P] (π : R →+ P) (C : Matrix κ μ' R)
    (Bj : Matrix κ μ R) (x fc : μ' → R) (si e0i ei ej s' e0' : κ → R) (wi wj fi dj f' : μ → R)
    (gi g' : P) :
    (π ((C *ᵥ x) ⬝ᵥ si) + gi)
      + (-π (si ⬝ᵥ (C *ᵥ x - ej - Bj *ᵥ wj) + wi ⬝ᵥ dj) - (π (Gi si e0i ei wi s' e0' f') - g'))
      - π (wj ⬝ᵥ (Bjᵀ *ᵥ si + fi) - wi ⬝ᵥ dj)
    = (π ((ej + e0') ⬝ᵥ si - s' ⬝ᵥ e0i - wj ⬝ᵥ fi + x ⬝ᵥ fc) + g') + (-π (x ⬝ᵥ fc) + gi)
      - π (ei ⬝ᵥ s' - wi ⬝ᵥ f') := by
  have key : (C *ᵥ x) ⬝ᵥ si - (si ⬝ᵥ (C *ᵥ x - ej - Bj *ᵥ wj) + wi ⬝ᵥ dj) - Gi si e0i ei wi s' e0' f'
      - (wj ⬝ᵥ (Bjᵀ *ᵥ si + fi) - wi ⬝ᵥ dj)
      = ((ej + e0') ⬝ᵥ si - s' ⬝ᵥ e0i - wj ⬝ᵥ fi + x ⬝ᵥ fc) - x ⬝ᵥ fc - (ei ⬝ᵥ s' - wi ⬝ᵥ f') := by
    simp only [Gi, add_dotProduct, dotProduct_add, sub_dotProduct, tr, dotProduct_comm si,
      dotProduct_comm s']
    ring
  have := congrArg π key
  simp only [map_sub π] at this ⊢
  rw [← sub_eq_zero] at this ⊢
  rw [← this]; abel

/-- the remainders π(a + xᵀf_c) + g' and -π(xᵀf_c) + g_i add to a term that does not involve x. -/
theorem padSweep_xfree {P : Type*} [AddCommGroup P] (π : R →+ P) (a : R) (x fc : μ' → R) (gi g' : P) :
    (π (a + x ⬝ᵥ fc) + g') + (-π (x ⬝ᵥ fc) + gi) = π a + g' + gi := by
  rw [map_add]; abel

/-- pad_i uniform: if the entries of x generate R (some y has y·x = 1), c ↦ xᵀc is onto, so for a
surjective π every fibre of c ↦ π(xᵀc) has the same size. -/
theorem pad_uniform {P : Type*} [AddCommGroup P] [Fintype R] [DecidableEq P] [DecidableEq μ']
    (π : R →+ P) (hπ : Function.Surjective π) (x y : μ' → R) (h : x ⬝ᵥ y = 1) (p p' : P) :
    (Finset.univ.filter fun c : μ' → R => π (x ⬝ᵥ c) = p).card
      = (Finset.univ.filter fun c : μ' → R => π (x ⬝ᵥ c) = p').card := by
  obtain ⟨r, hr⟩ := hπ (p' - p)
  have e : ∀ c : μ' → R, π (x ⬝ᵥ (c + r • y)) = π (x ⬝ᵥ c) + (p' - p) := by
    intro c; rw [dotProduct_add, dotProduct_smul, h, map_add, smul_eq_mul, mul_one, hr]
  refine Finset.card_bij' (fun c _ => c + r • y) (fun c _ => c - r • y) ?_ ?_ ?_ ?_
  · intro c hc; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢; rw [e, hc]; abel
  · intro c hc; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    have := e (c - r • y); rw [sub_add_cancel, hc] at this
    rw [eq_sub_of_add_eq this.symm]; abel
  · intro c _; simp
  · intro c _; simp

/-- non-vacuity: the key-equation hypotheses of rec_identity hold for a non-symmetric M over ZMod 7 -/
example : ∃ (ui uj : Fin 2 → ZMod 7),
    (![1,2] : Fin 2 → ZMod 7) + (!![1;3] : Matrix _ (Fin 1) _) *ᵥ ![2] = ui - ((!![1,2;3,4]) *ᵥ ![1,0] + ![0,1]) ∧
    (![0,1] : Fin 2 → ZMod 7) + (!![5;1] : Matrix _ (Fin 1) _) *ᵥ ![1] = uj - ((!![1,2;3,4])ᵀ *ᵥ ![1,1] + ![1,1]) :=
  ⟨_, _, (add_sub_cancel_right _ _).symm, (add_sub_cancel_right _ _).symm⟩
end LatticeEdgeLaws
#print axioms LatticeEdgeLaws.rec_identity
#print axioms LatticeEdgeLaws.keySweep
#print axioms LatticeEdgeLaws.keySweep_pad
#print axioms LatticeEdgeLaws.padSweep_pad
#print axioms LatticeEdgeLaws.padSweep_sum
#print axioms LatticeEdgeLaws.padSweep_xfree
#print axioms LatticeEdgeLaws.pad_uniform
