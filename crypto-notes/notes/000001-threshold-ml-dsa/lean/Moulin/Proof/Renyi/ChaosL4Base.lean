import Moulin.Proof.Renyi.ChaosSpec

open MeasureTheory ProbabilityTheory Matrix Finset MvPolynomial
open scoped ENNReal NNReal Nat

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Moulin.Proof.Renyi.L4P

variable {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def dk (v : ι → ℝ) (k : ℕ) (p : MP ι) : MP ι := (dv v ^ k) p

lemma dk_zero (v : ι → ℝ) (p : MP ι) : dk v 0 p = p := by simp [dk]

lemma dk_succ (v : ι → ℝ) (k : ℕ) (p : MP ι) : dk v (k + 1) p = dv v (dk v k p) := by
  simp [dk, pow_succ']

lemma dk_succ' (v : ι → ℝ) (k : ℕ) (p : MP ι) : dk v (k + 1) p = dk v k (dv v p) := by
  simp [dk, pow_succ]

lemma dv_dk (hA : Alg ι) (u v : ι → ℝ) (k : ℕ) (p : MP ι) :
    dv u (dk v k p) = dk v k (dv u p) := by
  induction k with
  | zero => simp [dk_zero]
  | succ k ih => rw [dk_succ v k p, dk_succ v k (dv u p), hA.dv_comm, ih]

lemma dk_comm (hA : Alg ι) (u v : ι → ℝ) (j k : ℕ) (p : MP ι) :
    dk u j (dk v k p) = dk v k (dk u j p) := by
  induction j with
  | zero => simp [dk_zero]
  | succ j ih => rw [dk_succ u j, ih, dv_dk hA, ← dk_succ]

lemma dk_on (hA : Alg ι) (v : ι → ℝ) (S : Finset ι) (k : ℕ) (p : MP ι) (hp : On S p) :
    On S (dk v k p) := by
  induction k with
  | zero => simpa [dk_zero] using hp
  | succ k ih => rw [dk_succ]; exact hA.dv_on v S _ ih

lemma dk_hom (hA : Alg ι) (v : ι → ℝ) (K k : ℕ) (p : MP ι) (hp : p.IsHomogeneous K) :
    (dk v k p).IsHomogeneous (K - k) := by
  induction k with
  | zero => simpa [dk_zero] using hp
  | succ k ih => rw [dk_succ, ← Nat.sub_sub]; exact hA.dv_hom v (K - k) _ ih

lemma dk_le (hA : Alg ι) (u : ι → ℝ) (S : Finset ι) (N k : ℕ) (p : MP ι) (hS : On S p)
    (hp : p.IsHomogeneous N) :
    fis (dk u k p) (dk u k p) ≤ (∑ i ∈ S, u i ^ 2) ^ k * (N.descFactorial k : ℝ) * fis p p := by
  induction k with
  | zero => simp [dk_zero]
  | succ k ih =>
    rw [dk_succ]
    have h1 := hA.dv_le u S (N - k) (dk u k p) (dk_on hA u S k p hS) (dk_hom hA u N k p hp)
    have h0 : 0 ≤ ∑ i ∈ S, u i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    calc _ ≤ (∑ i ∈ S, u i ^ 2) * ((N - k : ℕ) : ℝ) * fis (dk u k p) (dk u k p) := h1
      _ ≤ (∑ i ∈ S, u i ^ 2) * ((N - k : ℕ) : ℝ) *
            ((∑ i ∈ S, u i ^ 2) ^ k * (N.descFactorial k : ℝ) * fis p p) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
      _ = _ := by rw [Nat.descFactorial_succ]; push_cast; ring

lemma rows_le (hA : Alg ι) (U : Matrix ι ι ℝ) (hU : Uᵀ * U = 1) (S : Finset ι) (ρ : ℝ)
    (hρ : ∀ a, ∑ i ∈ S, U a i ^ 2 = ρ) (N k : ℕ) (p : MP ι) (hS : On S p)
    (hp : p.IsHomogeneous N) :
    ∑ a, fis (dk (U a) (k + 1) p) (dk (U a) (k + 1) p) ≤
      ρ ^ k * (N.descFactorial (k + 1) : ℝ) * fis p p := by
  calc ∑ a, fis (dk (U a) (k + 1) p) (dk (U a) (k + 1) p)
      = ∑ a, fis (dk (U a) k (dv (U a) p)) (dk (U a) k (dv (U a) p)) := by simp only [dk_succ']
    _ ≤ ∑ a, ρ ^ k * ((N - 1).descFactorial k : ℝ) * fis (dv (U a) p) (dv (U a) p) := by
        refine Finset.sum_le_sum fun a _ => ?_
        have := dk_le hA (U a) S (N - 1) k (dv (U a) p) (hA.dv_on _ S p hS) (hA.dv_hom _ N p hp)
        rwa [hρ a] at this
    _ = ρ ^ k * ((N - 1).descFactorial k : ℝ) * (N * fis p p) := by
        rw [← Finset.mul_sum, hA.sum_rows U N p hU hp]
    _ = _ := by
        rcases N with _ | N
        · simp
        · rw [Nat.succ_descFactorial_succ, Nat.add_sub_cancel]; push_cast; ring

lemma coeff_pderiv (i : ι) (m : ι →₀ ℕ) (q : MP ι) :
    (pderiv i q).coeff m = q.coeff (m + Finsupp.single i 1) * (m i + 1) :=
  MvPolynomial.coeff_pderiv q m

lemma coeff_dk_single (hA : Alg ι) (a : ι) (k : ℕ) (Z : MP ι) (m : ι →₀ ℕ) :
    (dk (Pi.single a 1) k Z).coeff m =
      Z.coeff (m + Finsupp.single a k) * ((m a + k).descFactorial k : ℝ) := by
  induction k generalizing m with
  | zero => simp [dk_zero]
  | succ k ih =>
    have e1 : m + Finsupp.single a 1 + Finsupp.single a k = m + Finsupp.single a (k + 1) := by
      rw [add_assoc, ← Finsupp.single_add, add_comm 1 k]
    have e3 : (m + Finsupp.single a 1 : ι →₀ ℕ) a = m a + 1 := by simp
    rw [dk_succ, hA.dv_single, coeff_pderiv, ih, e1, e3,
      show m a + (k + 1) = m a + 1 + k by omega, Nat.descFactorial_succ,
      show m a + 1 + k - k = m a + 1 by omega]
    push_cast; ring

noncomputable def fisW (X : MP ι) (w : (ι →₀ ℕ) → ℝ) : ℝ :=
  ∑ m ∈ X.support, X.coeff m ^ 2 * mfac m * w m

lemma fisW_one (X : MP ι) : fisW X (fun _ => 1) = fis X X := by
  unfold fisW fis; exact Finset.sum_congr rfl fun m _ => by ring

lemma fisW_eq_sum (X : MP ι) (w : (ι →₀ ℕ) → ℝ) (s : Finset (ι →₀ ℕ)) (hs : X.support ⊆ s) :
    fisW X w = ∑ m ∈ s, X.coeff m ^ 2 * mfac m * w m :=
  Finset.sum_subset hs fun m _ hm => by rw [notMem_support_iff.mp hm]; ring

lemma mfac_sub_single (m : ι →₀ ℕ) (a : ι) (k : ℕ) (h : k ≤ m a) :
    mfac (m - Finsupp.single a k) * ((m a).descFactorial k : ℝ) = mfac m := by
  unfold mfac
  rw [← Finset.mul_prod_erase univ _ (mem_univ a),
    ← Finset.mul_prod_erase univ (fun j => ((m j)! : ℝ)) (mem_univ a)]
  have : ∏ j ∈ univ.erase a, (((m - Finsupp.single a k) j)! : ℝ) =
      ∏ j ∈ univ.erase a, ((m j)! : ℝ) :=
    Finset.prod_congr rfl fun j hj => by
      have := (Finset.mem_erase.mp hj).1
      simp [Finsupp.tsub_apply, Finsupp.single_apply, Ne.symm this]
  rw [this, Finsupp.tsub_apply, Finsupp.single_eq_same, mul_right_comm, ← Nat.cast_mul,
    Nat.factorial_mul_descFactorial h]

lemma fisW_dk (hA : Alg ι) (a : ι) (k : ℕ) (Z : MP ι) (w : (ι →₀ ℕ) → ℝ) :
    fisW (dk (Pi.single a 1) k Z) w =
      fisW Z (fun m => ((m a).descFactorial k : ℝ) * w (m - Finsupp.single a k)) := by
  set T := Z.support.filter (fun m => k ≤ m a) with hT
  have hinj : Set.InjOn (fun m : ι →₀ ℕ => m - Finsupp.single a k) (T : Set (ι →₀ ℕ)) := by
    intro m hm n hn h
    have hm' := (Finset.mem_filter.mp hm).2
    have hn' := (Finset.mem_filter.mp hn).2
    ext i
    have := congrArg (fun f : ι →₀ ℕ => f i) h
    simp only [Finsupp.tsub_apply] at this
    by_cases hi : i = a
    · subst hi; simp only [Finsupp.single_eq_same] at this; omega
    · simpa [Finsupp.single_apply, Ne.symm hi] using this
  have hsub : (dk (Pi.single a 1) k Z).support ⊆ T.image (fun m => m - Finsupp.single a k) := by
    intro m' hm'
    have h1 := mem_support_iff.mp hm'
    rw [coeff_dk_single hA] at h1
    have h2 : Z.coeff (m' + Finsupp.single a k) ≠ 0 := left_ne_zero_of_mul h1
    refine Finset.mem_image.mpr ⟨m' + Finsupp.single a k,
      Finset.mem_filter.mpr ⟨mem_support_iff.mpr h2, by simp⟩, ?_⟩
    ext i; simp
  rw [fisW_eq_sum _ _ _ hsub, Finset.sum_image hinj]
  unfold fisW
  rw [← Finset.sum_filter_add_sum_filter_not Z.support (fun m => k ≤ m a)]
  rw [Finset.sum_eq_zero (s := Z.support.filter (fun m => ¬ k ≤ m a)) (fun m hm => by
      have := (Finset.mem_filter.mp hm).2
      simp [Nat.descFactorial_eq_zero_iff_lt.mpr (show m a < k by omega)]), add_zero]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hk := (Finset.mem_filter.mp hm).2
  have e1 : m - Finsupp.single a k + Finsupp.single a k = m :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hk)
  have e2 : (m - Finsupp.single a k) a + k = m a := by
    rw [Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
  rw [coeff_dk_single hA, e1, e2, ← mfac_sub_single m a k hk]
  ring

noncomputable def dl (w : ι → ι → ℝ) (e : ι → ℕ) (l : List ι) (p : MP ι) : MP ι :=
  l.foldr (fun a acc => dk (w a) (2 * e a) acc) p

lemma dl_cons (w : ι → ι → ℝ) (e : ι → ℕ) (a : ι) (l : List ι) (p : MP ι) :
    dl w e (a :: l) p = dk (w a) (2 * e a) (dl w e l p) := rfl

lemma dl_nil (w : ι → ι → ℝ) (e : ι → ℕ) (p : MP ι) : dl w e [] p = p := rfl

lemma dk_dl (hA : Alg ι) (v : ι → ℝ) (j : ℕ) (w : ι → ι → ℝ) (e : ι → ℕ) (l : List ι)
    (p : MP ι) : dk v j (dl w e l p) = dl w e l (dk v j p) := by
  induction l with
  | nil => rfl
  | cons b l ih => rw [dl_cons, dl_cons, dk_comm hA, ih]

lemma dl_congr (w : ι → ι → ℝ) (e e' : ι → ℕ) (l : List ι) (h : ∀ b ∈ l, e b = e' b)
    (p : MP ι) : dl w e l p = dl w e' l p := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [dl_cons, dl_cons, h b (List.mem_cons_self ..), ih fun c hc => h c (List.mem_cons_of_mem _ hc)]

lemma dl_update (hA : Alg ι) (w : ι → ι → ℝ) (e : ι → ℕ) (a : ι) (m : ℕ) (he : e a = 0)
    (l : List ι) (hl : l.Nodup) (ha : a ∈ l) (p : MP ι) :
    dl w (Function.update e a m) l p = dk (w a) (2 * m) (dl w e l p) := by
  induction l with
  | nil => cases ha
  | cons b l ih =>
    rw [dl_cons, dl_cons]
    obtain ⟨hb, hl'⟩ := List.nodup_cons.mp hl
    by_cases hab : b = a
    · subst hab
      have h1 : dl w (Function.update e b m) l p = dl w e l p :=
        dl_congr w _ _ l (fun c hc => Function.update_of_ne (show c ≠ b from fun h => hb (h ▸ hc)) _ _) p
      rw [Function.update_self, h1, he, mul_zero, dk_zero]
    · have ha' : a ∈ l := by
        rcases List.mem_cons.mp ha with h | h
        · exact absurd h.symm hab
        · exact h
      rw [Function.update_of_ne hab, ih hl' ha', dk_comm hA]

lemma dl_on (hA : Alg ι) (w : ι → ι → ℝ) (e : ι → ℕ) (l : List ι) (S : Finset ι) (p : MP ι)
    (hp : On S p) : On S (dl w e l p) := by
  induction l with
  | nil => exact hp
  | cons b l ih => rw [dl_cons]; exact dk_on hA _ S _ _ ih

lemma dl_hom (hA : Alg ι) (w : ι → ι → ℝ) (e : ι → ℕ) (l : List ι) (K : ℕ) (p : MP ι)
    (hp : p.IsHomogeneous K) :
    (dl w e l p).IsHomogeneous (K - (l.map fun a => 2 * e a).sum) := by
  induction l with
  | nil => rw [dl_nil]; simpa using hp
  | cons b l ih =>
    rw [dl_cons, List.map_cons, List.sum_cons]
    have := dk_hom hA (w b) _ (2 * e b) _ ih
    rwa [Nat.sub_sub, add_comm] at this

lemma dk_single_piP (hA : Alg ι) (a : ι) (k : ℕ) (X : MP ι) :
    dk (Pi.single a 1) (2 * k) (piP X) = piP (dk (Pi.single a 1) (2 * k) X) := by
  ext m
  rw [coeff_dk_single hA, hA.coeff_piP, hA.coeff_piP, coeff_dk_single hA]
  have : (∀ i, Even ((m + Finsupp.single a (2 * k)) i)) ↔ ∀ i, Even (m i) := by
    refine forall_congr' fun i => ?_
    by_cases hi : i = a
    · subst hi; simp [Nat.even_add]
    · simp [Finsupp.single_apply, Ne.symm hi]
  by_cases h : ∀ i, Even (m i)
  · rw [if_pos (this.mpr h), if_pos h]
  · rw [if_neg (fun h' => h (this.mp h')), if_neg h, zero_mul]

lemma dk_single_lin (hA : Alg ι) (U : Matrix ι ι ℝ) (a : ι) (k : ℕ) (Y : MP ι) :
    dk (Pi.single a 1) k (lin Uᵀ Y) = lin Uᵀ (dk (U a) k Y) := by
  have hv : Uᵀ *ᵥ Pi.single a 1 = U a := by
    ext i; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  induction k with
  | zero => simp [dk_zero]
  | succ k ih => rw [dk_succ, ih, hA.dv_lin, hv, dk_succ]

lemma dl_piP_lin (hA : Alg ι) (U : Matrix ι ι ℝ) (e : ι → ℕ) (l : List ι) (q : MP ι) :
    dl (fun a => Pi.single a 1) e l (piP (lin Uᵀ q)) = piP (lin Uᵀ (dl (fun a => U a) e l q)) := by
  induction l with
  | nil => rfl
  | cons b l ih => rw [dl_cons, dl_cons, ih, dk_single_piP hA, dk_single_lin hA]

lemma fis_dl_single (hA : Alg ι) (e : ι → ℕ) (l : List ι) (hl : l.Nodup) (Z : MP ι) :
    fis (dl (fun a => Pi.single a 1) e l Z) (dl (fun a => Pi.single a 1) e l Z) =
      fisW Z (fun m => ∏ b ∈ l.toFinset, ((m b).descFactorial (2 * e b) : ℝ)) := by
  induction l generalizing Z with
  | nil => simp [dl_nil, ← fisW_one]
  | cons a l ih =>
    obtain ⟨ha, hl'⟩ := List.nodup_cons.mp hl
    rw [dl_cons, dk_dl hA, ih hl', fisW_dk hA]
    congr 1
    funext m
    rw [List.toFinset_cons, Finset.prod_insert (by simpa using ha)]
    congr 1
    refine Finset.prod_congr rfl fun b hb => ?_
    have hba : b ≠ a := fun h => ha (h ▸ List.mem_toFinset.mp hb)
    simp [Finsupp.tsub_apply, Finsupp.single_apply, Ne.symm hba]

end Moulin.Proof.Renyi.L4P
