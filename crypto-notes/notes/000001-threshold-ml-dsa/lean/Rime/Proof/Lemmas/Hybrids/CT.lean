import Rime.Proof.Lemmas.Hybrids.CLStep3

open Finset Matrix

set_option maxRecDepth 8000

namespace Rime.Lemmas.Hybrids.C
open Common.Smoothing (nega rmul rmul_map)
open Rime.Lemmas.SampleInBall (ball)

def conjZ (a : Fin 256 → ℤ) : Fin 256 → ℤ := fun m => if m = 0 then a 0 else -a (-m)
def gArr (N1 : Fin 5 → Fin 256 → ℤ) (N2 : Fin 6 → Fin 256 → ℤ) : Array ℤ :=
  Array.ofFn (n := 128) fun j =>
    ∑ l, rmul (N1 l) (conjZ (N1 l)) ⟨j.1, by omega⟩ + 2 * ∑ l, rmul (N2 l) (conjZ (N2 l)) ⟨j.1, by omega⟩
def CUTf : ℕ → ℤ := fun i => ([738, 681, 645, 619, 597, 580, 564, 551, 539, 528, 518, 508, 500, 491, 484, 476,
  469, 463, 457, 451, 445, 439, 434, 429, 424, 419, 414, 409, 405, 401, 396, 392, 388, 384, 380, 377, 373, 369,
  366, 362, 359, 356, 352, 349, 346, 343, 340, 337] : List ℤ).getD i 0
def rangeOK (nb : ℕ) (N1 : Fin 5 → Fin 256 → ℤ) (N2 : Fin 6 → Fin 256 → ℤ) : Bool :=
  decide ((∀ l k, -2 ^ nb ≤ N1 l k ∧ N1 l k < 2 ^ nb) ∧ ∀ l k, -2 ^ nb ≤ N2 l k ∧ N2 l k < 2 ^ nb)
def checkP2 (nom lam off : ℤ) : CheckP := ⟨4 * ONE, 2 ^ 88 / nom, [(lam, off)], 336 ^ 2, CUTf⟩
def keyCheck2 (nb : ℕ) (nom lam off : ℤ) (N1 : Fin 5 → Fin 256 → ℤ) (N2 : Fin 6 → Fin 256 → ℤ) : Bool :=
  rangeOK nb N1 N2 && passes (checkP2 nom lam off) (gArr N1 N2) 56

def rV (a : Fin 256 → ℤ) : Fin 256 → ℝ := fun k => (a k : ℝ)
noncomputable def Qw (N1 : Fin 5 → Fin 256 → ℤ) (N2 : Fin 6 → Fin 256 → ℤ) (c : Fin 256 → ℤ) : ℝ :=
  ∑ l, rmul (cR c) (rV (N1 l)) ⬝ᵥ rmul (cR c) (rV (N1 l)) +
    2 * ∑ l, rmul (cR c) (rV (N2 l)) ⬝ᵥ rmul (cR c) (rV (N2 l))

lemma rmul_comm' (a b : Fin 256 → ℝ) : rmul a b = rmul b a :=
  ev_injective (by rw [ev_rmul, ev_rmul, mul_comm])

lemma nega_rmul (a b : Fin 256 → ℝ) : nega (rmul a b) = nega a * nega b := by
  have h : ∀ x, nega (rmul a b) *ᵥ x = (nega a * nega b) *ᵥ x := fun x => by
    rw [← Matrix.mulVec_mulVec]; exact (rmul_assoc' a b x).symm
  exact Matrix.toLin'.injective (LinearMap.ext fun x => by simp only [Matrix.toLin'_apply]; exact h x)

lemma nega_conj (a : Fin 256 → ℝ) : nega (conj a) = (nega a)ᵀ := by
  ext i j
  simp only [Matrix.transpose_apply, nega, conj]
  by_cases hij : i = j
  · subst hij; simp
  have hne : i - j ≠ 0 := sub_ne_zero.2 hij
  have hneg : j - i = -(i - j) := by rw [neg_sub]
  rcases lt_or_gt_of_ne hij with hl | hl
  · rw [if_neg (not_le.2 hl), if_pos hl.le, if_neg hne, hneg, neg_neg]
  · rw [if_pos hl.le, if_neg (not_le.2 hl), if_neg hne, hneg]

lemma sq_rmul (c y : Fin 256 → ℝ) : rmul c y ⬝ᵥ rmul c y = Q (rmul y (conj y)) c := by
  rw [rmul_comm' c y, rmul_comm' y (conj y)]
  unfold Q
  rw [nega_rmul, nega_conj, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rfl

lemma SA_rmul_conj (y : Fin 256 → ℝ) : SA (rmul y (conj y)) := by
  change (nega (rmul y (conj y)))ᵀ = nega (rmul y (conj y))
  rw [nega_rmul, nega_conj, Matrix.transpose_mul, Matrix.transpose_transpose]

noncomputable def Bridge (N1 : Fin 5 → Fin 256 → ℤ) (N2 : Fin 6 → Fin 256 → ℤ) : Fin 256 → ℝ :=
  ∑ l, rmul (rV (N1 l)) (conj (rV (N1 l))) + (2 : ℝ) • ∑ l, rmul (rV (N2 l)) (conj (rV (N2 l)))

lemma nega_zero' : nega (0 : Fin 256 → ℝ) = 0 := by ext i j; simp [nega]

lemma Q_sum {ι : Type*} (s : Finset ι) (a : ι → Fin 256 → ℝ) (x : Fin 256 → ℝ) :
    Q (∑ i ∈ s, a i) x = ∑ i ∈ s, Q (a i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Q, nega_zero']
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Q_add, ih]

lemma Qw_eq (N1 : Fin 5 → Fin 256 → ℤ) (N2 : Fin 6 → Fin 256 → ℤ) (c : Fin 256 → ℤ) :
    Qw N1 N2 c = Q (Bridge N1 N2) (cR c) := by
  unfold Qw Bridge
  rw [Q_add, Q_smul, Q_sum, Q_sum]
  simp only [sq_rmul]

lemma SA_Gr (N1 : Fin 5 → Fin 256 → ℤ) (N2 : Fin 6 → Fin 256 → ℤ) : SA (Bridge N1 N2) := by
  unfold Bridge
  have hs : ∀ {ι : Type} (s : Finset ι) (a : ι → Fin 256 → ℝ), (∀ i, SA (a i)) → SA (∑ i ∈ s, a i) := by
    intro ι s a ha
    classical
    induction s using Finset.induction_on with
    | empty =>
      change (nega (∑ i ∈ (∅ : Finset ι), a i))ᵀ = nega (∑ i ∈ (∅ : Finset ι), a i)
      ext i j; simp [nega]
    | insert i s hi ih => rw [Finset.sum_insert hi]; exact SA_add (ha i) ih
  exact SA_add (hs _ _ fun l => SA_rmul_conj _) (SA_smul _ (hs _ _ fun l => SA_rmul_conj _))

lemma Qw_nonneg (N1 : Fin 5 → Fin 256 → ℤ) (N2 : Fin 6 → Fin 256 → ℤ) (c : Fin 256 → ℤ) : 0 ≤ Qw N1 N2 c := by
  unfold Qw
  have h : ∀ v : Fin 256 → ℝ, 0 ≤ v ⬝ᵥ v := fun v => by
    simp only [dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have := Finset.sum_nonneg fun l (_ : l ∈ (univ : Finset (Fin 5))) => h (rmul (cR c) (rV (N1 l)))
  have := Finset.sum_nonneg fun l (_ : l ∈ (univ : Finset (Fin 6))) => h (rmul (cR c) (rV (N2 l)))
  positivity

lemma cast_rmul (a b : Fin 256 → ℤ) (j : Fin 256) :
    ((rmul a b j : ℤ) : ℝ) = rmul (rV a) (rV b) j := by
  have := rmul_map (Int.castRingHom ℝ) a b j
  simp only [eq_intCast] at this
  exact this

lemma cast_conjZ (a : Fin 256 → ℤ) : rV (conjZ a) = conj (rV a) := by
  funext m; simp only [rV, conjZ, conj]; split_ifs <;> push_cast <;> rfl

lemma unitR_gArr (nom lam off : ℤ) (N1 : Fin 5 → Fin 256 → ℤ) (N2 : Fin 6 → Fin 256 → ℤ) :
    unitR (checkP2 nom lam off) (gArr N1 N2) 56 =
      (((2 ^ 88 / nom : ℤ) : ℝ) / 2 ^ 88) • Bridge N1 N2 := by
  have hG : ∀ j (hj : j < 128), ((gArr N1 N2).getD j 0 : ℝ) = Bridge N1 N2 ⟨j, by omega⟩ := by
    intro j hj
    simp only [gArr, getD_ofFn _ j hj, Bridge, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    congr 1
    · exact Finset.sum_congr rfl fun l _ => by rw [cast_rmul, cast_conjZ]
    · congr 1; exact Finset.sum_congr rfl fun l _ => by rw [cast_rmul, cast_conjZ]
  have hSA := (SA_iff _).1 (SA_Gr N1 N2)
  have e88 : (2 : ℝ) ^ (56 + 32) = 2 ^ 88 := by norm_num
  funext m
  simp only [unitR, Pi.smul_apply, smul_eq_mul, checkP2, e88]
  by_cases h1 : m.1 ≤ 127
  · have hv : ((gArr N1 N2).getD m.1 0 : ℝ) = Bridge N1 N2 m := by rw [hG m.1 (by omega)]
    by_cases h0 : m.1 = 0
    · have hm0 : m = 0 := Fin.ext h0
      have hv0 : ((gArr N1 N2).getD 0 0 : ℝ) = Bridge N1 N2 m := by rw [← hv, h0]
      simp only [h0, if_true, hv0]; ring
    · simp only [h0, h1, if_false, if_true, hv]; ring
  · have h0 : m.1 ≠ 0 := by omega
    simp only [h0, h1, if_false]
    by_cases h2 : 129 ≤ m.1
    · simp only [h2, if_true]
      have hm : m ≠ 0 := fun h => h0 (by rw [h]; rfl)
      have e : (-m : Fin 256) = ⟨256 - m.1, by omega⟩ := by
        ext; rw [Fin.val_neg]; simp [hm] <;> omega
      rw [hG (256 - m.1) (by omega), ← e, hSA m hm]
      try ring
    · simp only [h2, if_false]
      have hm : m = 128 := Fin.ext (by simp; omega)
      have h128 : Bridge N1 N2 128 = 0 := by
        have := hSA 128 (by decide)
        have e : (-(128 : Fin 256)) = 128 := by decide
        rw [e] at this; linarith
      rw [hm, h128]; ring

end Rime.Lemmas.Hybrids.C
