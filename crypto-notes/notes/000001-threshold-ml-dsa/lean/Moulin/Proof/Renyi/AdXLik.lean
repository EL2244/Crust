import Moulin.Proof.Renyi.AdXBase

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal

namespace Moulin.Proof.Renyi.Ad.XL

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : Type} [Fintype J] [DecidableEq J] {V : Type}
variable {Y : Layout ι J}

noncomputable def fac (ρ : ℝ) (A : Acts Y V) (al be : J → V → (ι → ℝ) → ℝ) (y : ι → ℝ) (j : J)
    (o : Option (V × Bool)) (x : ι → ℝ) : ℝ :=
  match o with
  | none => 1
  | some (a, true) => al j a x / A.g j a * nI ρ A j a y x
  | some (a, false) => be j a x / (1 - A.g j a)

lemma lik_fac (ρ : ℝ) (A : Acts Y V) (al be : J → V → (ι → ℝ) → ℝ) (s : St ι J V) (x : ι → ℝ) :
    lik ρ A al be s x = ∏ j, fac ρ A al be s.2 j (s.1 j) x := rfl

lemma prod_le_pow_mul {f g : J → ℝ} {k : ℝ} (hf : ∀ j, 0 ≤ f j) (h : ∀ j, f j ≤ k * g j) :
    ∏ j, f j ≤ k ^ Fintype.card J * ∏ j, g j := by
  calc ∏ j, f j ≤ ∏ j, (k * g j) := prod_le_prod₀ (fun j _ => hf j) (fun j _ => h j)
    _ = _ := by rw [prod_mul_distrib, prod_const, card_univ]

lemma pow_mul_le_prod {f g : J → ℝ} {k : ℝ} (h0 : ∀ j, 0 ≤ k * g j) (h : ∀ j, k * g j ≤ f j) :
    k ^ Fintype.card J * ∏ j, g j ≤ ∏ j, f j := by
  calc k ^ Fintype.card J * ∏ j, g j = ∏ j, (k * g j) := by
        rw [prod_mul_distrib, prod_const, card_univ]
    _ ≤ _ := prod_le_prod₀ (fun j _ => h0 j) (fun j _ => h j)

section Lik

variable {ρ bb Smax cap gb cb ρ0 : ℝ} {A : Acts Y V}

lemma fac_i_pos (hG : Gate ρ bb Smax cap gb cb ρ0 A) (hW : IdealW ρ Smax gb A) (hcb : cb < 1)
    (hgb : gb < 1) (hn : ∀ j b y x, 0 < nI ρ A j b y x) (y : ι → ℝ) (j : J) (o : Option (V × Bool))
    (x : ι → ℝ) : 0 < fac ρ A (aI ρ A) (bI ρ Smax gb A) y j o x := by
  rcases o with _ | ⟨a, _ | _⟩
  · simp [fac]
  · have : 0 < 1 - A.g j a := by linarith [hG.g_le j a]
    exact div_pos (bI_pos hG hW hcb j a x) this
  · exact mul_pos (div_pos (aI_pos hG j a x) (hG.g_pos j a)) (hn j a y x)

lemma lik_i_pos (hG : Gate ρ bb Smax cap gb cb ρ0 A) (hW : IdealW ρ Smax gb A) (hcb : cb < 1)
    (hgb : gb < 1) (hn : ∀ j b y x, 0 < nI ρ A j b y x) (s : St ι J V) (x : ι → ℝ) :
    0 < lik ρ A (aI ρ A) (bI ρ Smax gb A) s x := by
  rw [lik_fac]
  exact prod_pos fun j _ => fac_i_pos hG hW hcb hgb hn s.2 j (s.1 j) x

lemma alR_nn (hG : Gate ρ bb Smax cap gb cb ρ0 A) (hρ0 : 0 ≤ ρ0) (j : J) (b : V) (x : ι → ℝ) :
    0 ≤ alR ρ Smax cap ρ0 A j b x := by
  have ha := aI_pos hG j b x
  have hp := hG.nonneg j b x
  unfold alR eA
  split_ifs <;> nlinarith

lemma beR_nn (hG : Gate ρ bb Smax cap gb cb ρ0 A) (hW : IdealW ρ Smax gb A) (hcb : cb < 1)
    (hρ0 : 0 ≤ ρ0) (j : J) (b : V) (x : ι → ℝ) : 0 ≤ beR ρ Smax cap gb ρ0 A j b x := by
  have hb := bI_pos hG hW hcb j b x
  have hs := one_le_sum hG hW j b x
  have hp := hG.le_one j b x
  have hc := cc_pos hG j b
  unfold beR eR
  unfold cc at hc
  split_ifs <;> nlinarith

lemma fac_r_nn (hG : Gate ρ bb Smax cap gb cb ρ0 A) (hW : IdealW ρ Smax gb A) (hcb : cb < 1)
    (hgb : gb < 1) (hρ0 : 0 ≤ ρ0) (hn : ∀ j b y x, 0 < nI ρ A j b y x) (y : ι → ℝ) (j : J)
    (o : Option (V × Bool)) (x : ι → ℝ) :
    0 ≤ fac ρ A (alR ρ Smax cap ρ0 A) (beR ρ Smax cap gb ρ0 A) y j o x := by
  rcases o with _ | ⟨a, _ | _⟩
  · simp [fac]
  · have : 0 < 1 - A.g j a := by linarith [hG.g_le j a]
    exact div_nonneg (beR_nn hG hW hcb hρ0 j a x) this.le
  · exact mul_nonneg (div_nonneg (alR_nn hG hρ0 j a x) (hG.g_pos j a).le) (hn j a y x).le

lemma fac_r_bounds (hG : Gate ρ bb Smax cap gb cb ρ0 A) (hW : IdealW ρ Smax gb A) (hcb : cb < 1)
    (hgb : gb < 1) (hρ0 : 0 ≤ ρ0) (hn : ∀ j b y x, 0 < nI ρ A j b y x) {η1 : ℝ} (hη1 : ρ0 ≤ η1)
    (hη1c : ρ0 * cb ≤ η1 * (1 - cb)) (y : ι → ℝ) (j : J) (o : Option (V × Bool)) (x : ι → ℝ) :
    (1 - η1) * fac ρ A (aI ρ A) (bI ρ Smax gb A) y j o x ≤
        fac ρ A (alR ρ Smax cap ρ0 A) (beR ρ Smax cap gb ρ0 A) y j o x ∧
      fac ρ A (alR ρ Smax cap ρ0 A) (beR ρ Smax cap gb ρ0 A) y j o x ≤
        (1 + η1) * fac ρ A (aI ρ A) (bI ρ Smax gb A) y j o x := by
  have hη0 : 0 ≤ η1 := hρ0.trans hη1
  rcases o with _ | ⟨a, _ | _⟩
  · simp only [fac]; constructor <;> linarith
  · have hg : 0 < 1 - A.g j a := by linarith [hG.g_le j a]
    have h := abs_le.1 (relR hG hW hρ0 hη0 hη1c j a x)
    simp only [fac, beR]
    constructor
    · rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by linarith) hg.le
    · rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by linarith) hg.le
  · have hg := hG.g_pos j a
    have hnn := hn j a y x
    have h := abs_le.1 (relA hG hρ0 hη1 j a x)
    have hk : 0 < nI ρ A j a y x / A.g j a := div_pos hnn hg
    simp only [fac, alR]
    constructor
    · have e1 : (1 - η1) * (aI ρ A j a x / A.g j a * nI ρ A j a y x) =
          ((1 - η1) * aI ρ A j a x) * (nI ρ A j a y x / A.g j a) := by ring
      have e2 : (aI ρ A j a x + eA ρ Smax cap ρ0 A j a x) / A.g j a * nI ρ A j a y x =
          (aI ρ A j a x + eA ρ Smax cap ρ0 A j a x) * (nI ρ A j a y x / A.g j a) := by ring
      rw [e1, e2]; exact mul_le_mul_of_nonneg_right (by linarith) hk.le
    · have e1 : (1 + η1) * (aI ρ A j a x / A.g j a * nI ρ A j a y x) =
          ((1 + η1) * aI ρ A j a x) * (nI ρ A j a y x / A.g j a) := by ring
      have e2 : (aI ρ A j a x + eA ρ Smax cap ρ0 A j a x) / A.g j a * nI ρ A j a y x =
          (aI ρ A j a x + eA ρ Smax cap ρ0 A j a x) * (nI ρ A j a y x / A.g j a) := by ring
      rw [e1, e2]; exact mul_le_mul_of_nonneg_right (by linarith) hk.le

lemma lik_r_bounds (hG : Gate ρ bb Smax cap gb cb ρ0 A) (hW : IdealW ρ Smax gb A) (hcb : cb < 1)
    (hgb : gb < 1) (hρ0 : 0 ≤ ρ0) (hn : ∀ j b y x, 0 < nI ρ A j b y x) {η1 η : ℝ} (hη1 : ρ0 ≤ η1)
    (hη1c : ρ0 * cb ≤ η1 * (1 - cb)) (hη : (1 + η1) ^ Fintype.card J ≤ 1 + η) (hη' : η < 1)
    (s : St ι J V) (x : ι → ℝ) :
    (1 - η) * lik ρ A (aI ρ A) (bI ρ Smax gb A) s x ≤
        lik ρ A (alR ρ Smax cap ρ0 A) (beR ρ Smax cap gb ρ0 A) s x ∧
      lik ρ A (alR ρ Smax cap ρ0 A) (beR ρ Smax cap gb ρ0 A) s x ≤
        (1 + η) * lik ρ A (aI ρ A) (bI ρ Smax gb A) s x := by
  have hη0 : 0 ≤ η1 := hρ0.trans hη1
  have hpos := lik_i_pos hG hW hcb hgb hn s x
  have fb := fun j => fac_r_bounds hG hW hcb hgb hρ0 hn hη1 hη1c s.2 j (s.1 j) x
  have fi := fun j => fac_i_pos hG hW hcb hgb hn s.2 j (s.1 j) x
  rw [lik_fac, lik_fac] at *
  have hbern : 1 + (Fintype.card J : ℝ) * η1 ≤ (1 + η1) ^ Fintype.card J :=
    one_add_mul_le_pow (by linarith) _
  have hnη : (Fintype.card J : ℝ) * η1 ≤ η := by linarith
  have hη00 : 0 ≤ η := by
    have : (0 : ℝ) ≤ (Fintype.card J : ℝ) * η1 := by positivity
    linarith
  constructor
  · by_cases hJ : Fintype.card J = 0
    · have : IsEmpty J := Fintype.card_eq_zero_iff.1 hJ
      simp only [univ_eq_empty, prod_empty]
      linarith
    · have hn1 : (1 : ℝ) ≤ Fintype.card J := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hJ
      have hη1' : η1 ≤ 1 := by nlinarith
      have hlow : (1 - η1) ^ Fintype.card J * ∏ j, fac ρ A (aI ρ A) (bI ρ Smax gb A) s.2 j (s.1 j) x ≤
          ∏ j, fac ρ A (alR ρ Smax cap ρ0 A) (beR ρ Smax cap gb ρ0 A) s.2 j (s.1 j) x :=
        pow_mul_le_prod (fun j => mul_nonneg (by linarith) (fi j).le) fun j => (fb j).1
      have hb2 : 1 + (Fintype.card J : ℝ) * (-η1) ≤ (1 + -η1) ^ Fintype.card J :=
        one_add_mul_le_pow (by linarith) _
      have : 1 - η ≤ (1 - η1) ^ Fintype.card J := by
        rw [← sub_eq_add_neg] at hb2; linarith
      exact le_trans (mul_le_mul_of_nonneg_right this hpos.le) hlow
  · have hup : ∏ j, fac ρ A (alR ρ Smax cap ρ0 A) (beR ρ Smax cap gb ρ0 A) s.2 j (s.1 j) x ≤
        (1 + η1) ^ Fintype.card J * ∏ j, fac ρ A (aI ρ A) (bI ρ Smax gb A) s.2 j (s.1 j) x :=
      prod_le_pow_mul (fun j => fac_r_nn hG hW hcb hgb hρ0 hn s.2 j (s.1 j) x) fun j => (fb j).2
    exact hup.trans (mul_le_mul_of_nonneg_right hη hpos.le)

end Lik

end Moulin.Proof.Renyi.Ad.XL
