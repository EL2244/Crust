import Moulin.Proof.Renyi.AdXLik

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal

namespace Moulin.Proof.Renyi.Ad.XL

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : Type} [Fintype J] [DecidableEq J] {V : Type}
variable {Ξ : Type} [Fintype Ξ] {Y : Layout ι J}

lemma estep_core (hL : SpecLik ι J V) {ρ : ℝ} (hρ : ρ ^ 2 < 1) {A : Acts Y V}
    (hg0 : ∀ j b, 0 < A.g j b) (hg1 : ∀ j b, A.g j b < 1) (S : Src Ξ ι)
    (al be : J → V → (ι → ℝ) → ℝ) (s : St ι J V) (j : J) (b : V) (hs : s.1 j = none)
    (h1 h2 : (ι → ℝ) → ℝ) :
    Integrable (fun z => S.Ex (fun x => lik ρ A al be (accU Y s j b z) x * h1 x)) (γ ι) ∧
    A.g j b * ∫ z, S.Ex (fun x => lik ρ A al be (accU Y s j b z) x * h1 x) ∂(γ ι) +
        (1 - A.g j b) * S.Ex (fun x => lik ρ A al be (rejU s j b) x * h2 x) =
      S.Ex (fun x => lik ρ A al be s x * (al j b x * h1 x + be j b x * h2 x)) := by
  obtain ⟨-, -, hnI, hL'⟩ := hL Y ρ A hρ hg0 hg1
  obtain ⟨-, -, hup⟩ := hL' al be
  have hg := hg0 j b
  have hg' : 0 < 1 - A.g j b := by linarith [hg1 j b]
  have hacc : ∀ z x, lik ρ A al be (accU Y s j b z) x * h1 x =
      (lik ρ A al be s x * (al j b x / A.g j b) * h1 x) * nI ρ A j b (accU Y s j b z).2 x :=
    fun z x => by rw [(hup s j b hs x).1 z]; ring
  have hrej : ∀ x, lik ρ A al be (rejU s j b) x = lik ρ A al be s x * (be j b x / (1 - A.g j b)) :=
    fun x => (hup s j b hs x).2
  have hint : ∀ x, Integrable (fun z => lik ρ A al be (accU Y s j b z) x * h1 x) (γ ι) :=
    fun x => by simp_rw [hacc]; exact (hnI s j b x).1.const_mul _
  refine ⟨ex_integrable S hint, ?_⟩
  rw [ex_integral S hint]
  have hI : ∀ x, ∫ z, lik ρ A al be (accU Y s j b z) x * h1 x ∂(γ ι) =
      lik ρ A al be s x * (al j b x / A.g j b) * h1 x := fun x => by
    simp_rw [hacc]; rw [integral_const_mul, (hnI s j b x).2, mul_one]
  simp_rw [hI, hrej]
  rw [← ex_mul, ← ex_mul, ← ex_add]
  refine ex_congr S fun x => ?_
  field_simp
  try ring

lemma nused_update (d : Dst J V) (j : J) (hd : d j = none) (o : V × Bool) :
    nused (Function.update d j (some o)) = nused d + 1 := by
  unfold nused
  have e : (univ.filter fun j' => (Function.update d j (some o) j').isSome) =
      insert j (univ.filter fun j' => (d j').isSome) := by
    ext j'
    by_cases h : j' = j
    · subst h; simp
    · simp [h]
  rw [e, card_insert_of_notMem (by simp [hd])]

lemma nused_acc (s : St ι J V) (j : J) (hs : s.1 j = none) (b : V) (z : ι → ℝ) :
    nused (accU Y s j b z).1 = nused s.1 + 1 := nused_update s.1 j hs _
lemma nused_rej (s : St ι J V) (j : J) (hs : s.1 j = none) (b : V) :
    nused (rejU s j b).1 = nused s.1 + 1 := nused_update s.1 j hs _

lemma good_update {ρ cap : ℝ} {A : Acts Y V} (d : Dst J V) (j : J) (hd : d j = none) (b : V)
    (acc : Bool) (x : ι → ℝ) :
    Good ρ cap A (Function.update d j (some (b, acc))) x ↔ Good ρ cap A d x ∧ |A.S ρ j b x| ≤ cap := by
  constructor
  · intro h
    refine ⟨fun j' b' acc' hj' => ?_, h j b acc (by simp)⟩
    have hne : j' ≠ j := fun e => by subst e; rw [hd] at hj'; cases hj'
    exact h j' b' acc' (by rw [Function.update_of_ne hne]; exact hj')
  · rintro ⟨h, hc⟩ j' b' acc' hj'
    by_cases e : j' = j
    · subst e
      simp at hj'
      rw [← hj'.1]; exact hc
    · rw [Function.update_of_ne e] at hj'
      exact h j' b' acc' hj'

lemma good_init {ρ cap : ℝ} {A : Acts Y V} (x : ι → ℝ) : Good ρ cap A (init ι J V).1 x :=
  fun j b acc h => by simp [init] at h

section Lik

variable {ρ bb Smax cap gb cb ρ0 : ℝ} {A : Acts Y V}

lemma lik_good (hG : Gate ρ bb Smax cap gb cb ρ0 A) (hW : IdealW ρ Smax gb A) (hgb : gb < 1)
    (hn : ∀ j b y x, 0 < nI ρ A j b y x) (s : St ι J V) (x : ι → ℝ) (hgd : Good ρ cap A s.1 x) :
    lik ρ A A.p (fun j b x => 1 - A.p j b x) s x ≤
      lik ρ A (alR ρ Smax cap ρ0 A) (beR ρ Smax cap gb ρ0 A) s x := by
  rw [lik_fac, lik_fac]
  refine prod_le_prod₀ (fun j _ => ?_) fun j _ => ?_
  · rcases h : s.1 j with _ | ⟨a, _ | _⟩
    · simp [fac]
    · have : 0 < 1 - A.g j a := by linarith [hG.g_le j a]
      exact div_nonneg (by linarith [hG.le_one j a x]) this.le
    · exact mul_nonneg (div_nonneg (hG.nonneg j a x) (hG.g_pos j a).le) (hn j a s.2 x).le
  · rcases h : s.1 j with _ | ⟨a, _ | _⟩
    · simp [fac]
    · have : 0 < 1 - A.g j a := by linarith [hG.g_le j a]
      simp only [fac, beR]
      exact div_le_div_of_nonneg_right (good_rej hG hW j a x (hgd j a false h)) this.le
    · simp only [fac, alR]
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (good_acc hG j a x (hgd j a true h)) (hG.g_pos j a).le)
        (hn j a s.2 x).le

end Lik

end Moulin.Proof.Renyi.Ad.XL
