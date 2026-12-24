import Rime.Mldsa87.Proof.Commitments.Base
import Rime.Mldsa87.Proof.Lemmas.TokenInd
noncomputable section
namespace Rime.Lemmas.OneRound.Tok
open Classical Function
open scoped ENNReal NNReal
open Rime.Lemmas.Binding
open Rime.Lemmas.GadgetBinding (piPMF prodPMF)

theorem Ex_toReal_sum {α : Type} [Fintype α] (p : PMF α) {f : α → ℝ≥0∞} (hf : ∀ a, f a ≤ 1) :
    (Ex p f).toReal = ∑ a, (p a).toReal * (f a).toReal := by
  unfold Ex
  rw [tsum_fintype, ENNReal.toReal_sum fun a _ =>
    ENNReal.mul_ne_top (p.apply_ne_top a) (ne_top_of_le_ne_top ENNReal.one_ne_top (hf a))]
  simp only [ENNReal.toReal_mul]
theorem sum_toReal {α : Type} [Fintype α] (p : PMF α) : ∑ a, (p a).toReal = 1 := by
  have h := Ex_toReal_sum p (f := fun _ => 1) fun _ => le_rfl
  simpa using h.symm
theorem Ex_swap_toReal {α β : Type} [Fintype β] (p : PMF α) (q : PMF β) {f : β → α → ℝ≥0∞} (hf : ∀ b a, f b a ≤ 1) :
    (Ex p fun a => Ex q fun b => f b a).toReal = ∑ b, (q b).toReal * (Ex p (f b)).toReal := by
  rw [Ex_comm, Ex_toReal_sum q fun b => Ex_le_const _ (hf b)]

variable {𝒜 Rm X Gf U Y Cn Dm Dt Hn M : Type} {n : ℕ} [Fintype M] [AddCommGroup Rm] [AddCommGroup Dm] [Fintype Y]
namespace Hop
section means
variable (H : Hop 𝒜 Rm X Gf U Y Cn Dm Dt Hn M n)
def mean (f : 𝒜 → ℝ≥0∞) : ℝ := (Ex H.ν f).toReal
def good (f : 𝒜 → ℝ≥0∞) : ℝ := (Ex H.ν fun A => ind (H.Good A) * f A).toReal
variable {H} {f g l : 𝒜 → ℝ≥0∞}
omit [Fintype M] in
theorem good_nonneg : 0 ≤ H.good f := ENNReal.toReal_nonneg
omit [Fintype M] in
theorem bad_nonneg : 0 ≤ H.bad := ENNReal.toReal_nonneg
omit [Fintype M] in
theorem lost_nonneg : 0 ≤ H.lost := ENNReal.toReal_nonneg
omit [Fintype M] in
theorem good_ne_top {k : ℝ≥0∞} (hk : k ≠ ⊤) (hf : ∀ A, f A ≤ k) : (Ex H.ν fun A => ind (H.Good A) * f A) ≠ ⊤ :=
  ne_top_of_le_ne_top hk (Ex_le_const _ fun A => (ind_mul_le _ _).trans (hf A))
omit [Fintype M] in
theorem good_le_mean (hf : ∀ A, f A ≤ 1) : H.good f ≤ H.mean f :=
  ENNReal.toReal_mono (Ex_ne_top _ hf) (Ex_mono _ fun _ => ind_mul_le _ _)
omit [Fintype M] in
theorem mean_le_good (hf : ∀ A, f A ≤ 1) : H.mean f ≤ H.good f + H.bad := by
  have h1 := good_ne_top (H := H) ENNReal.one_ne_top hf
  have h2 : (Ex H.ν fun A => ind (¬ H.Good A)) ≠ ⊤ := Ex_ne_top _ fun _ => ind_le_one _
  rw [mean, good, bad, ← ENNReal.toReal_add h1 h2]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h1, h2⟩) (Ex_split _ _ hf)
omit [Fintype M] in
theorem good_mul_le {c d k : ℝ≥0∞} (hd : d ≠ ⊤) (hk : k ≠ ⊤) (hg : ∀ A, g A ≤ k)
    (h : ∀ A, H.Good A → c * f A ≤ d * g A) : c.toReal * H.good f ≤ d.toReal * H.good g := by
  rw [good, good, ← ENNReal.toReal_mul, ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top hd (good_ne_top hk hg)) ?_
  rw [← Ex_mul_left, ← Ex_mul_left]
  refine Ex_mono _ fun A => ?_
  by_cases hA : H.Good A
  · simpa only [ind_true hA, one_mul] using h A hA
  · simp [ind_false hA]
omit [Fintype M] in
theorem good_le_mul {d : ℝ≥0} (hg : ∀ A, g A ≤ 1) (h : ∀ A, H.Good A → f A ≤ d * g A) : H.good f ≤ d * H.good g := by
  simpa using good_mul_le (H := H) (f := f) (c := 1) ENNReal.coe_ne_top ENNReal.one_ne_top hg
    fun A hA => by simpa using h A hA
omit [Fintype M] in
theorem good_sum {ι : Type} [Fintype ι] {f : ι → 𝒜 → ℝ≥0∞} (hf : ∀ i A, f i A ≤ 1) :
    H.good (fun A => ∑ i, f i A) = ∑ i, H.good (f i) := by
  simp only [good, Finset.mul_sum]
  rw [Ex_sum, ENNReal.toReal_sum fun i _ => good_ne_top ENNReal.one_ne_top (hf i)]
omit [Fintype M] in
theorem good_add (hf : ∀ A, f A ≤ 1) (hg : ∀ A, g A ≤ 1) : H.good (fun A => f A + g A) = H.good f + H.good g := by
  simp only [good, mul_add]
  rw [Ex_add, ENNReal.toReal_add (good_ne_top ENNReal.one_ne_top hf) (good_ne_top ENNReal.one_ne_top hg)]
omit [Fintype M] in
theorem good_mix {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (hf : ∀ A, f A ≤ 1) (hg : ∀ A, g A ≤ 1) :
    H.good (fun A => ENNReal.ofReal p * f A + ENNReal.ofReal (1 - p) * g A) = p * H.good f + (1 - p) * H.good g := by
  simp only [good, mul_add, mul_left_comm (ind _)]
  rw [Ex_add, Ex_mul_left, Ex_mul_left, ENNReal.toReal_add
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (good_ne_top ENNReal.one_ne_top hf))
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (good_ne_top ENNReal.one_ne_top hg)), ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal h0, ENNReal.toReal_ofReal (by linarith)]
omit [Fintype M] in
theorem good_linear {y e w : ℝ} (hy : 0 ≤ y) (he : 0 ≤ e) (hw : 0 ≤ w) (hg : ∀ A, g A ≤ 1) (hl : ∀ A, l A ≤ 1)
    (h : ∀ A, H.Good A → f A ≤ ENNReal.ofReal y * (g A + ENNReal.ofReal e) + ENNReal.ofReal w + l A) :
    H.good f ≤ y * (H.good g + e) + w + H.good l := by
  have g1 := good_ne_top (H := H) ENNReal.one_ne_top hg
  have l1 := good_ne_top (H := H) ENNReal.one_ne_top hl
  have key : (Ex H.ν fun A => ind (H.Good A) * f A) ≤
      ENNReal.ofReal y * ((Ex H.ν fun A => ind (H.Good A) * g A) + ENNReal.ofReal e) + ENNReal.ofReal w +
        Ex H.ν fun A => ind (H.Good A) * l A := by
    rw [← Ex_const H.ν (ENNReal.ofReal e), ← Ex_const H.ν (ENNReal.ofReal w), ← Ex_add, ← Ex_mul_left, ← Ex_add, ← Ex_add]
    refine Ex_mono _ fun A => ?_
    by_cases hA : H.Good A
    · simpa only [ind_true hA, one_mul] using h A hA
    · simp [ind_false hA]
  have t1 := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := y)) (ENNReal.add_ne_top.2 ⟨g1, ENNReal.ofReal_ne_top (r := e)⟩)
  have t2 := ENNReal.add_ne_top.2 ⟨t1, ENNReal.ofReal_ne_top (r := w)⟩
  refine (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨t2, l1⟩) key).trans_eq ?_
  rw [ENNReal.toReal_add t2 l1, ENNReal.toReal_add t1 ENNReal.ofReal_ne_top, ENNReal.toReal_mul,
    ENNReal.toReal_add g1 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hy, ENNReal.toReal_ofReal he,
    ENNReal.toReal_ofReal hw]
  rfl
omit [Fintype M] in
theorem gap_mean [Fintype Dm] {K : Type} [Fintype K] (q : PMF K) (ρ : 𝒜 → PMF Rm) {T : K → 𝒜 → Dm → ℝ≥0∞}
    (hT : ∀ κ A D, T κ A D ≤ 1) :
    H.gap ρ (fun A D => Ex q fun κ => T κ A D) = ∑ κ, (q κ).toReal * H.gap ρ (T κ) := by
  simp only [gap, mul_sub, Finset.sum_sub_distrib]
  rw [← Ex_swap_toReal H.ν q fun κ A => Ex_le_const _ fun R => hT κ A _,
    ← Ex_swap_toReal H.ν q fun κ A => Ex_le_const _ (hT κ A)]
  congr 3 <;> funext A <;> exact Ex_comm _ _ _
end means
end Hop
end Rime.Lemmas.OneRound.Tok
