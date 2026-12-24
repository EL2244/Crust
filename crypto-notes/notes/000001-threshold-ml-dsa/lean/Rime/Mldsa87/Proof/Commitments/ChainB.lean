import Rime.Mldsa87.Proof.Commitments.ChainA
import Rime.Mldsa87.Proof.Commitments.Rates
import Rime.Mldsa87.Proof.Commitments.Slope
import Rime.Mldsa87.Proof.Commitments.StepComp
import Rime.Mldsa87.Proof.Commitments.StepLazy
import Rime.Mldsa87.Proof.Commitments.StepNever
noncomputable section
namespace Rime.Lemmas.OneRound.Tok
open Classical Function
open scoped ENNReal NNReal
open Rime.Lemmas.Binding
open Rime.Lemmas.GadgetBinding (piPMF prodPMF)
variable {𝒜 Rm X Gf U Y Cn Dm Dt Hn M : Type} {n : ℕ} [Fintype M] [AddCommGroup Rm] [AddCommGroup Dm] [Fintype Y]
namespace Hop
variable [Fintype U] [Nonempty U] [Nonempty Y] [Fintype Cn] [Nonempty Cn] [Fintype Dm] [Inhabited X] [Inhabited Gf]
  (H : Hop 𝒜 Rm X Gf U Y Cn Dm Dt Hn M n)

def gapN (b : Bool) (θ : Fin n) (κ : Fin n → Bool) : ℝ := H.gap (fun A => (H.S A).PR) fun A => H.testN A b θ κ
def gapS (b : Bool) (θ θ' : Fin n) (κ : Fin n → Bool) : ℝ := H.gap H.PP fun A => H.testS A b θ θ' κ
def part (b asked : Bool) (κ : Fin n → Bool) (θ : Fin n) : ℝ := H.good fun A => H.one A θ asked κ (H.plain A b)
variable {H}

theorem W_upon_le (F : H.Fine) (A θ asked μ) : W (upon (H.V A) θ asked) μ ≤ 1 :=
  W_le_one (upon_mass (F.sound A).mass θ asked) μ
theorem comp_le (F : H.Fine) (A K b θ κ k) : H.comp A K b θ κ k ≤ 1 :=
  Ex_le_const _ fun _ => Ex_le_const _ fun _ => W_upon_le F _ _ _ _
theorem serves_le (A : 𝒜) : (Ex (H.S A).mu fun d => ind (¬ H.serves A d)) ≤ 1 := Ex_le_const _ fun _ => ind_le_one _
theorem kind_true (A : 𝒜) : H.kind A true = H.gadget A (H.opened A) := funext fun _ => if_pos rfl
theorem Ex_linear {α : Type} (p : PMF α) {f g : α → ℝ≥0∞} {a b c d : ℝ≥0∞} (h : ∀ r, f r ≤ a * (g r + b) + c + d) :
    Ex p f ≤ a * (Ex p g + b) + c + d := by
  refine (Ex_mono p h).trans_eq ?_
  rw [Ex_add, Ex_add, Ex_mul_left, Ex_add, Ex_const, Ex_const, Ex_const]

variable (F : H.Fine) {b cc ch : ℝ≥0} {x e y : ℝ} (hy : 0 < y) (he : 0 ≤ e)
  (hE : ∀ A, H.Good A → Entries (H.V A) H.far x e)
include F hy he hE
theorem never_le (hS : H.Smooth b) (κ θ) : H.part false false κ θ ≤ b * ((1 + y) * (H.part true false κ θ + e) +
    (1 + 1 / y) * x ^ 2 + H.lost + H.bad + (H.gapN false θ κ - H.gapN true θ κ)) := by
  have t1 : ∀ A s D, H.testN A s θ κ D ≤ 1 := fun A s D => W_upon_le F _ _ _ _
  have r1 : ∀ s A, (Ex (H.S A).PR fun R => H.testN A s θ κ ((H.S A).D false R)) ≤ 1 := fun s A =>
    Ex_le_const _ fun _ => t1 _ _ _
  have h1 : H.part false false κ θ ≤ b * H.good fun A => Ex (H.S A).PR fun R => H.testN A false θ κ ((H.S A).D false R) :=
    good_le_mul (r1 false) fun A hA => (H.never F A θ κ).1 b hS hA
  have h2 := good_le_mean (H := H) (r1 false)
  have h3 : H.gapN false θ κ - H.gapN true θ κ =
      H.mean (fun A => Ex (H.S A).PR fun R => H.testN A false θ κ ((H.S A).D false R)) -
      H.mean (fun A => Ex (H.S A).PR fun R => H.testN A true θ κ ((H.S A).D false R)) := by
    have u : (fun A => Ex (unif Dm) (H.testN A true θ κ)) = fun A => Ex (unif Dm) (H.testN A false θ κ) :=
      funext fun A => (H.never F A θ κ).2.2
    simp only [gapN, gap, mean, u]; ring
  have h4 := mean_le_good (H := H) (r1 true)
  have h5 : H.good (fun A => Ex (H.S A).PR fun R => H.testN A true θ κ ((H.S A).D false R)) ≤
      (1 + y) * (H.part true false κ θ + e) + (1 + 1 / y) * x ^ 2 + H.lost :=
    good_linear (by linarith) he (by positivity) (fun A => W_upon_le F _ _ _ _) serves_le fun A hA => by
      rw [← (H.never F A θ κ).2.1, one, one, plain, kind_true, W_update_bind, W_update_bind]
      exact Ex_linear _ fun R => H.lazy F x e y hy he A hA (hE A hA) _ θ false R
  exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) b.2)
theorem gadget_le (hC : H.Splits cc) (κ θ) : H.good (fun A => H.comp A (H.gadget A (H.late A)) true θ κ n) ≤
    (1 + y) * (cc * H.part true true κ θ + H.bad + H.η₁ * ∑ θ', H.gapS true θ θ' κ + e) + (1 + 1 / y) * x ^ 2 + H.lost := by
  have h1 : H.good (fun A => H.comp A (H.gadget A (H.late A)) true θ κ n) ≤
      (1 + y) * (H.good (fun A => H.comp A (H.kind A true) true θ κ n) + e) + (1 + 1 / y) * x ^ 2 + H.lost :=
    good_linear (by linarith) he (by positivity) (fun A => comp_le F _ _ _ _ _ _) serves_le fun A hA => by
      rw [kind_true]
      exact Ex_linear _ fun R => Ex_linear _ fun R' => H.lazy F x e y hy he A hA (hE A hA) _ θ true _
  have h2 := good_le_mean (H := H) fun A => comp_le F A (H.kind A true) true θ κ n
  have h3 : H.mean (fun A => H.comp A (H.kind A true) true θ κ n) =
      H.mean (fun A => H.comp A (H.kind A true) true θ κ 0) + H.η₁ * ∑ θ', H.gapS true θ θ' κ := H.comp_eq F true θ κ
  have h4 := mean_le_good (H := H) fun A => comp_le F A (H.kind A true) true θ κ 0
  have h5 : H.good (fun A => H.comp A (H.kind A true) true θ κ 0) ≤ cc * H.part true true κ θ :=
    good_le_mul (fun A => W_upon_le F _ _ _ _) fun A _ => (H.conv cc hC A _ true θ κ).2
  have h6 : 0 ≤ 1 + y := by linarith
  have h7 := mul_le_mul_of_nonneg_left (show H.good (fun A => H.comp A (H.kind A true) true θ κ n) + e ≤
    cc * H.part true true κ θ + H.bad + H.η₁ * ∑ θ', H.gapS true θ θ' κ + e by linarith) h6
  linarith
omit hy he hE in
theorem real_le (hC : H.Splits cc) (κ θ) : H.part false true κ θ ≤
    cc * (H.good (fun A => H.comp A (H.kind A false) false θ κ n) + H.bad - H.η₁ * ∑ θ', H.gapS false θ θ' κ) := by
  have h1 : H.part false true κ θ ≤ cc * H.good fun A => H.comp A (H.kind A false) false θ κ 0 :=
    good_le_mul (fun A => comp_le F _ _ _ _ _ _) fun A _ => (H.conv cc hC A _ false θ κ).1
  have h2 := good_le_mean (H := H) fun A => comp_le F A (H.kind A false) false θ κ 0
  have h3 : H.mean (fun A => H.comp A (H.kind A false) false θ κ n) =
      H.mean (fun A => H.comp A (H.kind A false) false θ κ 0) + H.η₁ * ∑ θ', H.gapS false θ θ' κ := H.comp_eq F false θ κ
  have h4 := mean_le_good (H := H) fun A => comp_le F A (H.kind A false) false θ κ n
  exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) cc.2)
omit hy he hE in
theorem marks_le {ι : Type} {J : Bool → 𝒜 → Challenge n Rm U Dm Hn} {c err : ℝ} {I : Finset ι} {z u : ι → ℝ}
    (hb : 1 ≤ b) (hS : H.Smooth b) (hJ : H.Hinted J ch) (hM : ∀ A, H.Good A → Marks (H.V A) c)
    (hN : Mark.Nodes c I z u err) (hz : ∀ j ∈ I, 0 ≤ z j ∧ z j ≤ 1) (κ) :
    ∑ θ, H.good (fun A => H.comp A (H.kind A false) false θ κ n) ≤ ch * b ^ n *
      (ch * b ^ n * ∑ θ, H.good (fun A => H.comp A (H.gadget A (H.late A)) true θ κ n) + H.share / H.η₁ *
        ((∑ j ∈ I, |u j|) * H.bad + err - ∑ j ∈ I, u j *
          (H.mean (fun A => H.testA A (z j) κ (J true A)) - H.mean fun A => H.testA A (z j) κ (J false A)))) := by
  obtain ⟨g₁, z₁, s₁, r₁, t₁, f₁⟩ := H.rates F c hM (J true) κ
  obtain ⟨g₀, z₀, s₀, r₀, t₀, f₀⟩ := H.rates F c hM (J false) κ
  have hη := F.η₁_pos
  have sh : 0 ≤ H.share := by unfold share; positivity
  have hK : (0 : ℝ) ≤ ch * b ^ n := by positivity
  have n1 : ∀ (K : (A : 𝒜) → Rm → PMF (Tape M U Y X Hn Dm Dt)) s A, ∑ θ, H.comp A (K A) s θ κ n ≤ (n : ℝ≥0∞) := fun K s A =>
    (Finset.sum_le_sum fun θ _ => comp_le F A (K A) s θ κ n).trans_eq (by simp)
  have a0 : H.η₁ * ∑ θ, H.good (fun A => H.comp A (H.kind A false) false θ κ n) ≤
      ch * b ^ n * H.share * H.good fun A => H.singles A (J false A) κ := by
    have h := good_mul_le (H := H) (c := ENNReal.ofReal H.η₁) (d := ch * b ^ n * ENNReal.ofReal H.share)
      (by finiteness) (ENNReal.natCast_ne_top _) (fun A => (f₀ A).2)
      fun A hA => (H.slopeReal F b ch hb hS J hJ A hA κ).trans_eq (mul_assoc _ _ _).symm
    rw [good_sum fun θ A => comp_le F A _ _ θ κ n] at h
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal, ENNReal.toReal_ofReal hη.le,
      ENNReal.toReal_ofReal sh] using h
  have a1 : H.share * H.good (fun A => H.singles A (J true A) κ) ≤
      ch * b ^ n * H.η₁ * ∑ θ, H.good fun A => H.comp A (H.gadget A (H.late A)) true θ κ n := by
    have h := good_mul_le (H := H) (c := ENNReal.ofReal H.share) (d := ch * b ^ n * ENNReal.ofReal H.η₁)
      (by finiteness) (ENNReal.natCast_ne_top n) (n1 (fun A => H.gadget A (H.late A)) true)
      fun A hA => (H.slopeGadget F b ch hb hS J hJ A hA κ).trans_eq (mul_assoc _ _ _).symm
    rw [good_sum fun θ A => comp_le F A _ _ θ κ n] at h
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal, ENNReal.toReal_ofReal hη.le,
      ENNReal.toReal_ofReal sh] using h
  have a2 := (abs_le.1 (hN _ _ _ g₁ g₀ (z₁.trans z₀.symm))).1
  rw [Mark.miss, s₁, s₀, Finset.sum_congr rfl fun j hj => by rw [r₁ _ (hz j hj).1 (hz j hj).2, r₀ _ (hz j hj).1 (hz j hj).2]]
    at a2
  have a3 : ∑ j ∈ I, u j * (H.mean (fun A => H.testA A (z j) κ (J true A)) - H.mean fun A => H.testA A (z j) κ (J false A)) ≤
      ∑ j ∈ I, u j * (H.good (fun A => H.testA A (z j) κ (J true A)) - H.good fun A => H.testA A (z j) κ (J false A)) +
        (∑ j ∈ I, |u j|) * H.bad := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have p1 := good_le_mean (H := H) fun A => t₁ A (z j)
    have p2 := mean_le_good (H := H) fun A => t₁ A (z j)
    have p3 := good_le_mean (H := H) fun A => t₀ A (z j)
    have p4 := mean_le_good (H := H) fun A => t₀ A (z j)
    rcases abs_cases (u j) with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h] <;> nlinarith
  have a4 : H.good (fun A => H.singles A (J false A) κ) ≤ H.good (fun A => H.singles A (J true A) κ) +
      ((∑ j ∈ I, |u j|) * H.bad + err - ∑ j ∈ I, u j *
        (H.mean (fun A => H.testA A (z j) κ (J true A)) - H.mean fun A => H.testA A (z j) κ (J false A))) := by
    simp only [good] at a3 ⊢
    linarith
  refine le_of_mul_le_mul_left (a0.trans ?_) hη
  have a5 := mul_le_mul_of_nonneg_left a4 (mul_nonneg hK sh)
  have a6 := mul_le_mul_of_nonneg_left a1 hK
  have a7 : ∀ t s : ℝ, H.η₁ * (ch * b ^ n * (s + H.share / H.η₁ * t)) =
      ch * b ^ n * (H.η₁ * s) + ch * b ^ n * H.share * t := fun t s => by field_simp
  rw [a7]
  nlinarith
end Hop
end Rime.Lemmas.OneRound.Tok
