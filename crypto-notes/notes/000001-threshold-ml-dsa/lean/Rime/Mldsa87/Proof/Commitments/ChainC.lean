import Rime.Mldsa87.Proof.Commitments.ChainB
noncomputable section
namespace Rime.Lemmas.OneRound.Tok
open Classical Function
open scoped ENNReal NNReal
open Rime.Lemmas.Binding
open Rime.Lemmas.GadgetBinding (piPMF prodPMF)

theorem join_le {C b cc K y η r N bad e w t ra rn ga gn q₀ q₁ s₀ s₁ d a : ℝ} (hb : 1 ≤ b) (hc : 1 ≤ cc) (hK : 1 ≤ K)
    (hy : 0 < y) (h₁ : (cc * K) ^ 2 * (1 + y) ≤ C) (h₂ : b * (1 + y) ≤ C) (hr : 0 ≤ r) (hN : 0 ≤ N) (hbad : 0 ≤ bad)
    (he : 0 ≤ e) (hw : 0 ≤ w) (ht : 0 ≤ t) (hga : 0 ≤ ga) (hgn : 0 ≤ gn)
    (n₁ : rn ≤ b * ((1 + y) * (gn + N * e) + N * (w + bad) + d)) (a₁ : ra ≤ cc * (q₀ + N * bad - η * s₀))
    (a₂ : q₀ ≤ K * (K * q₁ + r * (t - a))) (a₃ : q₁ ≤ (1 + y) * (cc * ga + N * bad + η * s₁ + N * e) + N * w) :
    ra + rn ≤ C * (ga + gn) + (cc * K ^ 2 * (1 + y) * (η * s₁) - cc * (η * s₀) - cc * K * (r * a) + b * d) +
      C * (r * t + 3 * N * bad + 2 * N * (w + e)) := by
  have k₂ : 1 ≤ K ^ 2 := one_le_pow₀ hK
  have c₁ : cc * K ^ 2 * (1 + y) ≤ C := le_trans (by
    have : 0 ≤ cc * K ^ 2 * (1 + y) := by positivity
    nlinarith) h₁
  have c₂ : cc * K ^ 2 ≤ C := le_trans (le_mul_of_one_le_right (by positivity) (by linarith)) c₁
  have c₃ : cc * K ≤ C := le_trans (mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)) c₂
  have c₄ : cc ≤ C := le_trans (le_mul_of_one_le_right (by linarith) hK) c₃
  have c₅ : b ≤ C := le_trans (le_mul_of_one_le_right (by linarith) (by linarith)) h₂
  have e₂ := mul_le_mul_of_nonneg_left a₂ (show 0 ≤ cc by linarith)
  have e₃ := mul_le_mul_of_nonneg_left a₃ (show 0 ≤ cc * K ^ 2 by positivity)
  have f₁ := mul_le_mul_of_nonneg_right h₁ hga
  have f₂ := mul_le_mul_of_nonneg_right h₂ hgn
  have f₃ := mul_le_mul_of_nonneg_right c₁ (show 0 ≤ N * bad + N * e by positivity)
  have f₄ := mul_le_mul_of_nonneg_right c₂ (show 0 ≤ N * w by positivity)
  have f₅ := mul_le_mul_of_nonneg_right c₃ (show 0 ≤ r * t by positivity)
  have f₆ := mul_le_mul_of_nonneg_right c₄ (show 0 ≤ N * bad by positivity)
  have f₇ := mul_le_mul_of_nonneg_right h₂ (show 0 ≤ N * e by positivity)
  have f₈ := mul_le_mul_of_nonneg_right c₅ (show 0 ≤ N * (w + bad) by positivity)
  linarith
theorem err_nonneg {ι : Type} {c err : ℝ} {I : Finset ι} {z u : ι → ℝ} (h : Mark.Nodes c I z u err) : 0 ≤ err := by
  have g : Mark.Grows (fun _ : Unit → Bool => (0 : ℝ)) c := fun z => by
    simpa [Mark.poly] using (Real.exp_pos _).le
  exact (abs_nonneg _).trans (h Unit _ _ g g rfl)

variable {𝒜 Rm X Gf U Y Cn Dm Dt Hn M : Type} {n : ℕ} [Fintype M] [AddCommGroup Rm] [AddCommGroup Dm] [Fintype Y]
namespace Hop
variable [Fintype U] [Nonempty U] [Nonempty Y] [Fintype Cn] [Nonempty Cn] [Fintype Dm] [Inhabited X] [Inhabited Gf]
  (H : Hop 𝒜 Rm X Gf U Y Cn Dm Dt Hn M n)
variable {H}
theorem typed_update (A : 𝒜) (κ : Fin n → Bool) (θ : Fin n) (s : Bool) :
    H.typed A (update κ θ s) = update (H.typed A κ) θ (mix H.η₁ (H.typeU A) (H.plain A s)) := by
  funext k
  by_cases h : k = θ
  · subst h; simp only [typed, update_self]
  · simp only [typed, update_of_ne h]
theorem value_split (F : H.Fine) (κ : Fin n → Bool) (θ : Fin n) : ∃ v : ℝ, 0 ≤ v ∧ ∀ s,
    H.good (fun A => W (H.V A) (H.typed A (update κ θ s))) =
      H.η₁ * v + (1 - H.η₁) * (H.part s true κ θ + H.part s false κ θ) := by
  refine ⟨H.good fun A => W (H.V A) (update (H.typed A κ) θ (H.typeU A)), good_nonneg, fun s => ?_⟩
  have w1 : ∀ A μ, W (H.V A) μ ≤ 1 := fun A => W_le_one (F.sound A).mass
  simp only [typed_update, W_update_mix _ _ _ F.η₁_pos.le F.η₁_le]
  rw [good_mix F.η₁_pos.le F.η₁_le (fun A => w1 A _) fun A => w1 A _, part, part,
    ← good_add (f := fun A => H.one A θ true κ (H.plain A s)) (g := fun A => H.one A θ false κ (H.plain A s))
      (fun A => W_upon_le F _ _ _ _) fun A => W_upon_le F _ _ _ _]
  simp only [one, ← W_upon]

variable (H) {ι : Type} (J : Bool → 𝒜 → Challenge n Rm U Dm Hn) (I : Finset ι) (z u : ι → ℝ)
def sumS (s : Bool) (κ : Fin n → Bool) : ℝ := ∑ θ, ∑ θ', H.gapS s θ θ' κ
def sumN (κ : Fin n → Bool) : ℝ := ∑ θ, (H.gapN false θ κ - H.gapN true θ κ)
def sumA (κ : Fin n → Bool) : ℝ := ∑ j ∈ I, u j *
  (H.mean (fun A => H.testA A (z j) κ (J true A)) - H.mean fun A => H.testA A (z j) κ (J false A))
def signed (b cc K y : ℝ) (κ : Fin n → Bool) : ℝ := cc * K ^ 2 * (1 + y) * (H.η₁ * H.sumS true κ) -
  cc * (H.η₁ * H.sumS false κ) - cc * K * (H.share / H.η₁ * H.sumA J I z u κ) + b * H.sumN κ
def fixed (err x e y : ℝ) : ℝ := H.share / H.η₁ * ((∑ j ∈ I, |u j|) * H.bad + err) + 3 * n * H.bad +
  2 * n * ((1 + 1 / y) * x ^ 2 + H.lost + e)
variable {H J I z u} (F : H.Fine) {b cc ch : ℝ≥0} {C c x e y err : ℝ}
include F
omit [Fintype U] [Nonempty U] [Nonempty Y] [Fintype Cn] [Nonempty Cn] [Fintype Dm] [Inhabited X] [Inhabited Gf] in
theorem ratio_nonneg : 0 ≤ H.share / H.η₁ := by
  have := F.η₁_pos
  unfold share; positivity
theorem step_le (hb : 1 ≤ b) (hcc : 1 ≤ cc) (hK : (1 : ℝ) ≤ ch * b ^ n) (hy : 0 < y) (he : 0 ≤ e)
    (k₁ : (cc * (ch * b ^ n) : ℝ) ^ 2 * (1 + y) ≤ C) (k₂ : b * (1 + y) ≤ C) (C0 : 0 < C) (hS : H.Smooth b)
    (hP : H.Splits cc) (hJ : H.Hinted J ch) (hG : ∀ A, H.Good A → Entries (H.V A) H.far x e ∧ Marks (H.V A) c)
    (hN : Mark.Nodes c I z u err) (hz : ∀ j ∈ I, 0 ≤ z j ∧ z j ≤ 1) (κ : Fin n → Bool) :
    ∑ θ, (H.part false true κ θ + H.part false false κ θ) ≤ C * (∑ θ, (H.part true true κ θ + H.part true false κ θ) +
      (H.signed J I z u b cc (ch * b ^ n) y κ / C + H.fixed I u err x e y)) := by
  have hE := fun A hA => (hG A hA).1
  have bad0 := bad_nonneg (H := H)
  have lost0 := lost_nonneg (H := H)
  have e0 := err_nonneg hN
  have tot0 : 0 ≤ ∑ j ∈ I, |u j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have n₁ := Finset.sum_le_sum fun θ (_ : θ ∈ Finset.univ) => never_le F hy he hE hS κ θ
  have a₁ := Finset.sum_le_sum fun θ (_ : θ ∈ Finset.univ) => real_le F hP κ θ
  have a₃ := Finset.sum_le_sum fun θ (_ : θ ∈ Finset.univ) => gadget_le F hy he hE hP κ θ
  have a₂ := marks_le F hb hS hJ (fun A hA => (hG A hA).2) hN hz κ
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at n₁ a₁ a₃
  have h := join_le (η := H.η₁) (w := (1 + 1 / y) * x ^ 2 + H.lost) (t := (∑ j ∈ I, |u j|) * H.bad + err)
    (s₀ := H.sumS false κ) (s₁ := H.sumS true κ) (d := H.sumN κ) (a := H.sumA J I z u κ)
    (rn := ∑ θ, H.part false false κ θ) (ra := ∑ θ, H.part false true κ θ) (ga := ∑ θ, H.part true true κ θ)
    (gn := ∑ θ, H.part true false κ θ) (show (1 : ℝ) ≤ b from hb) (show (1 : ℝ) ≤ cc from hcc) hK hy k₁ k₂
    (ratio_nonneg F) (Nat.cast_nonneg n) bad0 he (by positivity) (by positivity)
    (Finset.sum_nonneg fun θ _ => good_nonneg) (Finset.sum_nonneg fun θ _ => good_nonneg)
    (n₁.trans_eq (by simp only [sumN, Finset.sum_sub_distrib]; ring)) a₁ a₂ (a₃.trans_eq (by simp only [sumS]; ring))
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, mul_add C _ (_ + _), mul_add C (_ / _), mul_div_cancel₀ _ C0.ne',
    ← add_assoc]
  exact h
variable (ρ : PMF (Fin n → Bool))
theorem mean_sumS (s : Bool) : ∑ κ, (ρ κ).toReal * H.sumS s κ =
    ∑ θ, ∑ θ', H.gap H.PP fun A D => Ex ρ fun κ => H.testS A s θ θ' κ D := by
  simp only [sumS, gapS, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun θ _ => Finset.sum_comm.trans (Finset.sum_congr rfl fun θ' _ => ?_)
  exact (gap_mean ρ _ fun κ A D => Ex_le_const _ fun _ => Ex_le_const _ fun _ => W_upon_le F _ _ _ _).symm
theorem mean_sumN : ∑ κ, (ρ κ).toReal * H.sumN κ =
    ∑ θ, (H.gap (fun A => (H.S A).PR) (fun A D => Ex ρ fun κ => H.testN A false θ κ D) -
      H.gap (fun A => (H.S A).PR) fun A D => Ex ρ fun κ => H.testN A true θ κ D) := by
  simp only [sumN, gapN, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun θ _ => ?_
  rw [gap_mean ρ _ (T := fun κ A D => H.testN A false θ κ D) fun κ A D => W_upon_le F _ _ _ _,
    gap_mean ρ _ (T := fun κ A D => H.testN A true θ κ D) fun κ A D => W_upon_le F _ _ _ _, ← Finset.sum_sub_distrib]
  simp only [mul_sub]
theorem mean_sumA : ∑ κ, (ρ κ).toReal * H.sumA J I z u κ =
    ∑ j ∈ I, u j * ((Ex H.ν fun A => Ex ρ fun κ => H.testA A (z j) κ (J true A)).toReal -
      (Ex H.ν fun A => Ex ρ fun κ => H.testA A (z j) κ (J false A)).toReal) := by
  simp only [sumA, mean, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have t1 : ∀ s κ A, H.testA A (z j) κ (J s A) ≤ 1 := fun s κ A => Ex_le_const _ (H.marked_le_one F A _ κ)
  rw [Ex_swap_toReal _ ρ (t1 true), Ex_swap_toReal _ ρ (t1 false), ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun κ _ => by ring
omit [Fintype U] [Nonempty U] [Nonempty Y] [Fintype Cn] [Nonempty Cn] [Fintype Dm] [Inhabited X] [Inhabited Gf] F in
theorem mean_split {p s₁ s₀ a d : (Fin n → Bool) → ℝ} {α β γ δ B : ℝ} (hp : ∑ κ, p κ = 1) :
    ∑ κ, p κ * ((α * s₁ κ - β * s₀ κ - γ * a κ + δ * d κ) / C + B) = α / C * ∑ κ, p κ * s₁ κ -
      β / C * ∑ κ, p κ * s₀ κ - γ / C * ∑ κ, p κ * a κ + δ / C * ∑ κ, p κ * d κ + B := by
  have h : ∀ κ, p κ * ((α * s₁ κ - β * s₀ κ - γ * a κ + δ * d κ) / C + B) = α / C * (p κ * s₁ κ) -
      β / C * (p κ * s₀ κ) - γ / C * (p κ * a κ) + δ / C * (p κ * d κ) + B * p κ := fun κ => by ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hp, mul_one]
end Hop
end Rime.Lemmas.OneRound.Tok
