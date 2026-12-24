import Block.Signer.Proof.Late.Base
import Moulin.IdealSigner.Proof.Released.Defer
import Block.Signer.Proof.Numbers.Premises
import Block.Signer.Proof.Numbers.Points
import Block.Signer.Proof.Chain.Blur
/-! # The commitment is nearly uniform, its points are rare, and tables in two layers -/
noncomputable section
set_option linter.unusedSectionVars false
namespace BlockSigner.Late
open Moulin Moulin.IdealSigner
open Common Classical Function
open Common.Hop (fixed_bind fixed_map fixed_pure)
open Moulin.Proof.Chain (swapped)
open Chain (ePoint)
open Moulin.Proof.Chain.Dither
open scoped ENNReal
attribute [local irreducible] ranked moved firstPassing

variable [S : Setting]
theorem image_mass {s₁ s₂ f₁ f₂ : ℝ} {A : Mat} (G : Smoothing.Good (f₁ ^ 2) (f₂ ^ 2) A) (p₁ : 0 < f₁) (p₂ : 0 < f₂) (l₁ : f₁ ≤ s₁) (l₂ : f₂ ≤ s₂)
    (μ) (ψ : Vec 6 Fq → ℝ≥0∞) :
    mean (Shared.Gauss.Numbers.gaussAt s₁ s₂ μ) (fun z => ψ (image A z)) ≤ .ofReal swapped * mean (unif _) ψ := by
  obtain ⟨c, h⟩ := gaussAt_normal (p₁.trans_le l₁) (p₂.trans_le l₂) μ
  have near (w) := total_near G p₁ p₂ l₁ l₂ μ w
  have p := sub_pos.2 small.2
  have low : .ofReal (1 - 1 / 2 ^ 240) ≤ ∑' y, normal s₁ s₂ μ y := calc
    _ = ∑' w, unif (Vec 6 Fq) w * .ofReal (1 - 1 / 2 ^ 240) := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    _ ≤ ∑' w, Proof.Chain.Dither.total _ _ A μ w := ENNReal.tsum_le_tsum fun w => by
      rw [unif_w, ← one_mul (Proof.Chain.Dither.total ..), ← ENNReal.inv_mul_cancel count_ne_zero count_ne_top, mul_assoc]
      exact mul_le_mul_right (near w).1 _
    _ = _ := (tsum_fibres (image A) _).symm
  have hc : c ≤ (ENNReal.ofReal (1 - 1 / 2 ^ 240))⁻¹ := by
    rw [ENNReal.le_inv_iff_mul_le, ← Shared.Gauss.Numbers.total_of_prop h]; exact mul_le_mul_right low _
  rw [mean, mean, tsum_fibres (image A), ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun w => ?_
  have e : ∑' y, (if image A y = w then Shared.Gauss.Numbers.gaussAt s₁ s₂ μ y * ψ (image A y) else 0) =
      c * Proof.Chain.Dither.total s₁ s₂ A μ w * ψ w := by
    rw [Proof.Chain.Dither.total, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun y => ?_
    by_cases e : image A y = w
    · simp only [e, if_true, h]
    · simp only [e, if_false, mul_zero, zero_mul]
  refine le_trans (le_of_eq (Eq.trans (by convert rfl) e)) ?_
  rw [← mul_assoc, unif_w]
  refine mul_le_mul_left ?_ _
  rw [swapped, ENNReal.ofReal_div_of_pos p, ENNReal.div_eq_inv_mul, mul_assoc]
  refine mul_le_mul' hc ?_
  rw [mul_comm, ← one_mul (Proof.Chain.Dither.total ..), ← ENNReal.inv_mul_cancel count_ne_zero count_ne_top, mul_assoc]
  exact mul_le_mul_right (near w).2 _
theorem around_le {A : Mat} (G : Chain.Good A) (τ : Attempt) {k : Params} (hk : k ∈ S.D.sets) (t : Vec 6 Fq) (ψ : Vec 6 Fq → ℝ≥0∞) :
    mean (around k τ) (fun z => ψ (image A z - t)) ≤ .ofReal swapped * mean (unif _) ψ := by
  have e : mean (unif (Vec 6 Fq)) ψ = mean (unif _) fun w => ψ (w - t) := (mean_unif_equiv (Equiv.subRight t) ψ).symm
  obtain ⟨a, b⟩ := Chain.fits (fitted hk)
  rw [e]
  exact image_mass G.1 a.floor_pos b.floor_pos a.le_width b.le_width
    (fun i => (q * (k.lift₁ * τ.x.1 i + (-(k.lift₁ * τ.a.1 i)).val) + τ.e.1 i : ℤ) / Moulin.P,
      fun i => (q * (k.lift₂ * τ.x.2 i + (-(k.lift₂ * τ.a.2 i)).val) + τ.e.2 i : ℤ) / Moulin.P) fun w => ψ (w - t)
/-- Step 1 of the pick at an opening. -/
abbrev spots (f : Bytes) (A : Mat) (w : Vec 6 Fq) (rest pub) := moved S.D S.R f A (rounded w rest pub)
theorem point_rare (f) (A : Mat) (mu rest pub y) :
    mean (unif (Vec 6 Fq)) (fun w => ind (∃ j, point (spots f A w rest pub) mu j = y)) ≤ .ofReal ePoint := by
  rw [mean_ind]; simp only [← point_eq]; exact cells _ A mu rest pub y
theorem points_rare (f) (A : Mat) (mu rest pub) (T : Table) (n : ℕ) (few : {x | T x ≠ none}.encard ≤ n) :
    mean (unif (Vec 6 Fq)) (fun w => ind (∃ j, T (point (spots f A w rest pub) mu j) ≠ none)) ≤ n * .ofReal ePoint := by
  have fin := Set.finite_of_encard_le_coe few
  refine (mean_ind_mono _ (E' := fun w => ∃ y ∈ fin.toFinset, ∃ j, point (spots f A w rest pub) mu j = y)
    fun w _ ⟨j, h⟩ => ⟨_, fin.mem_toFinset.2 h, j, rfl⟩).trans ((mean_ind_exists_le ..).trans ?_)
  refine (Finset.sum_le_card_nsmul _ _ _ fun y _ => point_rare f A mu rest pub y).trans ?_
  rw [nsmul_eq_mul]
  refine mul_le_mul_left ?_ _
  rw [fin.encard_eq_coe_toFinset_card] at few; exact_mod_cast few
theorem points_inj {A : Mat} (G : Chain.Good A) {f w} (h : ¬ Repeats S.D (moved S.D S.R f A w)) (mu) :
    Injective (point (moved S.D S.R f A w) mu) := fun j j' e => by
  have := G.2 (Encodable.encode f) w (by rwa [refuses_eq])
  simp only [Chain.Steer.high, fileOf_encode] at this
  exact this (w1Encode_injective (List.append_cancel_left e))
omit S in
theorem point_ne (p mu j) (o : Out) : point p mu j ≠ take 48 o := fun e => by
  have := congrArg List.length e
  rw [point, List.length_append, w1Encode_form, bitPack_length, take, List.length_take] at this
  omega
/-- The table after an opening. -/
def written (T : Table) (p : Fin 8192 → Digits) (mu : Bytes) (o : Fin 16 → Out) : Table :=
  if Repeats S.D p then T else T.write (point p mu) o
omit S
theorem write_at {T : Table} {x : Fin 16 → Bytes} (inj : Injective x) (o j) : T.write x o (x j) = some (o j) :=
  writes_at o inj _ (List.mem_finRange j) T
theorem write_off {T : Table} {x : Fin 16 → Bytes} {y} (h : ∀ j, x j ≠ y) (o) : T.write x o y = T y :=
  writes_off o _ (fun j _ => h j) T

/-! ## Code on fixed oracles -/
section
variable {Z α : Type} {V : Z → Type} {g : (z : Z) → V z}
theorem fixed_sample (p : PMF α) : fixed g (sample p : Prog Z V α) = p := PMF.bind_pure p
theorem fixed_each {n : ℕ} (f : Fin n → Prog Z V α) (v : Fin n → α) (h : ∀ i, fixed g (f i) = PMF.pure (v i)) :
    fixed g (each n f) = PMF.pure v := by
  induction n with
  | zero => exact congrArg PMF.pure (Subsingleton.elim _ _)
  | succ n ih =>
    rw [each_succ, fixed_bind, h, PMF.pure_bind, fixed_bind, ih _ (fun i => v i.succ) fun i => h _, PMF.pure_bind, fixed_pure]
    exact congrArg _ (Fin.cons_self_tail v)
/-- The challenges of 16 values of the hash, and the pick among them. -/
def balls (H : Bytes → Out) (o : Fin 16 → Out) (l : Fin 16) : Poly := sampleInBall (H (take 48 (o l)))
def picked (D : KeySet) (H : Bytes → Out) (p : Fin 8192 → Digits) (o : Fin 16 → Out) : Option Pick :=
  if Repeats D p then none else (firstPassing (balls H o)).map fun l => ⟨ranked p l, take 48 (o l), balls H o l⟩
variable {h : Bytes → Prog Z V Out} {H : Bytes → Out} (e : ∀ x, fixed g (h x) = .pure (H x))
include e
theorem fixed_mu' (k m) : fixed g (digest h k m) = .pure (muAt H k m) := (fixed_digest e k m).trans (fixed_mu ..)
theorem fixed_ball (o : Fin 16 → Out) : fixed g (each 16 fun l => sampleInBall <$> h (take 48 (o l))) = .pure (balls H o) :=
  fixed_each _ _ fun l => by rw [fixed_map, e, PMF.pure_map]; rfl
theorem fixed_pick (D p mu) : fixed g (pick D p h mu) = .pure (picked D H p fun j => H (point p mu j)) := by
  unfold pick picked; split_ifs
  · rfl
  · rw [fixed_bind, fixed_each _ (fun j => take 48 (H (point p mu j))) fun j => by rw [fixed_map, e, PMF.pure_map],
      PMF.pure_bind, fixed_bind, fixed_ball e, PMF.pure_bind, fixed_pure]
end
/-- The oracles with a table laid over the hash. -/
def laid (g : Fixed) (T : Table) : Fixed | .inl x => seenH g T x | .inr z => g (.inr z)
theorem laid_none (g : Fixed) : laid g (fun _ => none) = g := by funext z; cases z <;> rfl
end BlockSigner.Late
