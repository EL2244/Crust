import LowerBounds.Joint.Statement.Seeds
import LowerBounds.Joint.Proof.Young
import LowerBounds.Joint.Proof.Entropy

/-! # Helpers with free shared seeds

Given the common data and the transcript, three uses of Gibbs' inequality tie the entropies `h₁`, `h₂`, `h₁₂` of the shares to what
each side hides, to the Fourier norm of `J`, and to the letters that helpers send. -/

open Finset

set_option linter.unusedSectionVars false

namespace LowerBounds.Joint

open Real (logb logb_mul logb_div logb_pow logb_le_logb_of_le)

namespace Cast
variable {R₀ R₁ R₂ R₃ M : Type}

/-- The messages of the first coalition in the transcript are those that it would send. -/
def fits₁ (r₀ : R₀) (r₁ : R₁) : List (Cast R₀ R₁ R₂ R₃ M) → List M → Prop
  | [], [] => True
  | .first m :: P, x :: t => x = m r₀ r₁ t ∧ fits₁ r₀ r₁ P t
  | .second _ :: P, _ :: t => fits₁ r₀ r₁ P t
  | .helper _ :: P, _ :: t => fits₁ r₀ r₁ P t
  | _, _ => False

/-- The same for the second coalition. -/
def fits₂ (r₀ : R₀) (r₂ : R₂) : List (Cast R₀ R₁ R₂ R₃ M) → List M → Prop
  | [], [] => True
  | .first _ :: P, _ :: t => fits₂ r₀ r₂ P t
  | .second m :: P, x :: t => x = m r₀ r₂ t ∧ fits₂ r₀ r₂ P t
  | .helper _ :: P, _ :: t => fits₂ r₀ r₂ P t
  | _, _ => False

theorem fits_transcript (ω : R₀ × R₁ × R₂ × R₃) : ∀ P : List (Cast R₀ R₁ R₂ R₃ M),
    fits₁ ω.1 ω.2.1 P (transcript P ω) ∧ fits₂ ω.1 ω.2.2.1 P (transcript P ω)
  | [] => ⟨trivial, trivial⟩
  | .first _ :: P => ⟨⟨rfl, (fits_transcript ω P).1⟩, (fits_transcript ω P).2⟩
  | .second _ :: P => ⟨(fits_transcript ω P).1, rfl, (fits_transcript ω P).2⟩
  | .helper _ :: P => fits_transcript ω P

theorem few_fit [Fintype M] (r₀ : R₀) (r₁ : R₁) (r₂ : R₂) : ∀ P : List (Cast R₀ R₁ R₂ R₃ M),
    ∃ S : Finset (List M), (∀ t, fits₁ r₀ r₁ P t → fits₂ r₀ r₂ P t → t ∈ S) ∧ S.card ≤ Fintype.card M ^ helped P
  | [] => ⟨{[]}, fun t h _ => by cases t <;> simp_all [fits₁], by simp [helped]⟩
  | s :: P => by
    classical
    obtain ⟨S, h1, h2⟩ := few_fit r₀ r₁ r₂ P
    cases s with
    | first m => exact ⟨S.image fun t => m r₀ r₁ t :: t, fun t a b => by
        cases t with
        | nil => exact a.elim
        | cons x t => exact mem_image.2 ⟨t, h1 t a.2 b, by rw [a.1]⟩, card_image_le.trans h2⟩
    | second m => exact ⟨S.image fun t => m r₀ r₂ t :: t, fun t a b => by
        cases t with
        | nil => exact a.elim
        | cons x t => exact mem_image.2 ⟨t, h1 t a b.2, by rw [b.1]⟩, card_image_le.trans h2⟩
    | helper m => exact ⟨image₂ List.cons univ S, fun t a b => by
        cases t with
        | nil => exact a.elim
        | cons x t => exact mem_image₂_of_mem (mem_univ x) (h1 t a b), (card_image₂_le _ _ _).trans (by
          rw [helped, pow_succ', card_univ]; exact Nat.mul_le_mul_left _ h2)⟩
end Cast

section Mass
variable {Ω Z V : Type*} [Fintype Ω] {w : Ω → ℝ}

open Classical in
/-- The weight of the outcomes with `g = t`. -/
noncomputable def mass (w : Ω → ℝ) (g : Ω → Z) (t : Z) : ℝ := ∑ ω ∈ univ.filter (fun ω => g ω = t), w ω

theorem mass_pos (hw : ∀ ω, 0 < w ω) (g : Ω → Z) (ω : Ω) : 0 < mass w g (g ω) := by
  classical exact sum_pos (fun ω _ => hw ω) ⟨ω, by simp⟩

theorem mass_nonneg (hw : ∀ ω, 0 < w ω) (g : Ω → Z) (t : Z) : 0 ≤ mass w g t := sum_nonneg fun ω _ => (hw ω).le

theorem condEnt_eq (hw : ∀ ω, 0 < w ω) (g : Ω → Z) (f : Ω → V) : condEnt w g f =
    ∑ ω, w ω * (logb 2 (mass w g (g ω)) - logb 2 (mass w (fun ω => (g ω, f ω)) (g ω, f ω))) := by
  unfold condEnt
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun ω _ => ?_
  rw [← mul_neg, ← neg_sub, ← logb_div (mass_pos hw (fun ω => (g ω, f ω)) ω).ne' (mass_pos hw g ω).ne']
  simp only [mass]
  congr <;> exact funext fun _ => by rw [Prod.mk.injEq]

theorem sum_mass_le (hw : ∀ ω, 0 < w ω) (g : Ω → Z) (f : Ω → V) (t : Z) (S : Finset V) :
    ∑ v ∈ S, mass w (fun ω => (g ω, f ω)) (t, v) ≤ mass w g t := by
  classical
  simp only [mass, sum_filter, Prod.mk.injEq]
  rw [sum_comm]
  refine sum_le_sum fun ω _ => ?_
  by_cases c : g ω = t
  · simp only [c, true_and, if_true, sum_ite_eq]; split_ifs; exacts [le_rfl, (hw ω).le]
  · simp [c]
end Mass

section Shares
variable {Ω Z G : Type} [Fintype Ω] [AddCommGroup G] [Fintype G] {w : Ω → ℝ} {z : Ω → Z} {x₁ x₂ : Ω → G}

/-- A view that holds `z` and the first share leaves at most `h₁₂ - h₁`. -/
theorem side_le {T : Type} (hw : ∀ ω, 0 < w ω) (g : Ω → T) (φ : T → Z × G) (hφ : ∀ ω, φ (g ω) = (z ω, x₁ ω)) :
    condEnt w g (fun ω => x₁ ω + x₂ ω) ≤ condEnt w z (fun ω => (x₁ ω, x₂ ω)) - condEnt w z x₁ := by
  classical
  have e : ∀ t v, mass w (fun ω => ((z ω, x₁ ω), x₂ ω)) (t, v) = mass w (fun ω => (z ω, x₁ ω, x₂ ω)) (t.1, t.2, v) :=
    fun t v => by simp only [mass, Prod.ext_iff, and_assoc]
  refine (condEnt_le (fun ω => (hw ω).le) g _ (fun t v => mass w (fun ω => ((z ω, x₁ ω), x₂ ω)) (φ t, v - (φ t).2) /
    mass w (fun ω => (z ω, x₁ ω)) (φ t)) (fun _ _ => div_nonneg (mass_nonneg hw _ _) (mass_nonneg hw _ _)) (fun t S => ?_)
    fun ω => ?_).trans (le_of_eq ?_)
  · rw [← sum_div]
    refine div_le_one_of_le₀ ?_ (mass_nonneg hw _ _)
    rw [← sum_image (g := fun v => v - (φ t).2) (f := fun v => mass w (fun ω => ((z ω, x₁ ω), x₂ ω)) (φ t, v))
      fun _ _ _ _ h => sub_left_injective h]
    exact sum_mass_le hw _ _ _ _
  · simp only [hφ, add_sub_cancel_left]
    exact div_pos (mass_pos hw (fun ω => ((z ω, x₁ ω), x₂ ω)) ω) (mass_pos hw (fun ω => (z ω, x₁ ω)) ω)
  · rw [condEnt_eq hw, condEnt_eq hw, ← sum_sub_distrib]
    refine sum_congr rfl fun ω _ => ?_
    simp only [hφ, add_sub_cancel_left]
    rw [logb_div (mass_pos hw (fun ω => ((z ω, x₁ ω), x₂ ω)) ω).ne' (mass_pos hw (fun ω => (z ω, x₁ ω)) ω).ne', e]; ring

theorem joint_le (hw : ∀ ω, 0 < w ω) (h1 : ∑ ω, w ω = 1) (J : Finset G) (hJ : ∀ ω, x₁ ω + x₂ ω ∈ J) {a : ℝ} (ha : 1 ≤ a) :
    condEnt w z (fun ω => (x₁ ω, x₂ ω)) ≤ (1 + 1 / a) / 2 * (condEnt w z x₁ + condEnt w z x₂) +
      1 / a * logb 2 ((∑ χ : AddChar G ℂ, ‖∑ j ∈ J, χ j‖ ^ a) / Fintype.card G) := by
  classical
  obtain ⟨ω₀⟩ : Nonempty Ω := by by_contra c; rw [not_nonempty_iff] at c; simp at h1
  set S := (∑ χ : AddChar G ℂ, ‖∑ j ∈ J, χ j‖ ^ a) / Fintype.card G with hS
  have S0 : 0 < S := div_pos (sum_pos' (fun _ _ => by positivity) ⟨0, mem_univ _, Real.rpow_pos_of_pos (by
    simpa using ⟨_, hJ ω₀⟩) _⟩) (by exact_mod_cast Fintype.card_pos)
  have K0 := Real.rpow_pos_of_pos S0 (1 / a)
  let c : (Ω → G) → Z → G → ℝ := fun x t v => mass w (fun ω => (z ω, x ω)) (t, v) / mass w z t
  have c0 : ∀ x t v, 0 ≤ c x t v := fun x t v => div_nonneg (mass_nonneg hw _ _) (mass_nonneg hw _ _)
  have c1 : ∀ x t, ∑ v, c x t v ≤ 1 := fun x t => by
    rw [← sum_div]; exact div_le_one_of_le₀ (sum_mass_le hw _ _ _ _) (mass_nonneg hw _ _)
  have cp : ∀ x ω, 0 < c x (z ω) (x ω) := fun x ω => div_pos (mass_pos hw (fun ω => (z ω, x ω)) ω) (mass_pos hw z ω)
  have q0 : ∀ t (v : G × G), 0 ≤ if v.1 + v.2 ∈ J then c x₁ t v.1 ^ ((1 + 1 / a) / 2) * c x₂ t v.2 ^ ((1 + 1 / a) / 2) else 0 :=
    fun t v => by split_ifs; exacts [mul_nonneg (Real.rpow_nonneg (c0 ..) _) (Real.rpow_nonneg (c0 ..) _), le_rfl]
  refine (condEnt_le (fun ω => (hw ω).le) z _ (fun t v => (if v.1 + v.2 ∈ J then c x₁ t v.1 ^ ((1 + 1 / a) / 2) *
    c x₂ t v.2 ^ ((1 + 1 / a) / 2) else 0) / S ^ (1 / a)) (fun t v => div_nonneg (q0 t v) K0.le) (fun t T => ?_)
    fun ω => ?_).trans (le_of_eq ?_)
  · rw [← sum_div, div_le_one K0]
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ T) fun v _ _ => q0 t v).trans ?_
    rw [Fintype.sum_prod_type]
    exact young J (c0 x₁ t) (c0 x₂ t) (c1 x₁ t) (c1 x₂ t) ha
  · simp only [hJ ω, if_true]
    exact div_pos (mul_pos (Real.rpow_pos_of_pos (cp x₁ ω) _) (Real.rpow_pos_of_pos (cp x₂ ω) _)) K0
  · rw [condEnt_eq hw z x₁, condEnt_eq hw z x₂, ← sum_add_distrib, mul_sum,
      show 1 / a * logb 2 S = ∑ ω, w ω * (1 / a * logb 2 S) by rw [← sum_mul, h1, one_mul], ← sum_add_distrib]
    refine sum_congr rfl fun ω _ => ?_
    have p1 := Real.rpow_pos_of_pos (cp x₁ ω) ((1 + 1 / a) / 2)
    have p2 := Real.rpow_pos_of_pos (cp x₂ ω) ((1 + 1 / a) / 2)
    simp only [hJ ω, if_true]
    rw [logb_div (mul_pos p1 p2).ne' K0.ne', logb_mul p1.ne' p2.ne', Real.logb_rpow_eq_mul_logb_of_pos (cp x₁ ω),
      Real.logb_rpow_eq_mul_logb_of_pos (cp x₂ ω), Real.logb_rpow_eq_mul_logb_of_pos S0]
    simp only [c]
    rw [logb_div (mass_pos hw (fun ω => (z ω, x₁ ω)) ω).ne' (mass_pos hw z ω).ne',
      logb_div (mass_pos hw (fun ω => (z ω, x₂ ω)) ω).ne' (mass_pos hw z ω).ne']
    ring

/-- If the joint weights lie under products `p A₁ A₂` whose totals sum to at most `N`, the shares have at most `log₂ N` bits in
common given `z`. -/
theorem common_le (hw : ∀ ω, 0 < w ω) (h1 : ∑ ω, w ω = 1) (p : Z → ℝ) (A₁ A₂ : Z → G → ℝ) {N : ℝ} (N0 : 0 < N)
    (p0 : ∀ t, 0 < p t) (a1 : ∀ t v, 0 ≤ A₁ t v) (a2 : ∀ t v, 0 ≤ A₂ t v) (b1 : ∀ ω, 0 < A₁ (z ω) (x₁ ω))
    (b2 : ∀ ω, 0 < A₂ (z ω) (x₂ ω))
    (under : ∀ ω, mass w (fun ω => (z ω, x₁ ω, x₂ ω)) (z ω, x₁ ω, x₂ ω) ≤ p (z ω) * (A₁ (z ω) (x₁ ω) * A₂ (z ω) (x₂ ω)))
    (tot : ∀ S : Finset Z, ∑ t ∈ S, p t * ((∑ v, A₁ t v) * ∑ v, A₂ t v) ≤ N) :
    condEnt w z x₁ + condEnt w z x₂ ≤ condEnt w z (fun ω => (x₁ ω, x₂ ω)) + logb 2 N := by
  have one : ∀ (x : Ω → G) (A : Z → G → ℝ), (∀ t v, 0 ≤ A t v) → (∀ ω, 0 < A (z ω) (x ω)) →
      (∀ ω, 0 < ∑ v, A (z ω) v) ∧ condEnt w z x ≤ ∑ ω, w ω * -logb 2 (A (z ω) (x ω) / ∑ v, A (z ω) v) := fun x A a b => by
    have s : ∀ ω, 0 < ∑ v, A (z ω) v := fun ω => (b ω).trans_le (single_le_sum (fun v _ => a _ v) (mem_univ _))
    refine ⟨s, condEnt_le (fun ω => (hw ω).le) z x (fun t v => A t v / ∑ v, A t v)
      (fun t v => div_nonneg (a t v) (sum_nonneg fun v _ => a t v)) (fun t S => ?_) fun ω => div_pos (b ω) (s ω)⟩
    rw [← sum_div]
    exact div_le_one_of_le₀ (sum_le_sum_of_subset_of_nonneg (subset_univ S) fun v _ _ => a t v) (sum_nonneg fun v _ => a t v)
  obtain ⟨s1, e1⟩ := one x₁ A₁ a1 b1
  obtain ⟨s2, e2⟩ := one x₂ A₂ a2 b2
  have e0 := condEnt_le (fun ω => (hw ω).le) (fun _ => ()) z (fun _ t => p t * ((∑ v, A₁ t v) * ∑ v, A₂ t v) / N)
    (fun _ t => div_nonneg (mul_nonneg (p0 t).le (mul_nonneg (sum_nonneg fun v _ => a1 t v)
      (sum_nonneg fun v _ => a2 t v))) N0.le) (fun _ S => by rw [← sum_div, div_le_one N0]; exact tot S)
    fun ω => div_pos (mul_pos (p0 _) (mul_pos (s1 ω) (s2 ω))) N0
  have m1 : mass w (fun _ : Ω => ()) () = 1 := by simp [mass, h1]
  have m2 : ∀ ω, mass w (fun ω => ((), z ω)) ((), z ω) = mass w z (z ω) := fun ω => by
    unfold mass; congr; funext ω'; simp
  rw [condEnt_eq hw] at e0
  simp only [m1, m2, Real.logb_one, zero_sub] at e0
  rw [condEnt_eq hw z fun ω => (x₁ ω, x₂ ω)]
  have := sum_le_sum (s := univ) fun ω _ => show w ω * -logb 2 (A₁ (z ω) (x₁ ω) / ∑ v, A₁ (z ω) v) +
      w ω * -logb 2 (A₂ (z ω) (x₂ ω) / ∑ v, A₂ (z ω) v) ≤
      w ω * (logb 2 (mass w z (z ω)) - logb 2 (mass w (fun ω => (z ω, x₁ ω, x₂ ω)) (z ω, x₁ ω, x₂ ω))) +
      w ω * -logb 2 (mass w z (z ω)) - w ω * -logb 2 (p (z ω) * ((∑ v, A₁ (z ω) v) * ∑ v, A₂ (z ω) v) / N) +
      w ω * logb 2 N from by
    have u := logb_le_logb_of_le (b := 2) one_lt_two (mass_pos hw (fun ω => (z ω, x₁ ω, x₂ ω)) ω) (under ω)
    rw [logb_mul (p0 _).ne' (mul_pos (b1 ω) (b2 ω)).ne', logb_mul (b1 ω).ne' (b2 ω).ne'] at u
    rw [logb_div (b1 ω).ne' (s1 ω).ne', logb_div (b2 ω).ne' (s2 ω).ne',
      logb_div (mul_pos (p0 _) (mul_pos (s1 ω) (s2 ω))).ne' N0.ne', logb_mul (p0 _).ne' (mul_pos (s1 ω) (s2 ω)).ne',
      logb_mul (s1 ω).ne' (s2 ω).ne']
    nlinarith [mul_le_mul_of_nonneg_left u (hw ω).le]
  simp only [sum_add_distrib, sum_sub_distrib, ← sum_mul, h1, one_mul] at this
  linarith
end Shares

theorem claimSeededHelpers : ClaimSeededHelpers := by
  intro R₀ R₁ R₂ R₃ M G _ _ _ _ _ _ _ _ p₀ p₁ p₂ p₃ steps y₁ y₂ J l a q0 q1 q2 q3 s0 s1 s2 s3 hl ha w τ Y hJ
  classical
  have hw : ∀ ω, 0 < w ω := fun ω => mul_pos (q0 _) (mul_pos (q1 _) (mul_pos (q2 _) (q3 _)))
  have h1 : ∑ ω, w ω = 1 := by simp only [w, Fintype.sum_prod_type, ← mul_sum, s3, mul_one, s2, s1, s0]
  have M1 : (1 : ℝ) ≤ Fintype.card M := by exact_mod_cast Fintype.card_pos
  let z : R₀ × R₁ × R₂ × R₃ → R₀ × List M := fun ω => (ω.1, τ ω)
  let x₁ : R₀ × R₁ × R₂ × R₃ → G := fun ω => y₁ ω.1 ω.2.1 (τ ω)
  let x₂ : R₀ × R₁ × R₂ × R₃ → G := fun ω => y₂ ω.1 ω.2.2.1 (τ ω)
  let A₁ : R₀ × List M → G → ℝ := fun t v => ∑ r, if Cast.fits₁ t.1 r (steps t.1) t.2 ∧ y₁ t.1 r t.2 = v then p₁ r else 0
  let A₂ : R₀ × List M → G → ℝ := fun t v => ∑ r, if Cast.fits₂ t.1 r (steps t.1) t.2 ∧ y₂ t.1 r t.2 = v then p₂ r else 0
  have nn : ∀ {R : Type} {p : R → ℝ} (_ : ∀ x, 0 < p x) (c : Prop) [Decidable c] (r : R),
      0 ≤ if c then p r else 0 := fun h c _ r => by split_ifs; exacts [(h r).le, le_rfl]
  have i1 := side_le (z := z) (x₁ := x₁) (x₂ := x₂) hw (fun ω => (ω.1, ω.2.1, τ ω))
    (fun t => ((t.1, t.2.2), y₁ t.1 t.2.1 t.2.2)) fun _ => rfl
  have i2 := side_le (z := z) (x₁ := x₂) (x₂ := x₁) hw (fun ω => (ω.1, ω.2.2.1, τ ω))
    (fun t => ((t.1, t.2.2), y₂ t.1 t.2.1 t.2.2)) fun _ => rfl
  have sw : condEnt w z (fun ω => (x₂ ω, x₁ ω)) = condEnt w z fun ω => (x₁ ω, x₂ ω) := by
    simp only [condEnt_eq hw, mass, Prod.mk.injEq, and_comm (a := x₂ _ = _)]
  simp only [add_comm (x₂ _), sw] at i2
  have i3 := joint_le (z := z) (x₁ := x₁) (x₂ := x₂) hw h1 J hJ ha
  have i4 := common_le (z := z) (x₁ := x₁) (x₂ := x₂) hw h1 (fun t => p₀ t.1) A₁ A₂ (N := (Fintype.card M : ℝ) ^ l)
    (by positivity) (fun _ => q0 _) (fun t v => sum_nonneg fun r _ => nn q1 _ r) (fun t v => sum_nonneg fun r _ => nn q2 _ r)
    (fun ω => sum_pos' (fun r _ => nn q1 _ r) ⟨ω.2.1, mem_univ _, by
      rw [if_pos ⟨(Cast.fits_transcript ω _).1, rfl⟩]; exact q1 _⟩)
    (fun ω => sum_pos' (fun r _ => nn q2 _ r) ⟨ω.2.2.1, mem_univ _, by
      rw [if_pos ⟨(Cast.fits_transcript ω _).2, rfl⟩]; exact q2 _⟩)
    (fun ω => by
      have e : p₀ ω.1 * (A₁ (z ω) (x₁ ω) * A₂ (z ω) (x₂ ω)) = ∑ ν : R₀ × R₁ × R₂ × R₃, if ν.1 = ω.1 then p₀ ν.1 *
          ((if Cast.fits₁ ω.1 ν.2.1 (steps ω.1) (τ ω) ∧ y₁ ω.1 ν.2.1 (τ ω) = x₁ ω then p₁ ν.2.1 else 0) *
          ((if Cast.fits₂ ω.1 ν.2.2.1 (steps ω.1) (τ ω) ∧ y₂ ω.1 ν.2.2.1 (τ ω) = x₂ ω then p₂ ν.2.2.1 else 0) *
            p₃ ν.2.2.2)) else 0 := by
        rw [Fintype.sum_prod_type, sum_eq_single ω.1 (fun r _ h => by simp [h]) (by simp)]
        simp only [if_true, Fintype.sum_prod_type, ← mul_sum, s3, mul_one, ← sum_mul, A₁, A₂, z]
      rw [e, mass, sum_filter]
      refine sum_le_sum fun ν _ => ?_
      split_ifs with c c1 c2 c3 <;> try positivity
      all_goals first
        | exact le_rfl
        | exact mul_nonneg (q0 _).le (mul_nonneg (q1 _).le (mul_nonneg (q2 _).le (q3 _).le))
        | (exfalso
           simp only [z, x₁, x₂, Prod.mk.injEq] at c
           obtain ⟨⟨e0, e1⟩, e2, e3⟩ := c
           have f := Cast.fits_transcript ν (steps ν.1)
           rw [show Cast.transcript (steps ν.1) ν = τ ω from e1, e0] at f
           rw [e0, e1] at e2 e3
           tauto)
        | simp)
    fun S => by
      have e : ∀ t, (∑ v, A₁ t v) * ∑ v, A₂ t v = ∑ r₁, ∑ r₂, p₁ r₁ * p₂ r₂ *
          if Cast.fits₁ t.1 r₁ (steps t.1) t.2 ∧ Cast.fits₂ t.1 r₂ (steps t.1) t.2 then 1 else 0 := fun t => by
        simp only [A₁, A₂]
        rw [sum_comm, sum_comm (s := univ (α := G)), sum_mul_sum]
        refine sum_congr rfl fun r₁ _ => sum_congr rfl fun r₂ _ => ?_
        by_cases c1 : Cast.fits₁ t.1 r₁ (steps t.1) t.2 <;> by_cases c2 : Cast.fits₂ t.1 r₂ (steps t.1) t.2 <;> simp [c1, c2]
      rw [← sum_fiberwise (g := Prod.fst), show (Fintype.card M : ℝ) ^ l = ∑ r, p₀ r * (Fintype.card M : ℝ) ^ l by
        rw [← sum_mul, s0, one_mul]]
      refine sum_le_sum fun r₀ _ => ?_
      rw [sum_congr rfl (g := fun t => p₀ r₀ * ∑ r₁, ∑ r₂, p₁ r₁ * p₂ r₂ *
        if Cast.fits₁ r₀ r₁ (steps r₀) t.2 ∧ Cast.fits₂ r₀ r₂ (steps r₀) t.2 then 1 else 0) fun t ht => by
          rw [e, (mem_filter.1 ht).2], ← mul_sum, sum_comm]
      refine mul_le_mul_of_nonneg_left ?_ (q0 _).le
      rw [show (Fintype.card M : ℝ) ^ l = ∑ r, p₁ r * (Fintype.card M : ℝ) ^ l by rw [← sum_mul, s1, one_mul]]
      refine sum_le_sum fun r₁ _ => ?_
      rw [sum_comm, show (Fintype.card M : ℝ) ^ l = ∑ r, p₂ r * (Fintype.card M : ℝ) ^ l by
        rw [← sum_mul, s2, one_mul], mul_sum]
      refine sum_le_sum fun r₂ _ => ?_
      rw [← mul_sum, mul_assoc]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (q2 _).le) (q1 _).le
      obtain ⟨L, l1, l2⟩ := Cast.few_fit r₀ r₁ r₂ (steps r₀)
      rw [sum_boole]
      refine le_trans (Nat.cast_le.2 ((card_le_card_of_injOn (t := L) Prod.snd (fun t ht => ?_) fun t ht t' ht' e => ?_).trans
        l2)) (by push_cast; exact pow_le_pow_right₀ M1 (hl r₀))
      · exact l1 _ (mem_filter.1 ht).2.1 (mem_filter.1 ht).2.2
      · exact Prod.ext ((mem_filter.1 (mem_filter.1 ht).1).2.trans (mem_filter.1 (mem_filter.1 ht').1).2.symm) e
  rw [logb_pow] at i4
  have a0 : 0 < a := by linarith
  have i3' := mul_le_mul_of_nonneg_left i3 a0.le
  rw [mul_add, ← mul_assoc, ← mul_assoc, mul_one_div_cancel a0.ne', one_mul,
    show a * ((1 + 1 / a) / 2) = (a + 1) / 2 by field_simp] at i3'
  have := mul_le_mul_of_nonneg_left (add_le_add i1 i2) (show 0 ≤ (a - 1) / 2 by linarith)
  simp only [Y]
  linarith

theorem claimBoxCharacters : ClaimBoxCharacters := by
  intro H _ _ n J₀ a
  classical
  let T : (Fin n → AddChar H ℂ) → AddChar (Fin n → H) ℂ := fun ψ =>
    ⟨fun x => ∏ k, ψ k (x k), by simp, fun x y => by simp [AddChar.map_add_eq_mul, prod_mul_distrib]⟩
  have inj : Function.Injective T := fun ψ ψ' e => funext fun k => AddChar.ext _ _ fun h => by
    have f : ∀ φ : Fin n → AddChar H ℂ, T φ (Pi.single k h) = φ k h := fun φ => by
      show ∏ l, φ l (Pi.single (M := fun _ => H) k h l) = φ k h
      rw [prod_eq_single k (fun l _ c => by simp [c]) (by simp), Pi.single_eq_same]
    rw [← f ψ, e, f]
  have bij := (Fintype.bijective_iff_injective_and_card T).2 ⟨inj, by simp⟩
  rw [← bij.sum_comp fun χ => ‖∑ j ∈ Fintype.piFinset fun _ => J₀, χ j‖ ^ a, div_pow, Fintype.card_fun, Fintype.card_fin,
    Nat.cast_pow]
  congr 1
  rw [← Fin.prod_const, Fintype.prod_sum]
  refine sum_congr rfl fun ψ _ => ?_
  rw [show ∑ j ∈ Fintype.piFinset fun _ => J₀, T ψ j = ∏ k, ∑ j ∈ J₀, ψ k j from (prod_univ_sum _ _).symm, norm_prod,
    Real.finset_prod_rpow _ _ fun _ _ => norm_nonneg _]

end LowerBounds.Joint
