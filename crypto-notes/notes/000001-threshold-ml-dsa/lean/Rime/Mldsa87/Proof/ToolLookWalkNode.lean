import Quantum.Proof.RangeDepthCountBase
import Quantum.Proof.RangeDepthRotBase
import Quantum.Proof.RangeDepthWalkNode
import Rime.Mldsa87.Proof.ToolLookPlan
noncomputable section
set_option linter.unusedSectionVars false
namespace Quantum.Deep.Looks
open Classical Common Matrix Finset
variable {B C Y U A O : Type} [Fintype B] [Fintype C] [Fintype Y] [Fintype U] [Fintype A] [Fintype O]

def owed (a : C → Y → A) (L : Finset C) (β G r : ℝ) (ψ : Real B C Y U A → ℂ) (ω : Ideal B C Y U → ℂ) : ℝ :=
  √(weight a L β ψ ω) + G * (√3 * len ω + 4 * len ψ) + r * len ω
variable {a : C → Y → A} {L : Finset C} {β β' G G' r r' : ℝ} {ψ : Real B C Y U A → ℂ} {ω : Ideal B C Y U → ℂ}
theorem weight_nonneg (h : 0 ≤ β) : 0 ≤ weight a L β ψ ω := by unfold weight; positivity
theorem weight_mono (h : β ≤ β') : weight a L β ψ ω ≤ weight a L β' ψ ω := by
  unfold weight; have := mul_le_mul_of_nonneg_right h (sq_nonneg (len ψ)); linarith
theorem owed_nonneg (hG : 0 ≤ G) (hr : 0 ≤ r) : 0 ≤ owed a L β G r ψ ω := by
  have := Rot.len_nonneg ω; have := Rot.len_nonneg ψ; unfold owed; positivity
theorem owed_mono (hβ : β ≤ β') (hr : r ≤ r') : owed a L β G r ψ ω ≤ owed a L β' G r' ψ ω := by
  have h1 := Real.sqrt_le_sqrt (weight_mono (a := a) (L := L) (ψ := ψ) (ω := ω) hβ)
  have h2 := mul_le_mul_of_nonneg_right hr (Rot.len_nonneg ω)
  unfold owed; linarith
theorem leaf_near [Nonempty U] (ha : Addr a) {m : ℕ} (hω : Thin m ω) (hβ : 0 ≤ β) (hG : 0 ≤ G) (hr : 0 ≤ r) :
    len ψ ≤ len ω + owed a L β G r ψ ω ∧ len ω ≤ len ψ + owed a L β G r ψ ω := by
  have i := iotaNorm B C Y U A a ω ha fun j hj => (hω j hj).1
  have h1 := Rot.len_add (iota a *ᵥ ω) (ψ - iota a *ᵥ ω)
  have h2 := Rot.len_add ψ (-(ψ - iota a *ᵥ ω))
  rw [add_sub_cancel] at h1
  rw [Rot.len_neg, neg_sub, add_sub_cancel] at h2
  have e : len (ψ - iota a *ᵥ ω) ≤ √(weight a L β ψ ω) := Real.le_sqrt_of_sq_le (by
    unfold weight; nlinarith [sq_nonneg (size (One L) ψ), sq_nonneg (size (Both L) ψ), mul_nonneg hβ (sq_nonneg (len ψ))])
  have := Rot.len_nonneg ω; have := Rot.len_nonneg ψ
  have : 0 ≤ G * (√3 * len ω + 4 * len ψ) + r * len ω := by positivity
  unfold owed
  exact ⟨by linarith, by linarith⟩
theorem root_mul {c X : ℝ} (hc : 0 ≤ c) (hX : 0 ≤ X) {f : O → ℝ} (h : ∑ o, f o ^ 2 ≤ X ^ 2) : √(∑ o, (c * f o) ^ 2) ≤ c * X := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  simp only [mul_pow, ← mul_sum]
  exact mul_le_mul_of_nonneg_left h (sq_nonneg _)
theorem owed_sum {ψ' : O → Real B C Y U A → ℂ} {ω' : O → Ideal B C Y U → ℂ} {W p l : ℝ} (hβ : 0 ≤ β) (hG : 0 ≤ G) (hr : 0 ≤ r)
    (hp0 : 0 ≤ p) (hl0 : 0 ≤ l) (hw : √(∑ o, weight a L β (ψ' o) (ω' o)) ≤ W) (hp : ∑ o, len (ψ' o) ^ 2 ≤ p ^ 2)
    (hl : ∑ o, len (ω' o) ^ 2 ≤ l ^ 2) :
    √(∑ o, owed a L β G r (ψ' o) (ω' o) ^ 2) ≤ W + G * (√3 * l + 4 * p) + r * l := by
  have e (o : O) : owed a L β G r (ψ' o) (ω' o) =
      √(weight a L β (ψ' o) (ω' o)) + (G * √3 + r) * len (ω' o) + 4 * G * len (ψ' o) := by unfold owed; ring
  have h1 := sqrt_sum_add_sq_le univ (fun o => √(weight a L β (ψ' o) (ω' o)) + (G * √3 + r) * len (ω' o))
    fun o => 4 * G * len (ψ' o)
  have h2 := sqrt_sum_add_sq_le univ (fun o => √(weight a L β (ψ' o) (ω' o))) fun o => (G * √3 + r) * len (ω' o)
  have h3 := root_mul (c := G * √3 + r) (by positivity) hl0 hl
  have h4 := root_mul (c := 4 * G) (by positivity) hp0 hp
  simp only [Real.sq_sqrt (weight_nonneg hβ)] at h2
  simp only [e]
  linarith
theorem outcomes_two (x y d d' : O → ℝ) {D D' : ℝ} (hy : ∀ o, 0 ≤ y o) (hd : ∀ o, 0 ≤ d o) (hd' : ∀ o, 0 ≤ d' o)
    (h : ∀ o, √(x o) ≤ √(y o) + d o + d' o) (h1 : √(∑ o, d o ^ 2) ≤ D) (h2 : √(∑ o, d' o ^ 2) ≤ D') :
    √(∑ o, x o) ≤ √(∑ o, y o) + D + D' := by
  simpa using Walk.outcomes x y d d' (fun _ => 0) (G := 0) (L := 0) hy hd hd' (fun _ => le_rfl) le_rfl le_rfl
    (fun o => by simpa using h o) h1 h2 (by simp)
theorem local_probe {x : C} (hx : x ∈ L) : Local (fun _ : B => L) (probe (Y := Y) (U := U) x) :=
  ⟨fun _ _ _ _ _ => rfl, fun r D D' b b' h => by unfold probe; rw [h x hx], fun D v => by
    cases h : D x with
    | none => simp [probe, h, Rot.len_sq, sum_nonneg]
    | some r =>
      rw [sum_eq_single r]
      · simp [probe, h]
      · intro r' _ hr; simp [probe, h, hr.symm, Rot.len_sq]
      · simp⟩
theorem quiet_step (hQ : Quiet) {κ : O → DB C (Y × U) → Matrix B B ℂ} (hκ : Local (fun _ => L) κ) (hβ : 0 ≤ β) (hG : 0 ≤ G)
    (hr : 0 ≤ r) (Ψ : Joint B C Y U A) {m : ℕ} (few : On (Few (fun _ => ∅) L m) (real L Ψ)) :
    (∀ o, On (Few (fun _ => ∅) L m) (real L (actF a (κ o) Ψ))) ∧
      √(∑ o, owed a L β G r (real L (actF a (κ o) Ψ)) (actI (κ o) *ᵥ ω) ^ 2) ≤ owed a L β G r (real L Ψ) ω := by
  obtain ⟨e, keep, -, nR, nI, w⟩ := hQ B C Y U A O a L κ hκ
  simp only [e]
  exact ⟨fun o => keep m o _ few, owed_sum hβ hG hr (Rot.len_nonneg _) (Rot.len_nonneg _)
    (Real.sqrt_le_sqrt (w β _ ω hβ)) (nR _) (nI ω)⟩
theorem call_step [Nonempty Y] [Nonempty U] (hQ : Quiet) (hT : Turn) (hE : Error) (hC : Clashes) (ha : Addr a) {x : C}
    (hx : x ∉ L) (hβ : 0 ≤ β) (hG : 0 ≤ G) (hr : 0 ≤ r) (Ψ : Joint B C Y U A) {m m₀ : ℕ} (hω : Thin m ω)
    (few : On (Few (fun _ => ∅) L m₀) (real L Ψ)) {b : ℝ} (hb : (12 * m₀ + 4 * #L) / Fintype.card Y ≤ b) :
    (∀ o, On (Few (fun _ => ∅) (insert x L) m₀) (real (insert x L) (actF a (probe x o) Ψ))) ∧
      √(∑ o, owed a (insert x L) β G r (real (insert x L) (actF a (probe x o) Ψ)) (actI (probe x o) *ᵥ openI x ω) ^ 2) ≤
        owed a L (β + b) G (r + (√(Fintype.card Y))⁻¹) (real L Ψ) ω := by
  obtain ⟨-, keep, -, nR, nI, w⟩ := hQ B C Y U A (Y × U) a (insert x L) (probe x) (local_probe (mem_insert_self x L))
  obtain ⟨-, lI, err⟩ := hE B C Y U x m ω hω
  obtain ⟨few', lR, cl⟩ := hC B C Y U A L x m₀ (real L Ψ) hx few
  replace err := err A a (real L Ψ) ha
  simp only [hT B C Y U A a L x _ Ψ hx]
  refine ⟨fun o => keep m₀ o _ few', ?_⟩
  generalize real L Ψ = ψ at *
  have p0 := Rot.len_nonneg ψ; have l0 := Rot.len_nonneg ω
  have pp := pow_le_pow_left₀ (Rot.len_nonneg _) lR 2
  have ll := pow_le_pow_left₀ (Rot.len_nonneg _) lI 2
  have b0 : 0 ≤ b := le_trans (by positivity) hb
  have key : √(weight a (insert x L) β (openR x ψ) (openI x ω)) ≤
      √(weight a L (β + b) ψ ω) + (√(Fintype.card Y))⁻¹ * len ω := by
    have w0 := Real.sq_sqrt (weight_nonneg (a := a) (L := L) (ψ := ψ) (ω := ω) (add_nonneg hβ b0))
    have e : len (ψ - iota a *ᵥ ω) ≤ √(weight a L (β + b) ψ ω) := Real.le_sqrt_of_sq_le (by
      unfold weight
      nlinarith [sq_nonneg (size (One L) ψ), sq_nonneg (size (Both L) ψ), mul_nonneg (add_nonneg hβ b0) (sq_nonneg (len ψ))])
    have t0 : 0 ≤ (√(Fintype.card Y : ℝ))⁻¹ * len ω := by positivity
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [div_eq_inv_mul] at err
    have h1 := mul_le_mul_of_nonneg_right hb (sq_nonneg (len ψ))
    have h2 := mul_le_mul_of_nonneg_left pp hβ
    have h3 := mul_le_mul_of_nonneg_right e t0
    generalize √(weight a L (β + b) ψ ω) = z at *
    generalize (√(Fintype.card Y : ℝ))⁻¹ * len ω = t at *
    unfold weight at w0 ⊢
    nlinarith
  refine (owed_sum hβ hG hr p0 l0 ((Real.sqrt_le_sqrt (w β _ _ hβ)).trans key) ((nR _).trans pp) ((nI _).trans ll)).trans ?_
  unfold owed; linarith
end Quantum.Deep.Looks
