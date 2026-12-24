import Sylvanite.Proof.Math.Quantum.Hybrid
import Sylvanite.Proof.Math.Quantum.Dephase
import Sylvanite.Proof.Math.Quantum.Den
import Sylvanite.Spec.Lemmas.Math.Quantum.Swap
import Sylvanite.Proof.Math.Oracle.Eager
/-! The hybrid lemma with two kinds of deviation, both directions at once. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Quantum.Two
variable {B : Type} [Fintype B] {α X σ : Type} {RX : X → Type}

theorem wp_cmul (m : KProg B α) (a : ℝ≥0∞) (f : α → Vec B → ℝ≥0∞) (ψ) :
    wp m (fun x φ => a * f x φ) ψ = a * wp m f ψ := by
  induction m generalizing ψ with
  | pure x => rfl
  | query i k ih => simp only [wp, ih, Finset.mul_sum]
  | sample p k ih => simp only [wp, ih, ← ENNReal.tsum_mul_left, mul_left_comm]

theorem two_mul_le (x y : ℝ≥0∞) : 2 * x * y ≤ x ^ 2 + y ^ 2 := by
  rcases eq_or_ne x ∞ with rfl | hx; · simp
  rcases eq_or_ne y ∞ with rfl | hy; · simp
  lift x to NNReal using hx; lift y to NNReal using hy
  exact_mod_cast two_mul_le_add_sq x y

/-- One more step in the Cauchy-Schwarz inequality. -/
theorem cs_step {w n : ℕ} {e t : ℝ≥0∞} (h : w = 0 → e = 0) :
    rt e + rt (n * t) ≤ rt ((w + n : ℕ) * (e + t)) := by
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · simp [h rfl, rt]
  rw [← rt_of_sq (rt e + rt (n * t))]
  refine rt_mono ?_
  have h1 : 2 * rt e * rt (n * t) ≤ n * e + t := by
    have := two_mul_le (rt (n * e)) (rt t)
    rw [rt_sq, rt_sq, rt_mul] at this
    rw [rt_mul]
    exact le_of_eq_of_le (by ring) this
  have h2 : (1 : ℝ≥0∞) ≤ w := by exact_mod_cast hw
  calc _ = e + 2 * rt e * rt (n * t) + n * t := by rw [add_sq, rt_sq, rt_sq]
    _ ≤ e + (n * e + t) + n * t := by gcongr
    _ = (1 + n) * (e + t) := by ring
    _ ≤ _ := by push_cast; gcongr

theorem always_mono {m : KProg B α} {P P' : α → Vec B → Prop} {ψ} (h : Always m P ψ)
    (hP : ∀ a φ, P a φ → P' a φ) : Always m P' ψ := by
  induction m generalizing ψ with
  | pure x => exact hP _ _ h
  | query i k ih => exact fun j => ih j (h j)
  | sample p k ih => exact fun b hb => ih b (h b hb)

theorem rt_wp_le₂ {m : KProg B α} {f g e₁ e₂ : α → Vec B → ℝ≥0∞} {ψ}
    (h : Always m (fun a φ => rt (f a φ) ≤ rt (g a φ) + (rt (e₁ a φ) + rt (e₂ a φ))) ψ) :
    rt (wp m f ψ) ≤ rt (wp m g ψ) + (rt (wp m e₁ ψ) + rt (wp m e₂ ψ)) := by
  have h1 := rt_wp_le (m := m) (f := f) (g := fun a φ => (rt (g a φ) + rt (e₁ a φ)) ^ 2) (e := e₂)
    (always_mono h fun a φ h => by rwa [rt_of_sq, add_assoc])
  have h2 := rt_wp_le (m := m) (f := fun a φ => (rt (g a φ) + rt (e₁ a φ)) ^ 2) (g := g) (e := e₁)
    (always_mono h fun a φ _ => (rt_of_sq _).le)
  rw [← add_assoc]
  exact h1.trans (add_le_add h2 le_rfl)

theorem rt_Ex_le₂ (p : PMF α) {f g e₁ e₂ : α → ℝ≥0∞}
    (h : ∀ a ∈ p.support, rt (f a) ≤ rt (g a) + (rt (e₁ a) + rt (e₂ a))) :
    rt (Ex p f) ≤ rt (Ex p g) + (rt (Ex p e₁) + rt (Ex p e₂)) := by
  have h1 := rt_Ex_le p (f := f) (g := fun a => (rt (g a) + rt (e₁ a)) ^ 2) (e := e₂)
    fun a ha => by rw [rt_of_sq, add_assoc]; exact h a ha
  have h2 := rt_Ex_le p (f := fun a => (rt (g a) + rt (e₁ a)) ^ 2) (g := g) (e := e₁)
    fun a _ => (rt_of_sq _).le
  rw [← add_assoc]
  exact h1.trans (add_le_add h2 le_rfl)

theorem hybrid {h h' : ∀ x, σ → KProg B (RX x × σ)} (hh : ∀ x s, Sub (h x s))
    (Inv : σ → Prop) (w₁ w₂ : X → ℕ) (e₁ e₂ : X → σ → Vec B → ℝ≥0∞)
    (he₁ : ∀ x s ψ, w₁ x = 0 → e₁ x s ψ = 0) (he₂ : ∀ x s ψ, w₂ x = 0 → e₂ x s ψ = 0)
    (inv : ∀ x s ψ, Inv s → Always (h' x s) (fun o _ => Inv o.2) ψ)
    (dev : ∀ x s ψ, Inv s → Dev (h x s) (h' x s) ψ (rt (e₁ x s ψ) + rt (e₂ x s ψ)) ∧
      Dev (h' x s) (h x s) ψ (rt (e₁ x s ψ) + rt (e₂ x s ψ)))
    {c : Comp X RX α} {n₁ n₂ : ℕ} (h₁ : c.Cost w₁ n₁) (h₂ : c.Cost w₂ n₂)
    {f : α × σ → Vec B → ℝ≥0∞} (hf : ∀ a, Eff (f a)) {s} (h0 : Inv s) (ψ) :
    rt (wp (c.sim h s) f ψ) ≤ rt (wp (c.sim h' s) f ψ) +
      (rt (n₁ * tot h' e₁ c s ψ) + rt (n₂ * tot h' e₂ c s ψ)) ∧
    rt (wp (c.sim h' s) f ψ) ≤ rt (wp (c.sim h s) f ψ) +
      (rt (n₁ * tot h' e₁ c s ψ) + rt (n₂ * tot h' e₂ c s ψ)) := by
  induction c generalizing n₁ n₂ s ψ with
  | pure a => exact ⟨le_self_add, le_self_add⟩
  | sample p k ih =>
    have e : ∀ (n : ℕ) e, n * tot h' e (.sample p k) s ψ = Ex p fun b => n * tot h' e (k b) s ψ :=
      fun n e => by simp only [tot, Ex, ← ENNReal.tsum_mul_left, mul_left_comm]
    rw [e, e]
    exact ⟨rt_Ex_le₂ p fun b _ => (ih b (h₁.of_sample b) (h₂.of_sample b) h0 ψ).1,
      rt_Ex_le₂ p fun b _ => (ih b (h₁.of_sample b) (h₂.of_sample b) h0 ψ).2⟩
  | query x k ih =>
    cases h₁ with | query _ _ m₁ h₁ => ?_
    cases h₂ with | query _ _ m₂ h₂ => ?_
    have b : ∀ g : ∀ x, σ → KProg B (RX x × σ), wp ((Comp.query x k).sim g s) f ψ =
        wp (g x s) (fun o φ => wp ((k o.1).sim g o.2) f φ) ψ := fun g => wp_bind ..
    have hE : ∀ o : RX x × σ, Eff (wp ((k o.1).sim h o.2) f) := fun o => .wp (.sim hh _ _) hf
    have i := always_mono (inv x s ψ h0) fun o φ ho => ih o.1 (h₁ _) (h₂ _) ho φ
    have a₁ := rt_wp_le₂ (always_mono i fun _ _ => And.left)
    have a₂ := rt_wp_le₂ (always_mono i fun _ _ => And.right)
    simp only [wp_cmul] at a₁ a₂
    have c₁ := cs_step (n := m₁) (t := wp (h' x s) (fun o φ => tot h' e₁ (k o.1) o.2 φ) ψ) (he₁ x s ψ)
    have c₂ := cs_step (n := m₂) (t := wp (h' x s) (fun o φ => tot h' e₂ (k o.1) o.2 φ) ψ) (he₂ x s ψ)
    have c := add_le_add c₁ c₂
    rw [b, b, tot, tot]
    refine ⟨((dev x s ψ h0).1 _ hE).trans ?_, a₂.trans ?_⟩
    · refine (add_le_add a₁ le_rfl).trans ?_
      rw [add_assoc]
      exact add_le_add le_rfl (le_of_eq_of_le (by ring) c)
    · refine (add_le_add ((dev x s ψ h0).2 _ hE) le_rfl).trans ?_
      rw [add_assoc]
      exact add_le_add le_rfl (le_of_eq_of_le (by ring) c)

/-- Programs that agree outside `p` deviate by twice the amplitude on `p`. -/
theorem dev_split {m m' : KProg B α} (hm : Sub m) (hm' : Sub m') (p : B → Prop) (ψ : Vec B)
    (h : ∀ f : α → Vec B → ℝ≥0∞, (∀ a, Eff (f a)) →
      wp m f (proj (fun b => ¬ p b) ψ) = wp m' f (proj (fun b => ¬ p b) ψ)) :
    Dev m m' ψ (rt (4 * nsq (proj p ψ))) := by
  intro f hf
  have e : ψ = proj (fun b => ¬ p b) ψ + proj p ψ := by
    funext b; by_cases hb : p b <;> simp [proj, hb]
  have e' : proj (fun b => ¬ p b) ψ = ψ + -proj p ψ := by
    funext b; by_cases hb : p b <;> simp [proj, hb]
  have n : nsq (-proj p ψ) = nsq (proj p ψ) := by simp [nsq]
  have h1 := (Eff.wp hm hf).lip (proj (fun b => ¬ p b) ψ) (proj p ψ)
  have h2 := (Eff.wp hm' hf).lip ψ (-proj p ψ)
  rw [← e, h f hf] at h1
  rw [← e', n] at h2
  rw [rt_mul, show (4 : ℝ≥0∞) = 2 ^ 2 by norm_num, rt_of_sq, two_mul, ← add_assoc]
  exact h1.trans (add_le_add h2 le_rfl)

end Sylvanite.Quantum.Two
