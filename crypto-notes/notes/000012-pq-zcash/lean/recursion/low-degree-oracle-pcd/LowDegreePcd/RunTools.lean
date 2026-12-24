import LowDegreePcd.ProgrammedPoints
import LowDegreePcd.InformationSets
/-! Spans of point sets, fresh digests, conditioning, first times and nonces. -/
open Finset Classical
noncomputable section
namespace LowDegreeOracle
variable {F Φ Y W Dig C Non : Type*} [Field F] [AddCommGroup Φ] [Module F Φ] [AddCommGroup Y] [Module F Y]

def spanPts (F) [Field F] [Module F Φ] (e : W → Φ) (X : Finset W) : Submodule F Φ := Submodule.span F (e '' X)
lemma mem_spanPts {e : W → Φ} {X : Finset W} {x} (h : x ∈ X) : e x ∈ spanPts F e X :=
  Submodule.subset_span ⟨x, h, rfl⟩

lemma P_fib {Ω : Type*} [Fintype Ω] (k : Ω → C) (A : Ω → Prop) :
    P A = ∑ r ∈ univ.image k, P (fun y => k y = r ∧ A y) := by
  simp only [P_eq_sum]
  rw [← sum_div, sum_comm]
  congr 1
  refine sum_congr rfl fun y _ => ?_
  rw [sum_eq_single (k y)]
  · simp
  · intro r _ h; simp [h.symm]
  · intro h; exact absurd (mem_image_of_mem k (mem_univ y)) h
lemma P_cond {Ω : Type*} [Fintype Ω] (k : Ω → C) (I : C → Prop) (B : C → Ω → Prop) (δ : ℝ)
    (h : ∀ r, I r → P (fun y => k y = r ∧ B r y) ≤ δ * P (fun y => k y = r)) :
    P (fun y => I (k y) ∧ B (k y) y) ≤ δ * P (fun y => I (k y)) := by
  rw [P_fib k, P_fib k (fun y => I (k y)), mul_sum]
  refine sum_le_sum fun r _ => ?_
  by_cases c : I r
  · convert h r c using 3
    · rename_i y; exact and_congr_right fun e => by rw [e]; simp [c]
    · funext y; exact propext ⟨fun a => a.1, fun a => ⟨a, a ▸ c⟩⟩
  · have e1 : (fun y => k y = r ∧ I (k y) ∧ B (k y) y) = fun _ => False := by
      funext y; exact propext ⟨fun a => c (a.1 ▸ a.2.1), False.elim⟩
    have e2 : (fun y => k y = r ∧ I (k y)) = fun _ => False := by
      funext y; exact propext ⟨fun a => c (a.1 ▸ a.2), False.elim⟩
    rw [e1, e2, P_false, mul_zero]
lemma P_true {Ω : Type*} [Fintype Ω] [Nonempty Ω] : P (fun _ : Ω => True) = 1 := by
  unfold P; rw [filter_true, card_univ, div_self]; exact_mod_cast Fintype.card_ne_zero

lemma first_time {A : ℕ → Prop} (h0 : ¬ A 0) {n} (h : A n) : ∃ j < n, A (j+1) ∧ ¬ A j := by
  induction n with
  | zero => exact absurd h h0
  | succ n ih =>
    by_cases c : A n
    · obtain ⟨j, hj, x⟩ := ih c; exact ⟨j, by omega, x⟩
    · exact ⟨n, by omega, h, c⟩
lemma time_uniq {A : ℕ → Prop} (m : ∀ i j, i ≤ j → A i → A j) {i j} (a : A (i+1) ∧ ¬ A i) (b : A (j+1) ∧ ¬ A j) :
    i = j := by
  by_contra c
  rcases lt_or_gt_of_ne c with l | l
  · exact b.2 (m _ _ l a.1)
  · exact a.2 (m _ _ l b.1)

lemma nonce_le {n} [Fintype Non] [Nonempty Non] (j : Fin n) (c : (Fin n → Non) → ℝ) (c0 : ∀ om, 0 ≤ c om)
    (inv : ∀ om v, c (Function.update om j v) = c om) (A : Non → Prop) (η : ℝ) (hA : P A ≤ η) :
    ∑ om, (if A (om j) then c om else 0) ≤ η * ∑ om, c om := by
  have pos : (0:ℝ) < Fintype.card Non := by exact_mod_cast Fintype.card_pos
  let σ : (Fin n → Non) × Non → (Fin n → Non) × Non := fun q => (Function.update q.1 j q.2, q.1 j)
  have iv : Function.Involutive σ := fun q => by simp [σ]
  have := Equiv.sum_comp iv.toPerm (fun q => if A q.2 then c q.1 else 0)
  simp only [Function.Involutive.coe_toPerm, σ, inv, Fintype.sum_prod_type, sum_const, card_univ,
    nsmul_eq_mul] at this
  rw [← mul_sum] at this
  refine le_of_mul_le_mul_left (this.le.trans ?_) pos
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun om _ => ?_
  unfold P at hA
  rw [div_le_iff₀ pos] at hA
  rw [← sum_filter, sum_const, nsmul_eq_mul, ← mul_assoc, mul_comm _ η]
  exact mul_le_mul_of_nonneg_right hA (c0 om)

section
variable [Module.Finite F Φ] [Fintype W]
lemma cover (e : W → Φ) (he : LinearIndependent F e) (w : ℕ) (U : Submodule F Φ) :
    ∃ B : Finset W, B.card ≤ (w+1) * Module.finrank F U ∧ ∀ (Q X : Finset W) p, Disjoint Q B → p ∉ B →
      X.card ≤ w → p ∉ Q → p ∉ X → e p ∉ U ⊔ spanPts F e (Q ∪ X) := by
  let _ : LinearOrder W := LinearOrder.lift' (Fintype.equivFin W) (Equiv.injective _)
  obtain ⟨B, b1, b2⟩ := RankRule.information_set e he U w
  refine ⟨B, b1, fun Q X p q1 q2 q3 q4 q5 m => ?_⟩
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.1 m
  obtain ⟨l, hl, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination F).1 hv
  have z : ∀ x, x ∉ Q → x ∉ X → l x = 0 := fun x a b =>
    (Finsupp.mem_supported' F l).1 hl x (by simp [a, b])
  have := b2 (insert p Q) X (by simpa [q2] using q1) q3 (fun x => (Finsupp.single p (1:F) - l : W →₀ F) x)
    (fun x a b => by
      simp only [mem_insert, not_or] at a
      simp [z x a.2 b, a.1]) (by
      have : ∑ x, (Finsupp.single p (1:F) - l : W →₀ F) x • e x = Finsupp.linearCombination F e (Finsupp.single p 1 - l) := by
        rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)]
      rw [this, map_sub, Finsupp.linearCombination_single, one_smul, ← huv]; simpa using hu) p (by simp)
  simp [z p q4 q5] at this
end

variable [Fintype (Φ →ₗ[F] Y)] [Fintype Y]
namespace PRun
variable {R : PRun F Φ Y}
lemma span_eq {i f} (s : (R.prog i f).isSome) : R.S (i+1) f = R.S i f ⊔ F ∙ R.pφ i f :=
  R.prog_span _ _ _ _ (R.prog_eq s)

/-- the digest part of a programmed value is η-fresh -/
def NuFresh (R : PRun F Φ Y) (e : W → Φ) (h : W → Y → Dig) (η : ℝ) : Prop :=
  ∀ i f p σ, (R.prog i f).isSome → R.pφ i f = e p →
    (mean fun y => R.pν i f y * if h p y = σ then 1 else 0) ≤ η
end PRun
end LowDegreeOracle
