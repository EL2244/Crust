import Pingo.Robust.Proof.Owner.Algebra
import Pingo.Robust.Proof.Owner.Pending
import Common.Tools.LatticeSum

/-! # Soundness of the owner's polynomial, alone and in a sum over owners -/
noncomputable section
namespace Pingo.Robust.Proof.Owner
open Finset Function Classical Common Common.Subgaussian Seeds Robust.Owner
open scoped Polynomial ENNReal
variable {W F : Type} {n d : ℕ} [Field F]

/-- The value at 0 of the polynomial that the places test. -/
def atZero (D : Drawn W F d) (z : W × F) (χ : F) : F := χ * (D.Δ z.1).eval 0 + (D.Γ z.1).eval 0 - z.2

/-- A weighted sum of terms that passes at `d + 1` places is zero at 0. -/
lemma sum_zero {ι : Type} [Fintype ι] (π : Places n F) (D : Drawn W F d) (u : ι → F) (z : ι → W × F) (χ : ι → F) {a : Fin d → F}
    (h : d + 1 ≤ #{j | zeroed π a j = ∑ p, u p * D.term π (z p).1 (z p).2 (χ p) j}) : ∑ p, u p * atZero D (z p) (χ p) = 0 := by
  have := zero_of_passes π (g := ∑ p, u p • (Polynomial.C (χ p) * D.Δ (z p).1 + D.Γ (z p).1 - Polynomial.C (z p).2))
    ((Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun p _ => (Polynomial.degree_smul_le _ _).trans
      ((Polynomial.degree_sub_le _ _).trans (max_le (degree_mul_add _ (D.low _).1 (D.low _).2)
        (Polynomial.degree_C_le.trans (by exact_mod_cast Nat.zero_le d)))))) h fun j hj => by
    simpa [Polynomial.eval_finsetSum, Drawn.term] using (mem_filter.1 hj).2
  simpa [Polynomial.eval_finsetSum, atZero] using this

lemma atZero_le (D : Drawn W F d) {ν : PMF F} {γ : ℝ≥0∞} (h : ∀ x, ν x ≤ γ) (z : W × F) :
    mean ν (fun χ => ind ((D.Δ z.1).eval 0 ≠ 0 ∧ atZero D z χ = 0)) ≤ γ := by
  by_cases c : (D.Δ z.1).eval 0 = 0
  · simp [c]
  · exact (mean_ind_mono _ fun a _ e => (add_sub_assoc ..).symm.trans e.2).trans (root_le h c ((D.Γ z.1).eval 0 - z.2))

lemma weights_le {ι : Type} [Fintype ι] {ν : PMF F} {γ : ℝ≥0∞} (h : ∀ x, ν x ≤ γ) (t : ι → F) :
    mean (indep fun _ : ι => ν) (fun u => ind ((∃ p, t p ≠ 0) ∧ ∑ p, u p * t p = 0)) ≤ γ := by
  by_cases c : ∃ p, t p ≠ 0
  swap
  · simp [c]
  obtain ⟨p, hp⟩ := c
  rw [show (indep fun _ : ι => ν) = Subgaussian.pi fun _ => ν from PMF.ext (indep_apply _), mean_pi_last _ p]
  refine mean_le _ fun y _ => (mean_ind_mono _ fun a _ e => ?_).trans (root_le h hp (∑ l ∈ univ.erase p, y l * t l))
  have := e.2
  rwa [← add_sum_erase _ _ (mem_univ p), update_self,
    sum_congr rfl fun l hl => by rw [update_of_ne (ne_of_mem_erase hl)]] at this

omit [Field F] in
lemma masses [Nonempty F] {ν : PMF F} {γ : ℝ} (h : ∀ x, (ν x).toReal ≤ γ) : 0 ≤ γ ∧ ∀ x, ν x ≤ .ofReal γ :=
  have z := ENNReal.toReal_nonneg.trans (h (Classical.arbitrary F))
  ⟨z, fun x => (ENNReal.le_ofReal_iff_toReal_le (PMF.apply_ne_top _ _) z).2 (h x)⟩

lemma pr_le {Q : Type} {R : Q → Type} {E : Env Q R} {p : Prog Q R Prop} {k : ℕ} {γ : ℝ} (z : 0 ≤ γ)
    (h : E.law p True ≤ k * .ofReal γ) : E.Pr p ≤ k * γ :=
  E.pr_le_ofReal (by positivity) (by rwa [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast])

theorem sound : Owner.Sound := by
  intro n d W F _ π D ν γ A q hν hA
  obtain ⟨z, hν⟩ := masses hν
  rw [← Nat.cast_succ]
  refine pr_le z (rare_pending _ (fun _ => pure ()) (fun _ => trivial)
    (fun z _ χ => (D.Δ z.1).eval 0 ≠ 0 ∧ atZero D z χ = 0) (fun z _ => atZero_le D hν z) _
    (Hop.calls_add hA fun _ => Hop.calls_add (m := 0) (Hop.calls_one _) fun _ => Hop.calls_pure _) fun r hr w => ?_)
  obtain ⟨⟨⟨w', g, a⟩, T⟩, -, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
  obtain rfl := mem_lawWith_pure.1 hr
  refine ⟨(w', g), y.1, (), read_call hy, rfl, w.1, ?_⟩
  simpa using sum_zero π D (fun _ : Unit => 1) (fun _ => (w', g)) (fun _ => y.1) (a := a) (by simpa using w.2)

theorem soundSum : SoundSum := by
  intro n d T V W F _ π D ν γ A q hν hA
  obtain ⟨z, hν⟩ := masses hν
  rw [← Nat.cast_add, ← Nat.cast_succ]
  refine pr_le z (rare_pending _ (β := Fin T → F)
    (fun | .inl _ => pure 0 | .inr v => each T fun p => call (R := Hash.Ans) (.inl (v.2 p))) ?_
    (fun | .inl z => fun _ χ => (D.Δ z.1).eval 0 ≠ 0 ∧ atZero D z χ = 0
         | .inr v => fun χ u => (∃ p, atZero D (v.2 p) (χ p) ≠ 0) ∧ ∑ p, u p * atZero D (v.2 p) (χ p) = 0) ?_ _
    (Hop.calls_le (m := 1 + (T * 1 + 0)) hA (fun _ => Hop.calls_add (Hop.calls_one _) fun _ =>
      Hop.calls_add (Hop.calls_each fun _ => Hop.calls_one _) fun _ => trivial) (by omega)) fun r hr w => ?_)
  · rintro (z | v)
    · trivial
    · exact Hop.calls_each (n := 0) fun _ => Hop.calls_call _ (by simp)
  · rintro (z | v) χ
    · exact atZero_le D hν z
    · exact weights_le hν _
  obtain ⟨⟨⟨v, a⟩, T₀⟩, -, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨u, hu, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨χ, hχ, hr⟩ := mem_lawWith_seq.1 hr
  obtain rfl := mem_lawWith_pure.1 hr
  have read : ∀ p, χ.2 (.inl (v.2 p)) = some (χ.1 p) := fun p =>
    read_each (P := fun p (b : F) T' => T' (.inl (v.2 p)) = some b) (fun _ _ _ hr _ e => e _ _ (read_call hr)) χ hχ p _
      fun _ _ e => e
  by_cases c : ∃ p, atZero D (v.2 p) (χ.1 p) ≠ 0
  · exact ⟨.inr v, u.1, χ.1, extends_run hχ _ _ (read_call hu), gives_each fun p => gives_call (read p), c,
      sum_zero π D _ _ _ w.2⟩
  · obtain ⟨p, hp⟩ := w.1
    exact ⟨.inl (v.2 p), χ.1 p, 0, read p, rfl, hp, not_not.1 fun e => c ⟨p, e⟩⟩

end Pingo.Robust.Proof.Owner
