import Pingo.Robust.Statement.Image
import Pingo.Robust.Proof.Owner.Ties
import SeedEngine.Proof.SharingTools

/-! # Soundness of the owner's polynomial and of the test of the image, over a finite local ring -/
noncomputable section
namespace Pingo.Robust.Proof.Rings
open Finset Function Classical Common Seeds Proof.Owner
open scoped Polynomial ENNReal
variable {R : Type} [CommRing R] {n d : ℕ}

/-- Polynomials of degree at most `d` that agree at `d + 1` places are equal. -/
lemma ext_spots (π : Spots n R) {S : Finset (Fin n)} (hS : d + 1 ≤ #S) {g g' : R[X]} (h : g.natDegree ≤ d) (h' : g'.natDegree ≤ d)
    (e : ∀ j ∈ S, g.eval (π.x j : R) = g'.eval (π.x j : R)) : g = g' :=
  SeedEngine.Interp.ext (fun j => (π.x j : R)) S (fun i _ j _ => π.apart i j) g g' (by omega) (by omega) e

/-- Coefficients of degree 1 to `d` that pass at `d + 1` points of a polynomial of degree `d` make it zero at 0. -/
lemma zero_of_passes (π : Spots n R) {g : R[X]} (h : g.natDegree ≤ d) {a : Fin d → R} {S : Finset (Fin n)} (hS : d + 1 ≤ #S)
    (e : ∀ j ∈ S, ∑ k, a k * (π.x j : R) ^ (k.val + 1) = g.eval (π.x j : R)) : g.eval 0 = 0 := by
  rw [← ext_spots π hS (g := ∑ k, Polynomial.C (a k) * Polynomial.X ^ (k.val + 1))
    (Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ => (Polynomial.natDegree_C_mul_X_pow_le _ _).trans k.2) h
    fun j hj => by simpa [Polynomial.eval_finsetSum] using e j hj]
  simp [Polynomial.eval_finsetSum]

variable [IsLocalRing R] [Fintype R]

lemma ofReal_perResidue : ENNReal.ofReal (perResidue R) = (Nat.card (IsLocalRing.ResidueField R) : ℝ≥0∞)⁻¹ := by
  have : Finite (IsLocalRing.ResidueField R) := .of_surjective _ IsLocalRing.residue_surjective
  rw [perResidue, ENNReal.ofReal_inv_of_pos (by exact_mod_cast Nat.card_pos), ENNReal.ofReal_natCast]

/-- An affine value with a slope other than zero vanishes with chance at most one over the size of the residue field. -/
lemma affine_le {c : R} (hc : c ≠ 0) (b : R) : mean (unif R) (fun a => ind (a * c + b = 0)) ≤ .ofReal (perResidue R) :=
  (mean_ind_mono _ fun _ _ e => eq_neg_of_add_eq_zero_left e).trans ((multiple_le hc (-b)).trans ofReal_perResidue.ge)

theorem ringSound : RingSound := by
  intro n d W R _ _ _ π Δ Γ A q low hA
  rw [← Nat.cast_succ]
  refine pr_le (inv_nonneg.2 (Nat.cast_nonneg _)) (rare_pending _ (fun _ => pure ()) (fun _ => trivial)
    (fun z _ χ => (Δ z.1).eval 0 ≠ 0 ∧ χ * (Δ z.1).eval 0 + ((Γ z.1).eval 0 - z.2) = 0) (fun z _ => ?_) _
    (Hop.calls_add hA fun _ => Hop.calls_add (m := 0) (Hop.calls_one _) fun _ => Hop.calls_pure _) fun r hr w => ?_)
  · by_cases c : (Δ z.1).eval 0 = 0
    · simp [c]
    · exact (mean_ind_mono _ fun _ _ e => e.2).trans (affine_le c _)
  obtain ⟨⟨⟨w', g, a⟩, T⟩, -, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
  obtain rfl := mem_lawWith_pure.1 hr
  refine ⟨(w', g), y.1, (), read_call hy, rfl, w.1, ?_⟩
  have := zero_of_passes π (g := Polynomial.C y.1 * Δ w' + Γ w' - Polynomial.C g) (a := a)
    ((Polynomial.natDegree_sub_le _ _).trans (max_le ((Polynomial.natDegree_add_le _ _).trans
      (max_le ((Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_le_of_degree_le (low w').1))
        (Polynomial.natDegree_le_of_degree_le (low w').2))) (by simp))) w.2 fun j hj => by simpa using (mem_filter.1 hj).2
  simpa [add_sub_assoc] using this

theorem imaged : Imaged := by
  intro V R ι _ _ _ _ N gap cover sketch sent A q hA
  rw [← Nat.cast_add, ← Nat.cast_succ]
  refine pr_le (inv_nonneg.2 (Nat.cast_nonneg _)) (rare_pending _ (β := ι → R)
    (fun | .inl _ => pure 0 | .inr z => call (R := Two (fun _ => ι → R) fun _ => R) (.inl z.1)) ?_
    (fun | .inl v => fun _ ω => ∑ i, gap v i ≠ 0 ∧ ∑ t, ω t * (∑ i, gap v i) t = 0
         | .inr (v, i, g, a) => fun ω ϑ => cover v i - g ≠ 0 ∧
             ϑ * (cover v i - g) + (∑ t, ω t * gap v i t + (a - sent v ω i + pads univ (sketch v) i)) = 0) ?_ _
    (Hop.calls_le (m := 1 + (N * 1 + 0)) hA (fun _ => Hop.calls_add (Hop.calls_one _) fun _ =>
      Hop.calls_add (Hop.calls_each fun _ => Hop.calls_one _) fun _ => trivial) (by omega)) fun r hr w => ?_)
  · rintro (v | z)
    · trivial
    · exact Hop.calls_call _ (by simp)
  · rintro (v | ⟨v, i, g, a⟩) ω
    · by_cases c : ∑ i, gap v i = 0
      · simp [c]
      · exact (mean_ind_mono _ fun _ _ e => e.2).trans ((mean_ind ..).le.trans ((vanishes R ι _ c).trans ofReal_perResidue.ge))
    · by_cases c : cover v i - g = 0
      · simp [c]
      · exact (mean_ind_mono _ fun _ _ e => e.2).trans (affine_le c _)
  obtain ⟨⟨⟨v, ψ, g⟩, T₀⟩, -, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨ω, hω, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨ϑ, hϑ, hr⟩ := mem_lawWith_seq.1 hr
  obtain rfl := mem_lawWith_pure.1 hr
  have read := extends_run hϑ _ _ (read_call hω)
  by_cases c : ∀ i, g i = cover v i
  · refine ⟨.inl v, ω.1, 0, read, rfl, w.2, ?_⟩
    have := sum_eq_zero (s := univ) fun i _ => w.1 i
    simp only [c, sub_self, mul_zero, add_zero, sum_add_distrib, Seeds.Proof.sum_pads] at this
    simpa only [Finset.sum_apply, mul_sum, sum_comm (γ := ι)] using this
  · obtain ⟨i, hi⟩ := not_forall.1 c
    refine ⟨.inr (v, i, g i, sent v ω.1 i + pads univ ψ i), ϑ.1 i, ω.1,
      read_each (P := fun i (b : R) T' => T' (.inr (v, i, g i, sent v ω.1 i + pads univ ψ i)) = some b)
        (fun _ _ _ hr _ e => e _ _ (read_call hr)) ϑ hϑ i _ fun _ _ e => e,
      gives_call read, sub_ne_zero.2 (Ne.symm hi), ?_⟩
    have := w.1 i
    rw [Seeds.Proof.pads_add] at this
    linear_combination this

end Pingo.Robust.Proof.Rings
