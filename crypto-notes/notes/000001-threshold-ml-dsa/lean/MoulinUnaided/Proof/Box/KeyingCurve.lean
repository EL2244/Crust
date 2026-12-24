import MoulinUnaided.Proof.Box.AlgCurve
import MoulinUnaided.Proof.Box.FrameMean
import MoulinUnaided.Proof.Box.Gadget
noncomputable section
namespace MoulinUnaided.Box
open Classical Finset Polynomial Common
open Function (Surjective)
open Common (unif)
open scoped ENNReal
variable {F V : Type} [Field F] [AddCommGroup V] [Module F V] {G : Setup} {ρ t m : ℕ}

theorem ite_same {p p' : Prop} {_ : Decidable p} {_ : Decidable p'} {a b : ℝ≥0∞} (h : p ↔ p') (e : p' → a = b) :
    (if p then a else 0) = if p' then b else 0 := by
  by_cases hp : p'
  · rw [if_pos hp, if_pos (h.2 hp), e hp]
  · rw [if_neg hp, if_neg (h.not.2 hp)]
theorem tsum_range {A A' B : Type} [AddCommGroup A] [AddCommGroup A'] [AddCommGroup B] [Finite A] [Finite A']
    (f : A →+ B) (f' : A' →+ B) (h : f.range = f'.range) :
    ∃ M : ℝ≥0∞, ∀ H : B → ℝ≥0∞, ∑' a, H (f a) = M * ∑' a, H (f' a) := by
  have := Fintype.ofFinite A
  have := Fintype.ofFinite A'
  have : Finite f'.range := Finite.of_surjective _ f'.rangeRestrict_surjective
  have := Fintype.ofFinite f'.range
  refine ⟨Fintype.card A * (Fintype.card A' : ℝ≥0∞)⁻¹, fun H => ?_⟩
  have onto : Surjective (f.codRestrict f'.range fun a => h ▸ ⟨a, rfl⟩) := fun b => by
    obtain ⟨a, ha⟩ := h.ge b.2
    exact ⟨a, Subtype.ext ha⟩
  rw [tsum_eq_avg, tsum_eq_avg, mul_assoc, ← mul_assoc _ (Fintype.card A' : ℝ≥0∞),
    ENNReal.inv_mul_cancel (card_ne_zero _) (ENNReal.natCast_ne_top _), one_mul]
  exact congrArg _ ((mean_unif_onto _ onto fun b => H b).trans
    (mean_unif_onto _ f'.rangeRestrict_surjective fun b => H b).symm)

def above (t m : ℕ) (ψ : Fin 127 → V) (x : F) : V := ∑ e : Fin 127 with e.val + 1 + m < t, x ^ (e.val + 1) • ψ e
theorem above_add (ψ ψ' : Fin 127 → V) (x : F) : above t m (ψ + ψ') x = above t m ψ x + above t m ψ' x := by
  simp only [above, Pi.add_apply, smul_add, sum_add_distrib]
theorem eval_low (ht : t ≤ 128) {p : F[X]} (hd : p.natDegree + m < t) (h0 : p.eval 0 = 0) (x : F) :
    p.eval x = ∑ e : Fin 127 with e.val + 1 + m < t, x ^ (e.val + 1) * p.coeff (e.val + 1) := by
  rw [eval_eq_sum_range' (n := 128) (by omega), sum_range_succ', coeff_zero_eq_eval_zero, h0, zero_mul, add_zero,
    sum_range, sum_filter]
  refine sum_congr rfl fun e _ => ?_
  split_ifs with he
  · exact mul_comm _ _
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
theorem exists_above {I : Type} (ht : t ≤ 128) (s : Finset I) (p : I → F[X]) (u : I → V)
    (hp : ∀ i ∈ s, (p i).natDegree + m < t ∧ (p i).eval 0 = 0) :
    ∃ ψ, ∀ x, above t m ψ x = ∑ i ∈ s, (p i).eval x • u i := by
  refine ⟨fun e => ∑ i ∈ s, (p i).coeff (e.val + 1) • u i, fun x => ?_⟩
  simp only [above, smul_sum, smul_smul]
  rw [sum_comm]
  exact sum_congr rfl fun i hi => by rw [eval_low ht (hp i hi).1 (hp i hi).2, sum_smul]
theorem curve_eq (k : V) (ψ : Fin 127 → V) (j : Party G) :
    curve F ρ k ψ j = lag F ρ j • (k + above (G.t ρ) #(G.on ρ ∩ G.C) ψ (node F (some j))) := rfl
theorem small (hG : G.Ok) (ρ : ℕ) : G.t ρ ≤ 128 := (hG.2 ρ).2.2.1.trans (by cases G.cls ρ <;> decide)

theorem curve_low (hG : G.Ok) (k : V) (ψ : Fin 127 → V) :
    ∃ v, ∀ j : Party G, k + above (G.t ρ) 0 v (node F (some j)) = curve F ρ k ψ j := by
  have hd := lagPoly_degree (F := F) (G := G) ρ
  have hc := (hG.2 ρ).2.2.2.1
  obtain ⟨v, hv⟩ := exists_above (m := 0) (small hG ρ) {()} (fun _ => lagPoly F G ρ - 1) (fun _ => k) fun _ _ =>
    ⟨((natDegree_sub_le _ _).trans (max_le hd (by simp))).trans_lt hc, by simp [lagPoly_zero]⟩
  obtain ⟨v', hv'⟩ := exists_above (m := 0) (small hG ρ) {e : Fin 127 | e.val + 1 + #(G.on ρ ∩ G.C) < G.t ρ}
    (fun e => lagPoly F G ρ * X ^ (e.val + 1)) ψ fun e he => ⟨by
      have := (mem_filter.1 he).2
      have := natDegree_mul_le (p := lagPoly F G ρ) (q := X ^ (e.val + 1))
      rw [natDegree_X_pow] at this
      omega, by simp⟩
  refine ⟨v + v', fun j => ?_⟩
  rw [above_add, hv, hv', curve_eq, lag_eq, above]
  simp only [sum_singleton, eval_sub, eval_one, eval_mul, eval_pow, eval_X, sub_smul, one_smul, smul_add, smul_sum,
    smul_smul]
  abel
theorem lagPoly_natDegree (hF : Wide F) (hG : G.Ok) : (lagPoly F G ρ).natDegree = #(G.on ρ ∩ G.C) := by
  have one (c : Party G) : (1 - X * C (node F (some c))⁻¹ : F[X]).natDegree = 1 := by
    rw [show (1 - X * C (node F (some c))⁻¹ : F[X]) = C (-(node F (some c))⁻¹) * X + C 1 by simp; ring]
    exact natDegree_linear (neg_ne_zero.2 (inv_ne_zero (node_ne hF hG c)))
  rw [lagPoly, natDegree_prod _ _ fun c _ e => zero_ne_one (natDegree_zero.symm.trans (e ▸ one c))]
  simp only [one, sum_const, smul_eq_mul, mul_one]
theorem low_curve (hF : Wide F) (hG : G.Ok) {u : Fin 127 → V}
    (hu : ∀ c ∈ G.on ρ ∩ G.C, above (G.t ρ) 0 u (node F (some c)) = 0) :
    ∃ ψ, ∀ j : Party G, curve F ρ 0 ψ j = above (G.t ρ) 0 u (node F (some j)) := by
  set L := lagPoly F G ρ
  have hL : L ≠ 0 := fun e => zero_ne_one ((eval_zero.symm.trans (congrArg (eval 0) e.symm)).trans (lagPoly_zero ρ))
  have hd : L.natDegree = _ := lagPoly_natDegree hF hG
  have hc := (hG.2 ρ).2.2.2.1
  have hi := (node_injOn hF hG ρ).mono (coe_subset.2 (inter_subset_left (s₂ := G.C)))
  obtain ⟨ψ, hψ⟩ := exists_above (m := #(G.on ρ ∩ G.C)) (small hG ρ) {e : Fin 127 | e.val + 1 + 0 < G.t ρ}
    (fun e => X ^ e.val / L * X) u fun e he => ⟨by
      have := (mem_filter.1 he).2
      by_cases h0 : (X ^ e.val : F[X]) / L = 0
      · rwa [h0, zero_mul, natDegree_zero, zero_add]
      have h1 : L.degree ≤ (X ^ e.val : F[X]).degree := not_lt.1 ((Polynomial.div_eq_zero_iff hL).not.1 h0)
      have h2 := degree_add_div hL h1
      rw [degree_eq_natDegree hL, degree_eq_natDegree h0, degree_X_pow, ← Nat.cast_add, Nat.cast_inj] at h2
      rw [natDegree_mul_X h0]
      omega, by simp⟩
  let r (x : F) : V := ∑ e : Fin 127 with e.val + 1 + 0 < G.t ρ, (X ^ e.val % L).eval x • u e
  have split (x : F) : above (G.t ρ) 0 u x = L.eval x • above (G.t ρ) #(G.on ρ ∩ G.C) ψ x + x • r x := by
    simp only [hψ, r, smul_sum, smul_smul, ← sum_add_distrib, ← add_smul]
    refine sum_congr rfl fun e _ => congrArg (· • _) ?_
    have := congrArg (eval x) (EuclideanDomain.div_add_mod (X ^ e.val) L)
    simp only [eval_add, eval_mul, eval_pow, eval_X] at this ⊢
    rw [pow_succ, ← this]
    ring
  have hr (c) (hc : c ∈ G.on ρ ∩ G.C) : r (node F (some c)) = 0 := by
    have := split (node F (some c))
    rw [hu c hc, ← lag_eq, lag_corrupt hF hG hc, zero_smul, zero_add] at this
    exact (smul_eq_zero_iff_right (node_ne hF hG c)).1 this.symm
  have zero (x : F) : r x = 0 := by
    have one (e : ℕ) : (X ^ e % L).eval x = ∑ c ∈ G.on ρ ∩ G.C,
        (Lagrange.basis (G.on ρ ∩ G.C) (fun j => node F (some j)) c).eval x * (X ^ e % L).eval (node F (some c)) := by
      conv_lhs => rw [Lagrange.eq_interpolate hi ((degree_mod_lt _ hL).trans_le (hd ▸ degree_le_natDegree))]
      simp only [Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C, mul_comm]
    simp only [r, one, sum_smul, mul_smul]
    rw [sum_comm]
    exact sum_eq_zero fun c hc => by rw [← smul_sum]; exact (congrArg _ (hr c hc)).trans (smul_zero _)
  exact ⟨ψ, fun j => by rw [split, zero, smul_zero, add_zero, curve_eq, zero_add, lag_eq]⟩

theorem tsum_curve (hF : Wide F) (hG : G.Ok) [Finite V] {A : Type} [AddCommGroup A] [Finite A] (ev : A →+ (Party G → V))
    (h1 : ∀ a, ∃ v, ∀ j, above (G.t ρ) 0 v (node F (some j)) = ev a j)
    (h2 : ∀ v, ∃ a, ∀ j, ev a j = above (G.t ρ) 0 v (node F (some j))) :
    ∃ M : ℝ≥0∞, ∀ (δ : V) (a₀ : A) (H : (Party G → V) → ℝ≥0∞),
      ∑' a, (if ∀ c ∈ G.on ρ ∩ G.C, δ + ev a c = ev a₀ c then H (fun j => δ + ev a j - ev a₀ j) else 0) =
        M * ∑' ψ, H (curve F ρ δ ψ) := by
  let K : AddSubgroup A :=
    { carrier := {a | ∀ c ∈ G.on ρ ∩ G.C, ev a c = 0}
      add_mem' := fun ha hb c hc => by rw [map_add, Pi.add_apply, ha c hc, hb c hc, add_zero]
      zero_mem' := fun c _ => by rw [map_zero, Pi.zero_apply]
      neg_mem' := fun ha c hc => by rw [map_neg, Pi.neg_apply, ha c hc, neg_zero] }
  let cv : (Fin 127 → V) →+ (Party G → V) := .mk' (curve F ρ 0) fun ψ ψ' => funext fun j => by
    rw [Pi.add_apply, ← curve_add, add_zero]
  have range : (ev.comp K.subtype).range = cv.range := by
    refine AddSubgroup.ext fun y => ⟨?_, ?_⟩
    · rintro ⟨a, rfl⟩
      obtain ⟨v, hv⟩ := h1 a
      obtain ⟨ψ, hψ⟩ := low_curve hF hG (u := v) fun c hc => (hv c).trans (a.2 c hc)
      exact ⟨ψ, funext fun j => (hψ j).trans (hv j)⟩
    · rintro ⟨ψ, rfl⟩
      obtain ⟨v, hv⟩ := curve_low (F := F) (ρ := ρ) hG 0 ψ
      obtain ⟨a, ha⟩ := h2 v
      have e (j) : ev a j = curve F ρ 0 ψ j := by rw [ha, ← hv, zero_add]
      exact ⟨⟨a, fun c hc => (e c).trans (curve_corrupt hF hG _ _ hc)⟩, funext e⟩
  obtain ⟨M, hM⟩ := tsum_range _ _ range
  refine ⟨M, fun δ a₀ H => ?_⟩
  obtain ⟨v, hv⟩ := curve_low (F := F) (ρ := ρ) hG δ 0
  obtain ⟨b, hb⟩ := h2 v
  have e (a j) : δ + ev (a₀ + b + a) j = ev a₀ j + (curve F ρ δ 0 j + ev a j) := by
    rw [map_add, map_add, Pi.add_apply, Pi.add_apply, hb, ← hv]; abel
  have e' (ψ) : curve F ρ δ ψ = fun j : Party G => curve F ρ δ 0 j + cv ψ j := funext fun j => by
    rw [show cv ψ j = curve F ρ 0 ψ j from rfl, ← curve_add, add_zero, zero_add]
  rw [← (Equiv.addLeft (a₀ + b)).tsum_eq, tsum_congr fun ψ => congrArg H (e' ψ),
    ← hM fun y => H fun j => curve F ρ δ 0 j + y j]
  refine Eq.trans (tsum_congr fun a => ?_) (tsum_subtype (K : Set A) fun a => H fun j => curve F ρ δ 0 j + ev a j).symm
  simp only [Equiv.coe_addLeft, e, add_sub_cancel_left, add_eq_left, Set.indicator_apply]
  exact if_congr (forall₂_congr fun c hc => by rw [curve_corrupt hF hG _ _ hc, zero_add]) rfl rfl
end MoulinUnaided.Box
