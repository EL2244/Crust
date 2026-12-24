import Ml87.Glaze.Groups.Renewal.Proof.Points
import Mathlib.Algebra.BigOperators.Field
/-! # True dealers pass, and false shares pass rarely -/
noncomputable section
namespace Glaze.Game.Joined.Renewal
open Finset Polynomial Classical
variable {N N' n d T T' : ℕ} {D A : Finset (Fin N)}

instance : Finite Ext := Nat.finite_of_card_ne_zero (by rw [card_ext]; norm_num)

/-! ## Counting -/
theorem chance_eq {Ω : Type} [Fintype Ω] (P : Ω → Prop) : chance P = #{ω | P ω} / Fintype.card Ω := by
  rw [chance, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype]
theorem chance_none {Ω : Type} {P : Ω → Prop} (h : ∀ ω, ¬P ω) : chance P = 0 := by
  have : IsEmpty {ω // P ω} := ⟨fun ω => h _ ω.2⟩
  simp [chance]
theorem chance_le_sum {Ω ι : Type} [Finite Ω] {P : Ω → Prop} (s : Finset ι) (Q : ι → Ω → Prop) (h : ∀ ω, P ω → ∃ b ∈ s, Q b ω) :
    chance P ≤ ∑ b ∈ s, chance (Q b) := by
  have := Fintype.ofFinite Ω
  simp only [chance_eq, ← sum_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast (card_le_card fun ω hω => by simpa using h ω (by simpa using hω)).trans (card_biUnion_le (s := s) (t := fun b => {ω | Q b ω}))
/-- A hyperplane holds one point in `|K|`. -/
theorem card_plane {K ι : Type} [Field K] [Fintype K] [Fintype ι] {a : ι → K} {i : ι} (h : a i ≠ 0) :
    #{x : ι → K | ∑ k, x k * a k = 0} * Fintype.card K ≤ Fintype.card (ι → K) := by
  rw [← card_univ (α := K), ← card_product, ← card_univ]
  refine card_le_card_of_injOn (fun p => p.1 + Pi.single i p.2) (fun _ _ => mem_univ _) fun p hp q hq e => ?_
  simp only [coe_product, Set.mem_prod, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp hq
  have t := congrArg (fun x : ι → K => ∑ k, x k * a k) e
  simp only [Pi.add_apply, add_mul, sum_add_distrib, hp.1, hq.1, zero_add, Pi.single_apply, ite_mul, zero_mul, sum_ite_eq', mem_univ, if_true] at t
  have t := mul_right_cancel₀ h t
  simp only [t, add_left_inj] at e
  exact Prod.ext e t
/-- A form of degree two that is not zero vanishes with chance `2/|K|` at most. -/
theorem chance_form {K ι κ : Type} [Field K] [Finite K] [Fintype ι] [Fintype κ] {M : ι → κ → K} {i : ι} {c : κ} (h : M i c ≠ 0) :
    chance (fun z : (ι → K) × (κ → K) => ∑ k, z.1 k * ∑ l, z.2 l * M k l = 0) ≤ 2 / Nat.card K := by
  have := Fintype.ofFinite K
  have q : (0 : ℝ) < Fintype.card K := Nat.cast_pos.2 Fintype.card_pos
  have a : (0 : ℝ) < Fintype.card (ι → K) := Nat.cast_pos.2 Fintype.card_pos
  have b : (0 : ℝ) < Fintype.card (κ → K) := Nat.cast_pos.2 Fintype.card_pos
  have row : (#{γ : κ → K | ∑ l, γ l * M i l = 0} : ℝ) * Fintype.card K ≤ Fintype.card (κ → K) := by exact_mod_cast card_plane h
  rw [chance_eq, Nat.card_eq_fintype_card, Fintype.card_prod, Nat.cast_mul, div_le_div_iff₀ (by positivity) q, card_filter, Fintype.sum_prod_type_right]
  simp only [← card_filter, Nat.cast_sum, sum_mul]
  calc _ ≤ ∑ γ : κ → K, ((if ∑ l, γ l * M i l = 0 then (Fintype.card (ι → K) * Fintype.card K : ℝ) else 0) + Fintype.card (ι → K)) := sum_le_sum fun γ _ => by
        split_ifs with z
        · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (card_le_univ _)) q.le) a.le
        · rw [zero_add]; exact_mod_cast card_plane (a := fun k => ∑ l, γ l * M k l) z
    _ ≤ _ := by
        rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, card_univ, nsmul_eq_mul, nsmul_eq_mul]
        nlinarith [mul_le_mul_of_nonneg_left row a.le]

/-! ## The test -/
variable {s : Fin n → Fp} {y : Fin N → Fin n → Fp} {g : Fin N → Fin n → Fp[X]} {G : Fin N → Fin N' → Fin n → Fp}

theorem honest : Honest := fun N N' n T T' D s y g G h hT key par took => by
  refine ⟨fun θ γ => ⟨∑ i ∈ D, C (dualWeight D θ i) * ∑ c, C (γ c) * (g i c).map (algebraMap Fp Ext), ?_, ?_, fun l => ?_⟩, fun c => ⟨∑ i ∈ D, C (lam D i) * g i c, ?_, ?_, fun j _ => ?_⟩⟩
  · refine mem_degreeLT.1 (Submodule.sum_mem _ fun i hi => ?_)
    rw [← smul_eq_C_mul]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun c _ => ?_)
    rw [← smul_eq_C_mul]
    exact Submodule.smul_mem _ _ (mem_degreeLT.2 (degree_map_le.trans_lt (par i hi c).1))
  · simp only [eval_finsetSum, eval_mul, eval_C, eval_zero_map, mul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun c _ => ?_
    obtain ⟨f, deg, -, val⟩ := key c
    rw [← mul_zero (γ c), ← eta_kills (D := D) h θ deg, mul_sum]
    exact sum_congr rfl fun i hi => by rw [(par i hi c).2, val i hi, Algebra.smul_def]; ring
  · simp only [eval_finsetSum, eval_mul, eval_C, eval_map_algebraMap, aeval_algebraMap_apply, sent]
    exact sum_congr rfl fun i hi => congrArg _ (sum_congr rfl fun c _ => by rw [took i hi l (mem_univ _), Algebra.smul_def, mul_comm]; simp)
  · refine mem_degreeLT.1 (Submodule.sum_mem _ fun i hi => ?_)
    rw [← smul_eq_C_mul]
    exact Submodule.smul_mem _ _ (mem_degreeLT.2 (par i hi c).1)
  · obtain ⟨f, deg, zero, val⟩ := key c
    rw [← zero, ← lam_zero h deg hT, eval_finsetSum]
    exact sum_congr rfl fun i hi => by rw [eval_mul, eval_C, (par i hi c).2, val i hi]
  · rw [eval_finsetSum, taken]
    exact sum_congr rfl fun i hi => by rw [eval_mul, eval_C, took i hi j (mem_univ _)]

/-- The matrix of the form for the places `B`. -/
def form (D : Finset (Fin N)) (G : Fin N → Fin N' → Fin n → Fp) (B : Finset (Fin N')) (k : ℕ) (c : Fin n) : Fp :=
  ∑ i ∈ D, (gap D i)⁻¹ * pt i ^ k * ∑ j ∈ B, lam B j * G i j c
theorem sum_sent (B : Finset (Fin N')) (θ : Fin d → Ext) (γ : Fin n → Ext) :
    ∑ j ∈ B, lam B j • sent D G θ γ j = ∑ k, θ k * ∑ c, γ c * algebraMap Fp Ext (form D G B k c) := by
  have e : ∑ j ∈ B, lam B j • sent D G θ γ j = ∑ c, γ c * ∑ i ∈ D, (∑ j ∈ B, lam B j * G i j c) • dualWeight D θ i := by
    simp only [sent, smul_sum, mul_sum, sum_smul]
    rw [sum_comm, sum_comm (s := univ)]
    refine sum_congr rfl fun i _ => sum_comm.trans (sum_congr rfl fun c _ => sum_congr rfl fun j _ => ?_)
    simp only [Algebra.smul_def, map_mul]; ring
  simp only [e, sum_eta, ← form.eq_def]
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun c _ => by rw [Algebra.smul_def]; ring
/-- If a column of the form is zero, the shares of `B` give the key in this entry. -/
theorem of_form_zero (h : N < 1048573) (h' : N' < 1048573) (sub : A ⊆ D) (hA : T ≤ #A) (key : OnKey T s A y) (par : Parcels T' A y g)
    {B : Finset (Fin N')} (hB : #B = T') (took : Took A B g G) {c : Fin n} (z : ∀ k < #D - T, form D G B k c = 0) : ∑ j ∈ B, lam B j * taken D G j c = s c := by
  have hT := hA.trans (card_le_card sub)
  set W : Fin N → Fp := fun i => ∑ j ∈ B, lam B j * G i j c with hW
  have val : ∀ i ∈ D, (Lagrange.interpolate D pt W).eval (pt i) = W i := fun i hi => Lagrange.eval_interpolate_at_node _ (pt_inj h).injOn hi
  have low : (Lagrange.interpolate D pt W).degree < T := low_of_moments h (Lagrange.degree_interpolate_lt _ (pt_inj h).injOn) (Nat.add_sub_cancel' hT) fun k hk =>
    (sum_congr rfl fun i hi => by rw [val i hi]).trans (z k hk)
  obtain ⟨f, deg, zero, on⟩ := key c
  calc _ = ∑ i ∈ D, lam D i * W i := by
        simp only [taken, hW, mul_sum]; rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ = ∑ i ∈ A, lam A i * W i := by
        rw [← sum_congr rfl fun i hi => congrArg (lam D i * ·) (val i hi), ← sum_congr rfl fun i hi => congrArg (lam A i * ·) (val i (sub hi)), lam_zero h low hT, lam_zero h low hA]
    _ = s c := by
        rw [← zero, ← lam_zero h deg hA]
        refine sum_congr rfl fun i hi => congrArg _ ?_
        rw [on i hi, ← (par i hi c).2, ← lam_zero h' (par i hi c).1 hB.ge]
        exact sum_congr rfl fun j hj => by rw [took i hi j hj]

theorem ties : Ties := fun N N' n T T' D G h h' hT' => by
  have cover : ∀ (θ : Fin (#D - T) → Ext) γ, Slips T T' D G θ γ → ∃ B' ∈ powersetCard T' (univ : Finset (Fin N')), (∃ (k : Fin (#D - T)) (c : Fin n), form D G B' k c ≠ 0) ∧
      ∑ k, θ k * ∑ c, γ c * algebraMap Fp Ext (form D G B' k c) = 0 := fun θ γ ⟨s, A, y, g, B, v, sub, hA, key, par, hB, took, own, ⟨f, deg, zero, val⟩, bad⟩ => by
    obtain ⟨B', sub', e, c, ne⟩ : ∃ B' ⊆ B, #B' = T' ∧ ∃ c, ∑ j ∈ B', lam B' j * taken D G j c ≠ s c := by
      by_contra! all
      exact bad (onKey_of h' hT' hB all)
    refine ⟨B', mem_powersetCard_univ.2 e, ?_, ?_⟩
    · by_contra! z
      exact ne (of_form_zero h h' sub hA key par e (fun i hi j hj => took i hi j (sub' hj)) fun k hk => z ⟨k, hk⟩ c)
    · rw [← sum_sent, ← zero, ← lam_zero_ext h' deg e.ge]
      exact sum_congr rfl fun j hj => by rw [val, own j (sub' hj)]
  refine ⟨(chance_le_sum _ _ fun z hz => cover z.1 z.2 hz).trans ?_, fun e => chance_none fun z hz => ?_⟩
  · refine (sum_le_card_nsmul _ _ (2 / 1048573 ^ 11) fun B _ => ?_).trans_eq (by rw [card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
    by_cases ex : ∃ (k : Fin (#D - T)) (c : Fin n), form D G B k c ≠ 0
    · obtain ⟨k, c, ne⟩ := id ex
      simp only [ex, true_and]
      have := chance_form (M := fun (k : Fin (#D - T)) c => algebraMap Fp Ext (form D G B k c)) (i := k) (c := c) ((_root_.map_ne_zero _).2 ne)
      rwa [card_ext, Nat.cast_pow, Nat.cast_ofNat] at this
    · rw [chance_none fun z hz => ex hz.1]; positivity
  · obtain ⟨-, -, ⟨k, -⟩, -⟩ := cover z.1 z.2 hz
    have := k.2; omega

end Glaze.Game.Joined.Renewal
