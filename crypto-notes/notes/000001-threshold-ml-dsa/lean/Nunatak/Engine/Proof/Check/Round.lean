import Nunatak.Engine.Proof.Check.Steps
import Nunatak.Engine.Proof.Check.Complete
/-! # Round by round

A doomed state reads the levels before it alone; uniform weights leave no lane's claim false with chance at most `1/|E|`;
each point leaves a doomed state doomed but for the level's degree over the count of elements that are no node; and a
state doomed after the last point fails the test. -/
noncomputable section
namespace Nunatak.Engine.Check
open Classical Finset Function Polynomial Common
open scoped ENNReal

section Round
variable {E K : Type} [Field E] [CommRing K]

/-! ## What a doomed state reads -/

theorem pt_congr {pts pts' : Fin 5 → E} {j : ℕ} (h : ∀ k : Fin 5, (k : ℕ) < j → pts k = pts' k) :
    ∀ k < j, pt pts k = pt pts' k := fun k hk => by
  unfold pt
  split_ifs with h5
  · exact h ⟨k, h5⟩ hk
  · rfl

theorem given₂_congr (ns : ℕ) {msgs msgs' : Fin 5 → ℕ → E} {j : ℕ} (h : ∀ k : Fin 5, (k : ℕ) < j → msgs k = msgs' k) :
    ∀ k < j, given₂ ns msgs k = given₂ ns msgs' k := fun k hk => by
  funext y
  unfold given₂
  split_ifs with h5
  · rw [h ⟨k, h5⟩ hk]
  · rfl

theorem doomed_congr (φ : K →+* E) (nd : ℕ → E) (pr : List ℕ) (u v l₁ l₂ : ℕ → K) (st₁ : ℕ → E) (pv : E)
    (w : ℕ → E) (msgs msgs' : Fin 5 → ℕ → E) (pts pts' : Fin 5 → E) (j : ℕ)
    (h : ∀ k : Fin 5, (k : ℕ) < j → msgs k = msgs' k ∧ pts k = pts' k) :
    Doomed φ nd pr u v l₁ l₂ w st₁ pv msgs pts j ↔ Doomed φ nd pr u v l₁ l₂ w st₁ pv msgs' pts' j := by
  have hp := pt_congr (j := j) fun k hk => (h k hk).2
  have hg := given₂_congr pr.sum (j := j) fun k hk => (h k hk).1
  by_cases h0 : j = 0
  · subst h0; exact Iff.rfl
  by_cases h5 : j = 5
  · subst h5
    have hm : msgs = msgs' := funext fun k => (h k k.isLt).1
    have hq : pts = pts' := funext fun k => (h k k.isLt).2
    rw [hm, hq]
  rw [doomed_mid φ nd pr u v l₁ l₂ w st₁ pv msgs pts j h0 h5, doomed_mid φ nd pr u v l₁ l₂ w st₁ pv msgs' pts' j h0 h5,
    ← claims_sum, ← claims_sum, claimAt_congr φ nd pr l₁ w j (fun k hk => ⟨hp k hk, rfl⟩),
    claimAt_congr φ nd pr l₂ w j (fun k hk => ⟨hp k hk, hg k hk⟩)]
  unfold inner vU vV
  rw [vecAt_congr φ nd pr _ u j hp, vecAt_congr φ nd pr _ v j hp]

/-! ## The weights -/

/-- A nonzero linear form in uniform weights vanishes with chance at most `1/|E|`. -/
theorem mean_linear_zero [Fintype E] (n : ℕ) (c : Fin n → E) (i₀ : Fin n) (hc : c i₀ ≠ 0) :
    mean (unif (Fin n → E)) (fun w => ind (∑ i, w i * c i = 0)) ≤ 1 / Fintype.card E := by
  set S : Set (Fin n → E) := {w | ∑ i, w i * c i = 0} with hS
  have hinj : Set.InjOn (fun w : Fin n → E => fun j : {j // j ≠ i₀} => w j) S := by
    intro w hw w' hw' he
    funext j
    by_cases hj : j = i₀
    · subst hj
      have e1 : ∑ i, w i * c i = 0 := hw
      have e2 : ∑ i, w' i * c i = 0 := hw'
      rw [← add_sum_erase _ _ (mem_univ j)] at e1 e2
      have hr : ∑ i ∈ univ.erase j, w i * c i = ∑ i ∈ univ.erase j, w' i * c i := sum_congr rfl fun i hi => by
        have := congrFun he ⟨i, (mem_erase.1 hi).1⟩
        simp only at this
        rw [this]
      have : w j * c j = w' j * c j := by rw [hr] at e1; exact (add_right_cancel (e1.trans e2.symm))
      exact mul_right_cancel₀ hc this
    · exact congrFun he ⟨j, hj⟩
  have hcard : S.encard ≤ ((Fintype.card E ^ (n - 1) : ℕ) : ℕ∞) := by
    refine (Set.encard_le_encard_of_injOn (t := Set.univ) (fun _ _ => trivial) hinj).trans (le_of_eq ?_)
    have hc1 : Fintype.card {j // j ≠ i₀} = n - 1 := by
      rw [Fintype.card_subtype, filter_ne', card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fun, hc1]
  have hn : 1 ≤ n := by have := i₀.isLt; omega
  refine (mean_unif_set S _ hcard).trans (le_of_eq ?_)
  rw [Fintype.card_fun, Fintype.card_fin, show Fintype.card E ^ n = Fintype.card E ^ (n - 1) * Fintype.card E by
    rw [← pow_succ]; congr 1; omega, Nat.cast_mul]
  have h0 : ((Fintype.card E ^ (n - 1) : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (pow_pos Fintype.card_pos _).ne'
  have ht : ((Fintype.card E ^ (n - 1) : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [← ENNReal.mul_div_mul_left 1 (Fintype.card E : ℝ≥0∞) h0 ht, mul_one]

theorem start_bound [Fintype E] (φ : K →+* E) (hφ : Injective φ) (nd : ℕ → E) (pr : List ℕ) (u v l₁ l₂ : ℕ → K)
    (st₁ : ℕ → E) (pv : E) (hf : ¬ Holds pr u v l₁ l₂) (msgs : Fin 5 → ℕ → E) (pts : Fin 5 → E) :
    mean (unif (Fin pr.length → E)) (fun w => ind (¬ Doomed φ nd pr u v l₁ l₂ (weights w) st₁ pv msgs pts 0))
      ≤ 1 / Fintype.card E := by
  unfold Holds at hf
  push_neg at hf
  obtain ⟨x, hx, j₀, hj₀, hr⟩ := hf
  set c : Fin pr.length → E := fun i => φ ((∑ t ∈ range (pr.getD i 0), u (x * pr.sum + slot pr i t) *
    v (x * pr.sum + slot pr i t)) + l₁ (x * pr.length + i) + l₂ (x * pr.length + i)) with hc
  have hc0 : c ⟨j₀, hj₀⟩ ≠ 0 := by
    rw [hc]; simp only; rw [map_ne_zero_iff φ hφ]; exact hr
  refine le_trans (mean_mono _ fun w _ => ind_mono fun hnd => ?_) (mean_linear_zero pr.length c ⟨j₀, hj₀⟩ hc0)
  simp only [Doomed, not_exists, not_and, not_not] at hnd
  have hg := hnd x hx
  unfold gap at hg
  rw [← Fin.sum_univ_eq_sum_range] at hg
  refine (sum_congr rfl fun i _ => ?_).trans hg
  simp only [weights, dif_pos i.isLt, hc]

/-! ## One point -/

theorem pt_update_self (pts : Fin 5 → E) (j : ℕ) (hj : j < 5) (z : E) : pt (update pts ⟨j, hj⟩ z) j = z := by
  simp [pt, hj]

theorem pt_update_lt (pts : Fin 5 → E) (j : ℕ) (hj : j < 5) (z : E) :
    ∀ k < j, pt (update pts ⟨j, hj⟩ z) k = pt pts k := fun k hk => by
  unfold pt
  split_ifs with h5
  · rw [update_of_ne (fun e => by simp [Fin.ext_iff] at e; omega)]
  · rfl

theorem cs_update (φ : K →+* E) (nd : ℕ → E) (pr : List ℕ) (l₁ l₂ : ℕ → K) (w st₁ : ℕ → E) (msgs : Fin 5 → ℕ → E)
    (pts : Fin 5 → E) (j : ℕ) (hj : j < 5) (z : E) :
    cs φ nd pr l₁ l₂ w st₁ msgs (update pts ⟨j, hj⟩ z) j = cs φ nd pr l₁ l₂ w st₁ msgs pts j := by
  rw [← claims_sum, ← claims_sum, claimAt_congr φ nd pr l₁ w j (fun k hk => ⟨pt_update_lt pts j hj z k hk, rfl⟩),
    claimAt_congr φ nd pr l₂ w j (fun k hk => ⟨pt_update_lt pts j hj z k hk, rfl⟩)]

theorem vecAt_update (φ : K →+* E) (nd : ℕ → E) (pr : List ℕ) (c : ℕ → E) (tab : ℕ → K) (pts : Fin 5 → E) (j : ℕ)
    (hj : j < 5) (z : E) : vecAt φ nd pr c tab (update pts ⟨j, hj⟩ z) j = vecAt φ nd pr c tab pts j :=
  vecAt_congr φ nd pr c tab j (pt_update_lt pts j hj z)

/-- The chance over a point that two polynomials of degree at most `d` that differ agree there. -/
theorem mean_agree [Fintype E] (nd : ℕ → E) (hnd : Set.InjOn nd (Set.Iio (2 ^ 16))) (hE : 2 ^ 16 < Fintype.card E)
    (p q : E[X]) (hne : p ≠ q) (d : ℕ) (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d) (B : E → Prop)
    (hB : ∀ z, B z → p.eval z = q.eval z) :
    mean (coin nd) (fun z => ind (B z)) ≤ d / (Fintype.card E - 2 ^ 16 : ℕ) :=
  (mean_mono _ fun z _ => ind_mono (hB z)).trans
    (mean_coin_le nd hnd hE {z | p.eval z = q.eval z} d (agree_encard_le p q hne d hp hq))

theorem step_bound [Fintype E] (φ : K →+* E) (nd : ℕ → E) (hnd : Set.InjOn nd (Set.Iio (2 ^ 16)))
    (hE : 2 ^ 16 < Fintype.card E) (pr : List ℕ) (hfit : Fits pr.sum) (u v l₁ l₂ : ℕ → K) (st₁ : ℕ → E) (pv : E)
    (w : ℕ → E) (msgs : Fin 5 → ℕ → E) (pts : Fin 5 → E) (j : ℕ) (hj : j < 5)
    (hd : Doomed φ nd pr u v l₁ l₂ w st₁ pv msgs pts j) :
    mean (coin nd) (fun z => ind (¬ Doomed φ nd pr u v l₁ l₂ w st₁ pv msgs (update pts ⟨j, hj⟩ z) (j + 1)))
      ≤ deg pr.sum j / (Fintype.card E - 2 ^ 16 : ℕ) := by
  have hW : ∀ k, 1 ≤ k → k ≤ 4 → 2 * width pr.sum k < 2 ^ 16 := fun k h1 h4 => hfit k (by simp; omega)
  have hpos : ∀ k, 1 ≤ width pr.sum k := width_pos pr.sum
  rcases (show j = 0 ∨ (1 ≤ j ∧ j ≤ 3) ∨ j = 4 by omega) with h | ⟨h1, h3⟩ | h
  · -- level 0
    subst h
    obtain ⟨x, hx, hgap⟩ := hd
    have hi31 : Set.InjOn nd (Icc 1 31) := injOn_Icc hnd (by norm_num)
    have hi16 : Set.InjOn nd (Icc 1 16) := injOn_Icc hnd (by norm_num)
    set H := ip nd 1 31 (sumS₀ φ pr l₁ l₂ w st₁ msgs)
    have hne : H ≠ G₀ φ nd pr u v w := by
      intro e
      have h1 : H.eval (nd (x + 1)) = sumS₀ φ pr l₁ l₂ w st₁ msgs (x + 1) :=
        Lagrange.eval_interpolate_at_node _ hi31 (by simp; omega)
      rw [e, G₀_gap φ nd pr u v l₁ l₂ w _ _ hi16 hx] at h1
      exact hgap (by unfold sumS₀ at h1; linear_combination h1)
    refine mean_agree nd hnd hE H (G₀ φ nd pr u v w) hne 30 (interp_natDegree_le nd 1 31 _ hi31)
      (G₀_natDegree φ nd pr u v w hi16) _ fun z hz => ?_
    rw [doomed_mid φ nd pr u v l₁ l₂ w st₁ pv msgs _ 1 (by norm_num) (by norm_num), not_not, cs_one, inner_one',
      pt_update_self] at hz
    exact hz
  · -- levels 1 to 3
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    have hL := hpos (k + 1)
    have hWk := hW (k + 1) (by omega) (by omega)
    have hi : Set.InjOn nd (Icc 1 (2 * width pr.sum (k + 1) - 1)) := injOn_Icc hnd (by omega)
    have hiL : Set.InjOn nd (Icc 1 (width pr.sum (k + 1))) := injOn_Icc hnd (by omega)
    rw [doomed_mid φ nd pr u v l₁ l₂ w st₁ pv msgs pts (k + 1) (by omega) (by omega)] at hd
    set H := ip nd 1 (2 * width pr.sum (k + 1) - 1) (sharesL (width pr.sum (k + 1))
      (cs φ nd pr l₁ l₂ w st₁ msgs pts (k + 1)) (sumS pr st₁ msgs (k + 1)))
    set G := Gmid nd (width pr.sum (k + 1)) (blocks (vU φ nd pr u w pts (k + 1)).2 (width pr.sum (k + 1)))
      (vU φ nd pr u w pts (k + 1)).1 (vV φ nd pr v pts (k + 1)).1
    have hne : H ≠ G := by
      intro e
      have h1 := H_sum nd (width pr.sum (k + 1)) 1 (2 * width pr.sum (k + 1) - 1) hL le_rfl (by omega) hi
        (cs φ nd pr l₁ l₂ w st₁ msgs pts (k + 1)) (sumS pr st₁ msgs (k + 1))
      have h2 := Gmid_sum_inner φ nd pr u v w pts k hiL
      change ∑ m ∈ Icc 1 (width pr.sum (k + 1)), H.eval (nd m) = _ at h1
      rw [e] at h1
      exact hd (h1.symm.trans h2)
    have hdeg : deg pr.sum (k + 1) = 2 * width pr.sum (k + 1) - 2 := by
      unfold deg; rw [if_neg (by omega), if_neg (by omega)]
    rw [hdeg]
    refine mean_agree nd hnd hE H G hne (2 * width pr.sum (k + 1) - 2) (by
      have := interp_natDegree_le nd 1 (2 * width pr.sum (k + 1) - 1) (sharesL (width pr.sum (k + 1))
        (cs φ nd pr l₁ l₂ w st₁ msgs pts (k + 1)) (sumS pr st₁ msgs (k + 1))) hi
      omega) (Gmid_natDegree nd _ _ _ _ hiL) _ fun z hz => ?_
    rw [doomed_mid φ nd pr u v l₁ l₂ w st₁ pv msgs _ (k + 1 + 1) (by omega) (by omega), not_not, cs_succ, inner_succ,
      cs_update, pt_update_self] at hz
    unfold vU vV at hz
    rw [vecAt_update, vecAt_update] at hz
    exact hz
  · -- level 4
    subst h
    have hL := hpos 4
    have hW4 := hW 4 (by norm_num) le_rfl
    have hi : Set.InjOn nd (Icc 0 (2 * width pr.sum 4)) := injOn_Icc hnd (by omega)
    have hiL : Set.InjOn nd (Icc 0 (width pr.sum 4)) := injOn_Icc hnd (by omega)
    rw [doomed_mid φ nd pr u v l₁ l₂ w st₁ pv msgs pts 4 (by norm_num) (by norm_num)] at hd
    set H := ip nd 0 (2 * width pr.sum 4) (sharesL (width pr.sum 4) (cs φ nd pr l₁ l₂ w st₁ msgs pts 4)
      (sumS pr st₁ msgs 4))
    set G := G₄ nd (width pr.sum 4) (vU φ nd pr u w pts 4).1 (vV φ nd pr v pts 4).1 (st₁ (offset pr.sum 4)) pv
    have hne : H ≠ G := by
      intro e
      have h1 := H_sum nd (width pr.sum 4) 0 (2 * width pr.sum 4) hL (by norm_num) (by omega) hi
        (cs φ nd pr l₁ l₂ w st₁ msgs pts 4) (sumS pr st₁ msgs 4)
      have h2 := G₄_sum_inner φ nd pr u v w pv pts hiL (st₁ (offset pr.sum 4))
      change ∑ m ∈ Icc 1 (width pr.sum 4), H.eval (nd m) = _ at h1
      rw [e] at h1
      exact hd (h1.symm.trans h2)
    refine mean_agree nd hnd hE H G hne (2 * width pr.sum 4) (by
      have := interp_natDegree_le nd 0 (2 * width pr.sum 4) (sharesL (width pr.sum 4)
        (cs φ nd pr l₁ l₂ w st₁ msgs pts 4) (sumS pr st₁ msgs 4)) hi
      omega) (G₄_natDegree nd _ _ _ _ _ hiL) _ fun z hz => ?_
    have hz' := hz
    rw [show (4 : ℕ) + 1 = 5 by rfl, doomed_five, not_not, cs_update] at hz'
    unfold vU vV at hz'
    rw [vecAt_update, vecAt_update] at hz'
    have hu : (update pts ⟨4, hj⟩ z) 4 = z := show (update pts ⟨4, hj⟩ z) ⟨4, hj⟩ = z from update_self _ _ _
    rw [hu] at hz'
    exact hz'

end Round
end Nunatak.Engine.Check
