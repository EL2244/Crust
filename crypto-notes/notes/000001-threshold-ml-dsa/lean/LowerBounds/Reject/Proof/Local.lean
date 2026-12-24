import LowerBounds.Reject.Proof.Basic
/-! # Local tests are best under exact key-free simulation

Group the pass rate by key parts `u` and responses `z`: `passAt u z` is the chance, over the nonce pieces, of a pass
with these key parts and responses. Exact key-free simulation lets each party's key part change without changing
`passAt`, so `passAt u z` lies under the product of `shown 1 (u' i) (z i)` for every possible `u'`, hence under the
product of the envelopes. -/
noncomputable section
namespace LowerBounds.Reject
open Classical Common Function Finset
open scoped ENNReal

variable {U R Z : Type} {T : ℕ}

/-- The chance of a pass with key parts `u` and responses `z`, over the nonce pieces. -/
def passAt (A : Fin T → Party U R Z) (acc : (Fin T → U × R) → ℝ≥0∞) (u : Fin T → U) (z : Fin T → Z) : ℝ≥0∞ :=
  ∑' x, (∏ i, (A i).cut (u i) (z i) (x i)) * acc x

theorem passRate_eq (A : Fin T → Party U R Z) (acc : (Fin T → U × R) → ℝ≥0∞) :
    passRate A acc = ∑' u : Fin T → U, (∏ i, (A i).key (u i)) * ∑' z, passAt A acc u z := by
  unfold passRate passUnder passAt
  rw [mean_each]
  have h : ∀ u : Fin T → U, (∏ i, (A i).key (u i)) * ∑' (z : Fin T → Z) (x : Fin T → U × R),
        (∏ i, (A i).cut (u i) (z i) (x i)) * acc x
      = ∑' (z : Fin T → Z) (x : Fin T → U × R), (∏ i, (A i).key (u i) * (A i).cut (u i) (z i) (x i)) * acc x := by
    intro u
    rw [← ENNReal.tsum_mul_left]; refine tsum_congr fun z => ?_
    rw [← ENNReal.tsum_mul_left]; refine tsum_congr fun x => ?_
    rw [prod_mul_distrib, mul_assoc]
  simp_rw [h]
  have h2 : ∀ u : Fin T → U, ∑' (z : Fin T → Z) (x : Fin T → U × R),
        (∏ i, (A i).key (u i) * (A i).cut (u i) (z i) (x i)) * acc x
      = ∑' (x : Fin T → U × R) (z : Fin T → Z), (∏ i, (A i).key (u i) * (A i).cut (u i) (z i) (x i)) * acc x :=
    fun u => ENNReal.tsum_comm
  simp_rw [h2]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun x => ?_
  simp_rw [ENNReal.tsum_mul_right]
  congr 1
  have h3 : ∀ u : Fin T → U, ∑' z : Fin T → Z, ∏ i, (A i).key (u i) * (A i).cut (u i) (z i) (x i)
      = ∏ i, ∑' b, (A i).key (u i) * (A i).cut (u i) b (x i) :=
    fun u => tsum_pi_prod (fun i b => (A i).key (u i) * (A i).cut (u i) b (x i))
  simp_rw [h3]
  rw [tsum_pi_prod (fun i a => ∑' b, (A i).key a * (A i).cut a b (x i))]
  exact prod_congr rfl fun i _ => ((A i).key_cut (x i)).symm

theorem possible_of_cut (A : Fin T → Party U R Z) {u : Fin T → U} (hu : ∀ i, u i ∈ (A i).key.support)
    {z : Fin T → Z} {i : Fin T} {y : U × R} (h : (A i).cut (u i) (z i) y ≠ 0) :
    y ∈ (A i).state.support ∧ (A i).resp y.1 y.2 = z i := by
  obtain ⟨h1, h2, h3⟩ := (A i).cut_ne_zero h
  refine ⟨?_, h2⟩
  rw [PMF.mem_support_iff, Party.state_apply, h1]
  exact mul_ne_zero (hu i) h3

theorem passAt_update (A : Fin T → Party U R Z) (acc : (Fin T → U × R) → ℝ≥0∞) (hkf : KeyFree A acc)
    (u : Fin T → U) (hu : ∀ i, u i ∈ (A i).key.support) (j : Fin T) (a : U) (ha : a ∈ (A j).key.support)
    (z : Fin T → Z) : passAt A acc (update u j a) z = passAt A acc u z := by
  obtain ⟨y₀, hy₀⟩ := (A j).state.support_nonempty
  unfold passAt
  conv_lhs => rw [tsum_split j y₀]
  conv_rhs => rw [tsum_split j y₀]
  refine tsum_congr fun x => ?_
  split_ifs with hx
  · have hsplit : ∀ (v : Fin T → U) (y : U × R), (∏ i, (A i).cut (v i) (z i) (update x j y i))
        = (A j).cut (v j) (z j) y * ∏ i ∈ univ.erase j, (A i).cut (v i) (z i) (x i) := by
      intro v y
      rw [← mul_prod_erase univ _ (mem_univ j), update_self]
      congr 1
      refine prod_congr rfl fun i hi => ?_
      rw [update_of_ne (ne_of_mem_erase hi)]
    simp_rw [hsplit]
    have hrest : ∏ i ∈ univ.erase j, (A i).cut (update u j a i) (z i) (x i)
        = ∏ i ∈ univ.erase j, (A i).cut (u i) (z i) (x i) :=
      prod_congr rfl fun i hi => by rw [update_of_ne (ne_of_mem_erase hi)]
    rw [hrest, update_self]
    set C := ∏ i ∈ univ.erase j, (A i).cut (u i) (z i) (x i) with hCdef
    by_cases hC : C = 0
    · simp [hC]
    · have hposs : Possible A x := by
        intro i
        by_cases hij : i = j
        · subst hij; rw [hx]; exact hy₀
        · have hci : (A i).cut (u i) (z i) (x i) ≠ 0 := fun h0 =>
            hC (prod_eq_zero (mem_erase.2 ⟨hij, mem_univ i⟩) h0)
          exact (possible_of_cut A hu hci).1
      obtain ⟨G, hG⟩ := hkf j x hposs
      have e1 : ∀ b, ∑' y, (A j).cut b (z j) y * C * acc (update x j y)
          = C * (A j).shown (fun y => acc (update x j y)) b (z j) := by
        intro b
        rw [← Party.tsum_cut, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun y => ?_
        ring
      rw [e1, e1, hG a ha, hG (u j) (hu j)]
  · rfl

theorem passAt_le_shown (A : Fin T → Party U R Z) (acc : (Fin T → U × R) → ℝ≥0∞) (hacc : ∀ x, acc x ≤ 1)
    (u : Fin T → U) (z : Fin T → Z) : passAt A acc u z ≤ ∏ i, (A i).shown 1 (u i) (z i) := by
  calc passAt A acc u z ≤ ∑' x, ∏ i, (A i).cut (u i) (z i) (x i) :=
        ENNReal.tsum_le_tsum fun x => by simpa using mul_le_mul_of_nonneg_left (hacc x) zero_le
    _ = ∏ i, ∑' y, (A i).cut (u i) (z i) y := tsum_pi_prod _
    _ = _ := by
      refine prod_congr rfl fun i _ => ?_
      rw [← Party.tsum_cut]; simp

theorem envelope_le_one (A : Party U R Z) (z : Z) : A.envelope z ≤ 1 := by
  obtain ⟨u, hu⟩ := A.key.support_nonempty
  exact (A.envelope_le z u hu).trans (A.shown_one_le u z)

theorem passAt_le_mixed (A : Fin T → Party U R Z) (acc : (Fin T → U × R) → ℝ≥0∞) (hacc : ∀ x, acc x ≤ 1)
    (hkf : KeyFree A acc) (z : Fin T → Z) (s : Finset (Fin T)) :
    ∀ u : Fin T → U, (∀ i, u i ∈ (A i).key.support) →
      passAt A acc u z ≤ ∏ i, (if i ∈ s then (A i).envelope (z i) else (A i).shown 1 (u i) (z i)) := by
  induction s using Finset.induction_on with
  | empty => intro u _; simpa using passAt_le_shown A acc hacc u z
  | @insert k s hk ih =>
    intro u hu
    set D := ∏ i ∈ univ.erase k, (if i ∈ s then (A i).envelope (z i) else (A i).shown 1 (u i) (z i)) with hDdef
    have hD1 : D ≤ 1 := prod_le_one' fun i _ => by
      split_ifs
      · exact envelope_le_one _ _
      · exact Party.shown_one_le _ _ _
    have hD : ∀ a ∈ (A k).key.support, passAt A acc u z ≤ (A k).shown 1 a (z k) * D := by
      intro a ha
      have hu' : ∀ i, update u k a i ∈ (A i).key.support := by
        intro i
        by_cases h : i = k
        · subst h; simpa using ha
        · rw [update_of_ne h]; exact hu i
      have h1 := ih (update u k a) hu'
      rw [passAt_update A acc hkf u hu k a ha z, ← mul_prod_erase univ _ (mem_univ k)] at h1
      simp only [hk, if_false, update_self] at h1
      refine h1.trans (le_of_eq ?_)
      congr 1
      refine prod_congr rfl fun i hi => ?_
      rw [update_of_ne (ne_of_mem_erase hi)]
    have hne : Nonempty (A k).key.support := (A k).key.support_nonempty.to_subtype
    have hinf : passAt A acc u z ≤ (A k).envelope (z k) * D := by
      unfold Party.envelope
      rw [ENNReal.iInf_mul (fun h => absurd (h ▸ hD1) (by simp))]
      exact le_iInf fun a => hD a.1 a.2
    rw [← mul_prod_erase univ _ (mem_univ k)]
    simp only [mem_insert, true_or, if_true]
    refine hinf.trans (le_of_eq ?_)
    congr 1
    refine prod_congr rfl fun i hi => ?_
    simp [ne_of_mem_erase hi]

theorem passAt_le_env (A : Fin T → Party U R Z) (acc : (Fin T → U × R) → ℝ≥0∞) (hacc : ∀ x, acc x ≤ 1)
    (hkf : KeyFree A acc) (u : Fin T → U) (hu : ∀ i, u i ∈ (A i).key.support) (z : Fin T → Z) :
    passAt A acc u z ≤ ∏ i, (A i).envelope (z i) := by
  simpa using passAt_le_mixed A acc hacc hkf z univ u hu

theorem passAt_out (A : Fin T → Party U R Z) (acc : (Fin T → U × R) → ℝ≥0∞) (V : Set (Fin T → Z))
    (hl : Lands A acc V) (u : Fin T → U) (hu : ∀ i, u i ∈ (A i).key.support) (z : Fin T → Z) (hz : z ∉ V) :
    passAt A acc u z = 0 := by
  refine ENNReal.tsum_eq_zero.2 fun x => ?_
  by_cases hc : ∏ i, (A i).cut (u i) (z i) (x i) = 0
  · rw [hc, zero_mul]
  · have hci : ∀ i, (A i).cut (u i) (z i) (x i) ≠ 0 := fun i h0 => hc (prod_eq_zero (mem_univ i) h0)
    have hposs : Possible A x := fun i => (possible_of_cut A hu (hci i)).1
    have hresp : responses A x = z := funext fun i => (possible_of_cut A hu (hci i)).2
    by_cases ha : acc x = 0
    · rw [ha, mul_zero]
    · exact absurd (hresp ▸ hl x hposs ha) hz

theorem key_mass_one (A : Fin T → Party U R Z) : ∑' u : Fin T → U, ∏ i, (A i).key (u i) = 1 := by
  rw [tsum_pi_prod (fun i a => (A i).key a)]
  simp [PMF.tsum_coe]

theorem key_prod_zero (A : Fin T → Party U R Z) (u : Fin T → U) (hu : ¬ ∀ i, u i ∈ (A i).key.support) :
    ∏ i, (A i).key (u i) = 0 := by
  push Not at hu
  obtain ⟨i, hi⟩ := hu
  exact prod_eq_zero (mem_univ i) (by simpa [PMF.mem_support_iff] using hi)

theorem local_bound (A : Fin T → Party U R Z) (V : Set (Fin T → Z)) (acc : (Fin T → U × R) → ℝ≥0∞)
    (hacc : ∀ x, acc x ≤ 1) (hkf : KeyFree A acc) (hl : Lands A acc V) : passRate A acc ≤ ceiling A V := by
  rw [passRate_eq]
  have h1 : ∀ u : Fin T → U, (∏ i, (A i).key (u i)) * ∑' z, passAt A acc u z
      ≤ (∏ i, (A i).key (u i)) * ceiling A V := by
    intro u
    by_cases hu : ∀ i, u i ∈ (A i).key.support
    · refine mul_le_mul_of_nonneg_left (ENNReal.tsum_le_tsum fun z => ?_) zero_le
      split_ifs with hz
      · exact passAt_le_env A acc hacc hkf u hu z
      · exact (passAt_out A acc V hl u hu z hz).le
    · rw [key_prod_zero A u hu, zero_mul, zero_mul]
  calc _ ≤ ∑' u : Fin T → U, (∏ i, (A i).key (u i)) * ceiling A V := ENNReal.tsum_le_tsum h1
    _ = ceiling A V := by rw [ENNReal.tsum_mul_right, key_mass_one, one_mul]

/-! ## The local test -/

theorem min_div_mul (e s : ℝ≥0∞) (hes : e ≤ s) (hs : s ≤ 1) : min 1 (e / s) * s = e := by
  by_cases h0 : s = 0
  · subst h0; simp [le_zero_iff.1 hes]
  · have hst : s ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hs
    rw [min_eq_right (ENNReal.div_le_of_le_mul (by simpa using hes)), ENNReal.div_mul_cancel h0 hst]

theorem shown_bestBit (A : Party U R Z) (ψ : ℝ≥0∞) (u : U) (hu : u ∈ A.key.support) (z : Z) :
    A.shown (fun y => ψ * A.bestBit y) u z = ψ * A.envelope z := by
  have h : ∀ r, (if A.resp u r = z then A.nonce u r * (ψ * A.bestBit (u, r)) else 0)
      = ψ * min 1 (A.envelope z / A.shown 1 u z) *
          (if A.resp u r = z then A.nonce u r * (1 : U × R → ℝ≥0∞) (u, r) else 0) := by
    intro r
    split_ifs with hr
    · simp only [Party.bestBit, hr, Pi.one_apply, mul_one]; ring
    · simp
  calc A.shown (fun y => ψ * A.bestBit y) u z
        = ∑' r, ψ * min 1 (A.envelope z / A.shown 1 u z) *
            (if A.resp u r = z then A.nonce u r * (1 : U × R → ℝ≥0∞) (u, r) else 0) := tsum_congr h
    _ = ψ * (min 1 (A.envelope z / A.shown 1 u z) * A.shown 1 u z) := by
        rw [ENNReal.tsum_mul_left, mul_assoc]; rfl
    _ = ψ * A.envelope z := by rw [min_div_mul _ _ (A.envelope_le z u hu) (A.shown_one_le u z)]

theorem responses_update (A : Fin T → Party U R Z) (x : Fin T → U × R) (j : Fin T) (y : U × R) :
    responses A (update x j y) = update (responses A x) j ((A j).resp y.1 y.2) := by
  funext i
  by_cases h : i = j
  · subst h; simp [responses]
  · simp [responses, update_of_ne h]

theorem localTest_le (A : Fin T → Party U R Z) (V : Set (Fin T → Z)) (x : Fin T → U × R) : localTest A V x ≤ 1 := by
  unfold localTest
  split_ifs
  · exact prod_le_one' fun i _ => min_le_left _ _
  · exact zero_le_one

theorem localTest_update (A : Fin T → Party U R Z) (V : Set (Fin T → Z)) (x : Fin T → U × R) (j : Fin T)
    (y : U × R) : localTest A V (update x j y) = (if update (responses A x) j ((A j).resp y.1 y.2) ∈ V then
      ∏ i ∈ univ.erase j, (A i).bestBit (x i) else 0) * (A j).bestBit y := by
  unfold localTest
  rw [responses_update]
  split_ifs
  · rw [← mul_prod_erase univ _ (mem_univ j), update_self, mul_comm]
    congr 1
    exact prod_congr rfl fun i hi => by rw [update_of_ne (ne_of_mem_erase hi)]
  · rw [zero_mul]

theorem localTest_keyFree (A : Fin T → Party U R Z) (V : Set (Fin T → Z)) : KeyFree A (localTest A V) := by
  intro j x _
  let K : Z → ℝ≥0∞ := fun z => if update (responses A x) j z ∈ V then ∏ i ∈ univ.erase j, (A i).bestBit (x i) else 0
  refine ⟨fun z => K z * (A j).envelope z, fun u hu => funext fun z => ?_⟩
  rw [← shown_bestBit (A j) (K z) u hu z]
  unfold Party.shown
  refine tsum_congr fun r => ?_
  split_ifs with hr
  · simp only
    rw [localTest_update]
    simp only [K, hr]
  · rfl

theorem localTest_lands (A : Fin T → Party U R Z) (V : Set (Fin T → Z)) : Lands A (localTest A V) V := by
  intro x _ h
  unfold localTest at h
  split_ifs at h with hv
  · exact hv
  · exact absurd rfl h

theorem passAt_local (A : Fin T → Party U R Z) (V : Set (Fin T → Z)) (u : Fin T → U)
    (hu : ∀ i, u i ∈ (A i).key.support) (z : Fin T → Z) :
    passAt A (localTest A V) u z = if z ∈ V then ∏ i, (A i).envelope (z i) else 0 := by
  unfold passAt
  have h : ∀ x, (∏ i, (A i).cut (u i) (z i) (x i)) * localTest A V x
      = (if z ∈ V then 1 else 0) * ∏ i, ((A i).cut (u i) (z i) (x i) * (A i).bestBit (x i)) := by
    intro x
    by_cases hc : ∏ i, (A i).cut (u i) (z i) (x i) = 0
    · rw [hc, zero_mul, prod_mul_distrib, hc, zero_mul, mul_zero]
    · have hci : ∀ i, (A i).cut (u i) (z i) (x i) ≠ 0 := fun i h0 => hc (prod_eq_zero (mem_univ i) h0)
      have hresp : responses A x = z := funext fun i => (possible_of_cut A hu (hci i)).2
      unfold localTest
      rw [hresp, prod_mul_distrib]
      split_ifs <;> simp
  rw [tsum_congr h, ENNReal.tsum_mul_left, tsum_pi_prod (fun i y => (A i).cut (u i) (z i) y * (A i).bestBit y)]
  have h2 : ∀ i, ∑' y, (A i).cut (u i) (z i) y * (A i).bestBit y = (A i).envelope (z i) := by
    intro i
    rw [Party.tsum_cut]
    simpa using shown_bestBit (A i) 1 (u i) (hu i) (z i)
  simp_rw [h2]
  split_ifs <;> simp

theorem local_attains (A : Fin T → Party U R Z) (V : Set (Fin T → Z)) :
    passRate A (localTest A V) = ceiling A V := by
  rw [passRate_eq]
  have h1 : ∀ u : Fin T → U, (∏ i, (A i).key (u i)) * ∑' z, passAt A (localTest A V) u z
      = (∏ i, (A i).key (u i)) * ceiling A V := by
    intro u
    by_cases hu : ∀ i, u i ∈ (A i).key.support
    · congr 1
      exact tsum_congr fun z => passAt_local A V u hu z
    · rw [key_prod_zero A u hu, zero_mul, zero_mul]
  rw [tsum_congr h1, ENNReal.tsum_mul_right, key_mass_one, one_mul]

theorem localIsBest_holds : LocalIsBest := fun _ _ _ _ A V =>
  ⟨fun acc hacc hkf hl => local_bound A V acc hacc hkf hl, localTest_le A V, localTest_keyFree A V,
    localTest_lands A V, local_attains A V⟩

theorem ceilingProduct_holds : CeilingProduct := by
  intro U R Z T A
  unfold ceiling
  simp only [Set.mem_univ, if_true]
  exact tsum_pi_prod (fun i z => (A i).envelope z)

end LowerBounds.Reject
