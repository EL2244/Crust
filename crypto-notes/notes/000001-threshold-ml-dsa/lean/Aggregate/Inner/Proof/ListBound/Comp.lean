import Aggregate.Inner.Proof.ListBound.Elim

namespace Aggregate.Circuit.ListBound
open Polynomial

theorem coeff_uZ {F ι : Type*} [Field F] (u : ℕ → ι → F) (l : ℕ) (x : ι) {j : ℕ} (hj : j ≤ l) :
    (uZ u l x).coeff j = u j x := by
  unfold uZ
  rw [finsetSum_coeff, Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    rw [coeff_C_mul_X_pow, if_neg (Ne.symm hk)]
  · intro h
    exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le hj)) h

theorem line_count {F ι : Type*} [Field F] [Fintype ι] (ω : ι → F) (hω : Function.Injective ω)
    (D l : ℕ) (u : ℕ → ι → F) (p : F → F[X]) (S : F → Finset ι) (Z : Finset F)
    (J : Finset ι) (hJ : D + 1 ≤ J.card)
    (hp : ∀ z ∈ Z, (p z).natDegree ≤ D)
    (hagree : ∀ z ∈ Z, ∀ x ∈ S z, (p z).eval (ω x) = (uZ u l x).eval z)
    (hexc : ∀ z ∈ Z, ¬ ∀ j ≤ l, InCode ω D (S z) (u j))
    (hJa : ∀ z ∈ Z, ∀ x ∈ J, (p z).eval (ω x) = (uZ u l x).eval z) :
    Z.card ≤ l * (Fintype.card ι - (D + 1)) := by
  classical
  obtain ⟨J', hJ'J, hJ'⟩ := Finset.exists_subset_card_eq hJ
  have hinj : Set.InjOn ω J' := hω.injOn
  let v : ℕ → F[X] := fun j => Lagrange.interpolate J' ω (u j)
  have hvdeg : ∀ j, (v j).natDegree ≤ D := by
    intro j
    have h1 : (v j).degree < J'.card := Lagrange.degree_interpolate_lt _ hinj
    rw [hJ'] at h1
    by_cases h0 : v j = 0
    · simp [h0]
    · have := (natDegree_lt_iff_degree_lt h0).2 h1
      omega
  have hvev : ∀ j, ∀ x ∈ J', (v j).eval (ω x) = u j x := fun j x hx =>
    Lagrange.eval_interpolate_at_node _ hinj hx
  let T : Finset ι := Finset.univ.filter fun x => ∀ j ≤ l, (v j).eval (ω x) = u j x
  have hJ'T : J' ⊆ T := fun x hx => by
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
    exact fun j _ => hvev j x hx
  let e : ι → F[X] := fun x => uZ (fun j y => u j y - (v j).eval (ω y)) l x
  have he0 : ∀ x ∈ Tᶜ, e x ≠ 0 := by
    intro x hx h0
    rw [Finset.mem_compl] at hx
    apply hx
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
    intro j hj
    have := coeff_uZ (fun j y => u j y - (v j).eval (ω y)) l x hj
    rw [show uZ (fun j y => u j y - (v j).eval (ω y)) l x = 0 from h0, coeff_zero] at this
    exact (sub_eq_zero.1 this.symm).symm
  have hsub : Z ⊆ Tᶜ.biUnion fun x => (e x).roots.toFinset := by
    intro z hz
    let pz : F[X] := ∑ j ∈ Finset.range (l + 1), C (z ^ j) * v j
    have hpzdeg : pz.natDegree ≤ D :=
      natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_C_mul_le _ _).trans (hvdeg j)
    have hpzev : ∀ x, pz.eval (ω x) = ∑ j ∈ Finset.range (l + 1), z ^ j * (v j).eval (ω x) := by
      intro x
      simp only [pz, eval_finsetSum, eval_mul, eval_C]
    have heq : p z = pz := by
      refine Polynomial.eq_of_degrees_lt_of_eval_index_eq J' hinj ?_ ?_ ?_
      · rw [hJ']
        exact (degree_le_of_natDegree_le (hp z hz)).trans_lt (by exact_mod_cast Nat.lt_succ_self D)
      · rw [hJ']
        exact (degree_le_of_natDegree_le hpzdeg).trans_lt (by exact_mod_cast Nat.lt_succ_self D)
      · intro x hx
        rw [hJa z hz x (hJ'J hx), hpzev, eval_uZ]
        exact Finset.sum_congr rfl fun j _ => by rw [hvev j x hx]
    have hex : ∃ x ∈ S z, x ∉ T := by
      by_contra hcon
      push Not at hcon
      apply hexc z hz
      intro j hj
      refine ⟨v j, hvdeg j, fun x hx => ?_⟩
      have := hcon x hx
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact this j hj
    obtain ⟨x, hxS, hxT⟩ := hex
    have hxT' : x ∈ Tᶜ := Finset.mem_compl.2 hxT
    rw [Finset.mem_biUnion]
    refine ⟨x, hxT', ?_⟩
    rw [Multiset.mem_toFinset, mem_roots (he0 x hxT'), IsRoot.def]
    have h1 := hagree z hz x hxS
    rw [heq, hpzev, eval_uZ] at h1
    simp only [e, eval_uZ, mul_sub, Finset.sum_sub_distrib]
    rw [h1, sub_self]
  calc Z.card ≤ (Tᶜ.biUnion fun x => (e x).roots.toFinset).card := Finset.card_le_card hsub
    _ ≤ ∑ x ∈ Tᶜ, ((e x).roots.toFinset).card := Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ Tᶜ, l := Finset.sum_le_sum fun x _ =>
        (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (natDegree_uZ_le _ _ _))
    _ = Tᶜ.card * l := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ l * (Fintype.card ι - (D + 1)) := by
        rw [mul_comm, Finset.card_compl]
        have := Finset.card_le_card hJ'T
        exact Nat.mul_le_mul_left _ (by omega)

theorem common_zero_count {F : Type*} [Field F] (f g : F[X][X]) (hf : Irreducible f)
    (hd : 0 < f.natDegree) (hg : ¬ f ∣ g) (w : F → F) (Z : Finset F)
    (h1 : ∀ z ∈ Z, evalEval z (w z) f = 0) (h2 : ∀ z ∈ Z, evalEval z (w z) g = 0) :
    Z.card ≤ g.natDegree * degZ f + f.natDegree * degZ g := by
  classical
  obtain ⟨r, hr0, hrd, a, c, e⟩ := elim f g hf hd hg
  have hsub : Z ⊆ r.roots.toFinset := by
    intro z hz
    rw [Multiset.mem_toFinset, mem_roots hr0, IsRoot.def]
    have := congrArg (evalEval z (w z)) e
    rw [evalEval_add, evalEval_mul, evalEval_mul, h1 z hz, h2 z hz, evalEval_C] at this
    simpa using this.symm
  exact (Finset.card_le_card hsub).trans
    ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans hrd))

theorem one_component {F ι : Type*} [Field F] [Fintype ι] (ω : ι → F) (hω : Function.Injective ω)
    (D A l : ℕ) (hDA : D < A) (hAn : A ≤ Fintype.card ι) (u : ℕ → ι → F)
    (dW dZ : ℕ) (G : ι → F[X][X]) (hGW : ∀ x, (G x).natDegree ≤ dW) (hGZ : ∀ x, degZ (G x) ≤ dZ)
    (p : F → F[X]) (S : F → Finset ι) (w : F → F) (f : F[X][X]) (Z : Finset F)
    (hf : Irreducible f) (hd : 0 < f.natDegree)
    (hS : ∀ z ∈ Z, A ≤ (S z).card) (hp : ∀ z ∈ Z, (p z).natDegree ≤ D)
    (hagree : ∀ z ∈ Z, ∀ x ∈ S z, (p z).eval (ω x) = (uZ u l x).eval z)
    (hexc : ∀ z ∈ Z, ¬ ∀ j ≤ l, InCode ω D (S z) (u j))
    (hG : ∀ z ∈ Z, ∀ x, evalEval z (w z) (G x) = 0 ↔ (p z).eval (ω x) = (uZ u l x).eval z)
    (hR : ∀ z ∈ Z, evalEval z (w z) f = 0) :
    (Z.card : ℚ) ≤ l * ((Fintype.card ι : ℚ) - D - 1) * f.natDegree
      + ((Fintype.card ι : ℚ) - D) / ((A : ℚ) - D) * (f.natDegree * dZ + degZ f * dW) := by
  classical
  have hDA' : (D : ℚ) < A := by exact_mod_cast hDA
  have hAn' : (A : ℚ) ≤ Fintype.card ι := by exact_mod_cast hAn
  have hD1 : (D : ℚ) + 1 ≤ A := by exact_mod_cast hDA
  have hc1 : (0 : ℚ) ≤ l * ((Fintype.card ι : ℚ) - D - 1) :=
    mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have hc2 : (0 : ℚ) ≤ ((Fintype.card ι : ℚ) - D) / ((A : ℚ) - D) :=
    div_nonneg (by linarith) (by linarith)
  have hΔ : (0 : ℚ) ≤ (f.natDegree * dZ + degZ f * dW : ℚ) := by positivity
  let J : Finset ι := Finset.univ.filter fun x => f ∣ G x
  by_cases hJ : D + 1 ≤ J.card
  · have h := line_count ω hω D l u p S Z J hJ hp hagree hexc (by
      intro z hz x hx
      rw [← hG z hz x]
      have hdvd : f ∣ G x := by simpa [J] using hx
      have := evalEval_dvd z (w z) hdvd
      rw [hR z hz] at this
      exact zero_dvd_iff.1 this)
    have h' : (Z.card : ℚ) ≤ l * ((Fintype.card ι : ℚ) - D - 1) := by
      have hle : D + 1 ≤ Fintype.card ι := by omega
      have : ((l * (Fintype.card ι - (D + 1)) : ℕ) : ℚ) = l * ((Fintype.card ι : ℚ) - D - 1) := by
        push_cast [Nat.cast_sub hle]; ring
      rw [← this]; exact_mod_cast h
    have hd' : (1 : ℚ) ≤ f.natDegree := by exact_mod_cast hd
    nlinarith [mul_nonneg hc2 hΔ, mul_le_mul_of_nonneg_left hd' hc1]
  · have hJD : J.card ≤ D := by omega
    have key : Z.card * (A - J.card) ≤ Jᶜ.card * (dW * degZ f + f.natDegree * dZ) := by
      refine Finset.card_mul_le_card_mul
        (fun z x => (p z).eval (ω x) = (uZ u l x).eval z) ?_ ?_
      · intro z hz
        have hsub : S z \ J ⊆ Jᶜ.bipartiteAbove
            (fun z x => (p z).eval (ω x) = (uZ u l x).eval z) z := by
          intro x hx
          rw [Finset.mem_sdiff] at hx
          rw [Finset.mem_bipartiteAbove]
          exact ⟨Finset.mem_compl.2 hx.2, hagree z hz x hx.1⟩
        have h1 := Finset.card_le_card hsub
        have h2 := Finset.le_card_sdiff J (S z)
        have h3 := hS z hz
        omega
      · intro x hx
        have hnd : ¬ f ∣ G x := by simpa [J] using hx
        refine (common_zero_count f (G x) hf hd hnd w _ ?_ ?_).trans ?_
        · intro z hz
          exact hR z ((Finset.mem_bipartiteBelow _).1 hz).1
        · intro z hz
          have := (Finset.mem_bipartiteBelow _).1 hz
          exact (hG z this.1 x).2 this.2
        · exact Nat.add_le_add (Nat.mul_le_mul_right _ (hGW x)) (Nat.mul_le_mul_left _ (hGZ x))
    rw [Finset.card_compl] at key
    have hJA : J.card ≤ A := by omega
    have hJn : J.card ≤ Fintype.card ι := by omega
    have key' : (Z.card : ℚ) * ((A : ℚ) - J.card)
        ≤ ((Fintype.card ι : ℚ) - J.card) * (f.natDegree * dZ + degZ f * dW) := by
      have := (Nat.cast_le (α := ℚ)).2 key
      push_cast [Nat.cast_sub hJA, Nat.cast_sub hJn] at this
      linarith
    have hJD' : (J.card : ℚ) ≤ D := by exact_mod_cast hJD
    have hratio : ((Fintype.card ι : ℚ) - J.card) / ((A : ℚ) - J.card)
        ≤ ((Fintype.card ι : ℚ) - D) / ((A : ℚ) - D) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith [mul_nonneg (sub_nonneg.2 hAn') (sub_nonneg.2 hJD')]
    have h1 : (Z.card : ℚ) ≤ ((Fintype.card ι : ℚ) - J.card) / ((A : ℚ) - J.card)
        * (f.natDegree * dZ + degZ f * dW) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
      exact key'
    have h2 := mul_le_mul_of_nonneg_right hratio hΔ
    have h3 : (0 : ℚ) ≤ l * ((Fintype.card ι : ℚ) - D - 1) * f.natDegree :=
      mul_nonneg hc1 (Nat.cast_nonneg _)
    linarith

theorem components {F ι : Type*} [Field F] [Fintype ι] (ω : ι → F) (hω : Function.Injective ω)
    (D A l : ℕ) (hDA : D < A) (hAn : A ≤ Fintype.card ι) (u : ℕ → ι → F)
    (dW dZ : ℕ) (G : ι → F[X][X]) (hGW : ∀ x, (G x).natDegree ≤ dW) (hGZ : ∀ x, degZ (G x) ≤ dZ)
    (p : F → F[X]) (S : F → Finset ι) (w : F → F) (R₀ : F[X][X]) (Z : Finset F)
    (hS : ∀ z ∈ Z, A ≤ (S z).card) (hp : ∀ z ∈ Z, (p z).natDegree ≤ D)
    (hagree : ∀ z ∈ Z, ∀ x ∈ S z, (p z).eval (ω x) = (uZ u l x).eval z)
    (hexc : ∀ z ∈ Z, ¬ ∀ j ≤ l, InCode ω D (S z) (u j))
    (hG : ∀ z ∈ Z, ∀ x, evalEval z (w z) (G x) = 0 ↔ (p z).eval (ω x) = (uZ u l x).eval z)
    (hR : ∀ z ∈ Z, evalEval z (w z) R₀ = 0) (hR' : ∀ z ∈ Z, R₀.map (evalRingHom z) ≠ 0) :
    (Z.card : ℚ) ≤ l * ((Fintype.card ι : ℚ) - D - 1) * R₀.natDegree
      + ((Fintype.card ι : ℚ) - D) / ((A : ℚ) - D) * (R₀.natDegree * dZ + degZ R₀ * dW) := by
  classical
  have hDA' : (D : ℚ) < A := by exact_mod_cast hDA
  have hAn' : (A : ℚ) ≤ Fintype.card ι := by exact_mod_cast hAn
  have hD1 : (D : ℚ) + 1 ≤ A := by exact_mod_cast hDA
  have hc1 : (0 : ℚ) ≤ l * ((Fintype.card ι : ℚ) - D - 1) :=
    mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have hc2 : (0 : ℚ) ≤ ((Fintype.card ι : ℚ) - D) / ((A : ℚ) - D) :=
    div_nonneg (by linarith) (by linarith)
  have hempty : ∀ (R : F[X][X]), (((∅ : Finset F).card : ℕ) : ℚ)
      ≤ l * ((Fintype.card ι : ℚ) - D - 1) * R.natDegree
      + ((Fintype.card ι : ℚ) - D) / ((A : ℚ) - D) * (R.natDegree * dZ + degZ R * dW) := by
    intro R
    rw [Finset.card_empty, Nat.cast_zero]
    exact add_nonneg (mul_nonneg hc1 (Nat.cast_nonneg _)) (mul_nonneg hc2 (by positivity))
  suffices H : ∀ (R : F[X][X]) (Y : Finset F), Y ⊆ Z → (∀ z ∈ Y, evalEval z (w z) R = 0) →
      (∀ z ∈ Y, R.map (evalRingHom z) ≠ 0) →
      (Y.card : ℚ) ≤ l * ((Fintype.card ι : ℚ) - D - 1) * R.natDegree
      + ((Fintype.card ι : ℚ) - D) / ((A : ℚ) - D) * (R.natDegree * dZ + degZ R * dW) from
    H R₀ Z subset_rfl hR hR'
  intro R
  induction R using WfDvdMonoid.induction_on_irreducible with
  | zero =>
    intro Y _ _ h2
    have : Y = ∅ := Finset.eq_empty_of_forall_notMem fun z hz => h2 z hz (Polynomial.map_zero _)
    rw [this]; exact hempty 0
  | unit R hu =>
    intro Y _ h1 _
    have : Y = ∅ := Finset.eq_empty_of_forall_notMem fun z hz =>
      (hu.map (evalEvalRingHom z (w z))).ne_zero (h1 z hz)
    rw [this]; exact hempty R
  | mul a i ha hi ih =>
    intro Y hY h1 h2
    let Y1 := Y.filter fun z => evalEval z (w z) i = 0
    let Y2 := Y.filter fun z => ¬ evalEval z (w z) i = 0
    have hcard : (Y.card : ℚ) = Y1.card + Y2.card := by
      have := Finset.card_filter_add_card_filter_not (s := Y) (fun z => evalEval z (w z) i = 0)
      exact_mod_cast this.symm
    have hY1 : Y1 ⊆ Y := Finset.filter_subset _ _
    have hY2 : Y2 ⊆ Y := Finset.filter_subset _ _
    have hmul : ∀ z ∈ Y, i.map (evalRingHom z) ≠ 0 ∧ a.map (evalRingHom z) ≠ 0 := by
      intro z hz
      have := h2 z hz
      rw [Polynomial.map_mul] at this
      exact mul_ne_zero_iff.1 this
    have b2 := ih Y2 (hY2.trans hY) (by
      intro z hz
      have hz' := Finset.mem_filter.1 hz
      have := h1 z hz'.1
      rw [evalEval_mul] at this
      exact (mul_eq_zero.1 this).resolve_left hz'.2) (fun z hz => (hmul z (hY2 hz)).2)
    have b1 : (Y1.card : ℚ) ≤ l * ((Fintype.card ι : ℚ) - D - 1) * i.natDegree
        + ((Fintype.card ι : ℚ) - D) / ((A : ℚ) - D) * (i.natDegree * dZ + degZ i * dW) := by
      rcases Nat.eq_zero_or_pos i.natDegree with h0 | hpos
      · have : Y1 = ∅ := Finset.eq_empty_of_forall_notMem fun z hz => by
          have hz' := Finset.mem_filter.1 hz
          have hc := eq_C_of_natDegree_eq_zero h0
          have hv := hz'.2
          rw [hc, evalEval_C] at hv
          apply (hmul z hz'.1).1
          rw [hc, map_C, coe_evalRingHom, hv, C_0]
        rw [this]; exact hempty i
      · have hsub : Y1 ⊆ Z := hY1.trans hY
        exact one_component ω hω D A l hDA hAn u dW dZ G hGW hGZ p S w i Y1 hi hpos
          (fun z hz => hS z (hsub hz)) (fun z hz => hp z (hsub hz))
          (fun z hz => hagree z (hsub hz)) (fun z hz => hexc z (hsub hz))
          (fun z hz => hG z (hsub hz)) (fun z hz => (Finset.mem_filter.1 hz).2)
    rw [natDegree_mul hi.ne_zero ha, degZ_mul hi.ne_zero ha, hcard]
    push_cast
    linarith

end Aggregate.Circuit.ListBound
