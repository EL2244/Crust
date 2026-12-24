import LowDegreePcd.SystematicFamilies
/-! Probabilities over the oracle, and joint uniformity. The oracle is a uniform linear map f : Φ → Y. -/
open Finset Classical
noncomputable section
namespace LowDegreeOracle

section prob
variable {Ω : Type*} [Fintype Ω]
/-- uniform probability -/
def P (A : Ω → Prop) : ℝ := ((univ.filter A).card : ℝ) / Fintype.card Ω

lemma P_nonneg (A : Ω → Prop) : 0 ≤ P A := by unfold P; positivity
lemma P_mono {A B : Ω → Prop} (h : ∀ ω, A ω → B ω) : P A ≤ P B := by
  unfold P
  gcongr with x
  exact h x
lemma P_eq_sum (A : Ω → Prop) : P A = (∑ ω, if A ω then (1:ℝ) else 0) / Fintype.card Ω := by
  unfold P; simp
lemma P_le_one (A : Ω → Prop) : P A ≤ 1 := by
  unfold P
  exact div_le_one_of_le₀ (by exact_mod_cast card_filter_le _ _) (by positivity)
lemma P_split (A B : Ω → Prop) : P A = P (fun ω => A ω ∧ B ω) + P (fun ω => A ω ∧ ¬ B ω) := by
  simp only [P_eq_sum]; rw [← add_div, ← sum_add_distrib]; congr 1
  refine sum_congr rfl fun ω _ => ?_
  by_cases hA : A ω <;> by_cases hB : B ω <;> simp [hA, hB]
lemma P_or (A B : Ω → Prop) : P (fun ω => A ω ∨ B ω) ≤ P A + P B := by
  rw [P_split _ A]
  exact add_le_add (P_mono fun _ h => h.2) (P_mono fun _ h => h.1.resolve_left h.2)
lemma P_false : P (fun _ : Ω => False) = 0 := by simp [P]
lemma P_exists {ι : Type*} (I : Finset ι) (A : ι → Ω → Prop) :
    P (fun ω => ∃ i ∈ I, A i ω) ≤ ∑ i ∈ I, P (A i) := by
  induction I using Finset.induction_on with
  | empty => simp [P]
  | insert a s ha ih =>
    rw [sum_insert ha]
    refine le_trans (P_mono ?_) ((P_or (A a) _).trans (add_le_add le_rfl ih))
    intro ω ⟨i, hi, h⟩
    rcases mem_insert.1 hi with rfl | hi
    · exact Or.inl h
    · exact Or.inr ⟨i, hi, h⟩
lemma P_equiv {Ω' : Type*} [Fintype Ω'] (σ : Ω ≃ Ω') (A : Ω' → Prop) : P (fun ω => A (σ ω)) = P A := by
  simp only [P_eq_sum]
  rw [Fintype.card_congr σ, Equiv.sum_comp σ (fun ω => if A ω then (1:ℝ) else 0)]

end prob

variable {F Φ Y : Type*} [Field F] [AddCommGroup Φ] [Module F Φ] [AddCommGroup Y] [Module F Y]

def Agree (U : Submodule F Φ) (f g : Φ →ₗ[F] Y) : Prop := ∀ u ∈ U, f u = g u
lemma Agree.mono {U U' : Submodule F Φ} {f g : Φ →ₗ[F] Y} (h : Agree U' f g) (hU : U ≤ U') : Agree U f g :=
  fun u hu => h u (hU hu)

/-- independent modulo U -/
def IndepMod {ι : Type*} [Fintype ι] (U : Submodule F Φ) (φ : ι → Φ) : Prop :=
  ∀ c : ι → F, ∑ i, c i • φ i ∈ U → c = 0

lemma exists_shift {ι : Type*} [Fintype ι] (U : Submodule F Φ) (φ : ι → Φ) (h : IndepMod U φ)
    (y : ι → Y) : ∃ g : Φ →ₗ[F] Y, (∀ u ∈ U, g u = 0) ∧ ∀ i, g (φ i) = y i := by
  have li : LinearIndependent F (fun i => U.mkQ (φ i)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have : U.mkQ (∑ i, c i • φ i) = 0 := by simpa [map_sum] using hc
    exact congrFun (h c ((Submodule.Quotient.mk_eq_zero U).1 this)) i
  obtain ⟨g, hg⟩ := LinearMap.exists_extend ((Module.Basis.span li).constr F y)
  refine ⟨g ∘ₗ U.mkQ, fun u hu => ?_, fun i => ?_⟩
  · simp [(Submodule.Quotient.mk_eq_zero U).2 hu]
  · have := LinearMap.congr_fun hg (Module.Basis.span li i)
    rw [Module.Basis.constr_basis, LinearMap.comp_apply, Submodule.subtype_apply,
      Module.Basis.span_apply] at this
    exact this

variable [Fintype (Φ →ₗ[F] Y)] [Fintype Y]

/-- **Adaptive form of joint_uniform.** On an event G, the subspace U, the functionals φ and the set Bad are
functions of f|U(f), and φ is independent mod U. Then f∘φ lands in Bad with conditional
probability at most the density of Bad. -/
theorem master {ι : Type*} [Fintype ι] [DecidableEq ι] (G : (Φ →ₗ[F] Y) → Prop)
    (U : (Φ →ₗ[F] Y) → Submodule F Φ) (φ : (Φ →ₗ[F] Y) → ι → Φ)
    (Bad : (Φ →ₗ[F] Y) → (ι → Y) → Prop) (ε : ℝ)
    (meas : ∀ f g, G f → Agree (U f) f g → G g ∧ U g = U f ∧ φ g = φ f ∧ ∀ y, Bad f y → Bad g y)
    (ind : ∀ f, G f → IndepMod (U f) (φ f)) (den : ∀ f, G f → P (Bad f) ≤ ε) :
    P (fun f => G f ∧ Bad f (fun i => f (φ f i))) ≤ ε * P G := by
  have ex : ∀ (U : Submodule F Φ) (φ : ι → Φ) (y : ι → Y), ∃ g : Φ →ₗ[F] Y,
      IndepMod U φ → (∀ u ∈ U, g u = 0) ∧ ∀ i, g (φ i) = y i := by
    intro U φ y
    by_cases h : IndepMod U φ
    · obtain ⟨g, hg⟩ := exists_shift U φ h y; exact ⟨g, fun _ => hg⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose s hs using ex
  set Ev := univ.filter fun f => G f ∧ Bad f (fun i => f (φ f i)) with hE
  let B : Finset ((Φ →ₗ[F] Y) × (ι → Y)) := univ.filter fun q => G q.1 ∧ Bad q.1 q.2
  have ag : ∀ f y, G f → Agree (U f) f (f + s (U f) (φ f) y) := fun f y hf u hu => by
    simp [(hs _ _ y (ind f hf)).1 u hu]
  have h1 : (Ev ×ˢ (univ : Finset (ι → Y))).card ≤ B.card := by
    apply card_le_card_of_injOn
      (fun q => (q.1 + s (U q.1) (φ q.1) q.2, fun i => q.1 (φ q.1 i)))
    · intro q hq
      obtain ⟨a, b⟩ := (mem_filter.1 (mem_product.1 (mem_coe.1 hq)).1).2
      have m := meas _ _ a (ag _ q.2 a)
      exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, m.1, m.2.2.2 _ b⟩)
    · intro q hq q' hq' e
      have a := (mem_filter.1 (mem_product.1 (mem_coe.1 hq)).1).2.1
      have a' := (mem_filter.1 (mem_product.1 (mem_coe.1 hq')).1).2.1
      have m := meas _ _ a (ag _ q.2 a)
      have m' := meas _ _ a' (ag _ q'.2 a')
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      have eU : U q.1 = U q'.1 := by rw [← m.2.1, ← m'.2.1, e1]
      have eφ : φ q.1 = φ q'.1 := by rw [← m.2.2.1, ← m'.2.2.1, e1]
      have e3 : q.2 = q'.2 := by
        funext i
        have x := LinearMap.congr_fun e1 (φ q.1 i)
        have y := congrFun e2 i
        simp only [LinearMap.add_apply] at x y
        rw [(hs _ _ q.2 (ind _ a)).2 i, y, eφ, (hs _ _ q'.2 (ind _ a')).2 i] at x
        exact add_left_cancel x
      rw [eU, eφ, e3] at e1
      exact Prod.ext (add_right_cancel e1) e3
  have h3 : (0:ℝ) < Fintype.card (ι → Y) := by exact_mod_cast Fintype.card_pos
  have h2 : (B.card : ℝ) ≤ ∑ _f ∈ univ.filter G, ε * Fintype.card (ι → Y) := by
    rw [card_eq_sum_card_fiberwise (f := Prod.fst) (s := B) (t := univ.filter G)
      (fun q hq => mem_coe.2 (mem_filter.2 ⟨mem_univ _, (mem_filter.1 (mem_coe.1 hq)).2.1⟩))]
    push_cast
    refine sum_le_sum fun f hf => ?_
    have d := den f (mem_filter.1 hf).2
    unfold P at d
    rw [div_le_iff₀ h3] at d
    refine le_trans ?_ d
    norm_cast
    apply card_le_card_of_injOn Prod.snd
    · intro q hq
      obtain ⟨a, b⟩ := mem_filter.1 (mem_coe.1 hq)
      have := (mem_filter.1 a).2.2
      rw [b] at this
      exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, this⟩)
    · intro q hq q' hq' e
      exact Prod.ext ((mem_filter.1 (mem_coe.1 hq)).2.trans (mem_filter.1 (mem_coe.1 hq')).2.symm) e
  rw [card_product, card_univ] at h1
  have h1' : (Ev.card : ℝ) * Fintype.card (ι → Y) ≤ B.card := by exact_mod_cast h1
  rw [sum_const, nsmul_eq_mul] at h2
  have : (Ev.card : ℝ) ≤ ε * (univ.filter G).card := le_of_mul_le_mul_right (by nlinarith) h3
  unfold P
  rw [← mul_div_assoc]
  gcongr
  convert this

/-- one functional -/
theorem master1 (G : (Φ →ₗ[F] Y) → Prop)
    (U : (Φ →ₗ[F] Y) → Submodule F Φ) (φ : (Φ →ₗ[F] Y) → Φ)
    (Bad : (Φ →ₗ[F] Y) → Y → Prop) (ε : ℝ)
    (meas : ∀ f g, G f → Agree (U f) f g → G g ∧ U g = U f ∧ φ g = φ f ∧ ∀ y, Bad f y → Bad g y)
    (ind : ∀ f, G f → φ f ∉ U f) (den : ∀ f, G f → P (Bad f) ≤ ε) :
    P (fun f => G f ∧ Bad f (f (φ f))) ≤ ε * P G := by
  refine master (ι := Unit) G U (fun f _ => φ f) (fun f y => Bad f (y ())) ε ?_ ?_ ?_
  · intro f g hf h
    obtain ⟨a, b, c, d⟩ := meas f g hf h
    exact ⟨a, b, by rw [c], fun y => d _⟩
  · intro f hf c hc
    funext i
    by_contra hne
    apply ind f hf
    simp only [univ_unique, sum_singleton] at hc
    exact (Submodule.smul_mem_iff _ hne).1 hc
  · intro f hf
    rw [← P_equiv (Equiv.funUnique Unit Y).symm]
    exact den f hf

/-- **joint_uniform, exact form**: jointly uniform given G. -/
theorem joint_uniform {ι : Type*} [Fintype ι] [DecidableEq ι] (G : (Φ →ₗ[F] Y) → Prop)
    (U : (Φ →ₗ[F] Y) → Submodule F Φ) (φ : (Φ →ₗ[F] Y) → ι → Φ)
    (meas : ∀ f g, G f → Agree (U f) f g → G g ∧ U g = U f ∧ φ g = φ f)
    (ind : ∀ f, G f → IndepMod (U f) (φ f)) (y : ι → Y) :
    P (fun f => G f ∧ (fun i => f (φ f i)) = y) = P G / Fintype.card (ι → Y) := by
  have h3 : (0:ℝ) < Fintype.card (ι → Y) := by exact_mod_cast Fintype.card_pos
  have m : ∀ (B : (ι → Y) → Prop), P (fun f => G f ∧ B (fun i => f (φ f i))) ≤ P B * P G := fun B =>
    master G U φ (fun _ => B) _ (fun f g a b => let ⟨x, y, z⟩ := meas f g a b; ⟨x, y, z, fun _ h => h⟩)
      ind (fun _ _ => le_rfl)
  have a := m (fun z => z = y)
  have b := m (fun z => ¬ z = y)
  have c := P_split G (fun f => (fun i => f (φ f i)) = y)
  have d := P_split (fun _ : ι → Y => True) (fun z => z = y)
  have e1 : P (fun _ : ι → Y => True) = 1 := by
    unfold P; rw [filter_true, card_univ, div_self h3.ne']
  have e2 : P (fun z : ι → Y => z = y) = 1 / Fintype.card (ι → Y) := by
    unfold P; congr 1; norm_cast; rw [card_eq_one]; exact ⟨y, by ext; simp⟩
  simp only [true_and] at d
  have : P (fun z : ι → Y => ¬ z = y) = 1 - P (fun z : ι → Y => z = y) := by linarith
  rw [this] at b
  rw [div_eq_mul_one_div, ← e2]
  nlinarith

omit [Fintype (Φ →ₗ[F] Y)] [Fintype Y]
variable [Module.Finite F Φ] {W : Type*}

/-- independent short combinations of points that lie in U number at most dim U -/
theorem disjoint_support_indep {e : W → Φ} {K : ℕ} (he : Sys F e K) (U : Submodule F Φ) (d b : ℕ)
    (hU : Module.finrank F U ≤ d) (hK : (d+1) * b ≤ K) {ι : Type*} (I : Finset ι) (v : ι → W →₀ F)
    (hb : ∀ i ∈ I, (v i).support.card ≤ b) (hv : ∀ i ∈ I, Finsupp.linearCombination F e (v i) ∈ U)
    (li : ∀ J ⊆ I, ∀ c : ι → F, ∑ i ∈ J, c i • v i = 0 → ∀ i ∈ J, c i = 0) : I.card ≤ d := by
  by_contra hlt
  obtain ⟨J, hJ, hc⟩ := exists_subset_card_eq (n := d+1) (s := I) (by omega)
  have : LinearIndependent F (fun i : J => (⟨_, hv i.1 (hJ i.2)⟩ : U)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc0 i
    let c' : ι → F := fun i => if h : i ∈ J then c ⟨i, h⟩ else 0
    have z : ∑ i ∈ J, c' i • v i = 0 := by
      apply he
      · refine le_trans (card_le_card (Finsupp.support_finsetSum)) (card_biUnion_le.trans ?_)
        refine le_trans (sum_le_sum (g := fun _ => b) fun i hi =>
          (card_le_card Finsupp.support_smul).trans (hb i (hJ hi))) ?_
        simpa [hc] using hK
      · have := congrArg U.subtype hc0
        simp only [map_sum, map_smul, map_zero, Submodule.subtype_apply] at this
        rw [map_sum, ← sum_attach, ← this]
        refine sum_congr rfl fun i _ => ?_
        simp [c']
    simpa [c'] using li J hJ c' z i.1 i.2
  have := this.fintype_card_le_finrank
  simp [hc] at this
  omega

/-- **disjoint_support_bound.** For e with Sys F e K, U holds at most d ≥ dim U nonzero combinations of e with pairwise disjoint supports of size at most b, when (d+1)·b ≤ K. -/
theorem disjoint_support_bound {e : W → Φ} {K : ℕ} (he : Sys F e K) (U : Submodule F Φ) (d b : ℕ)
    (hU : Module.finrank F U ≤ d) (hK : (d+1) * b ≤ K) {ι : Type*} (I : Finset ι) (v : ι → W →₀ F)
    (hb : ∀ i ∈ I, (v i).support.card ≤ b) (hv : ∀ i ∈ I, Finsupp.linearCombination F e (v i) ∈ U)
    (h0 : ∀ i ∈ I, v i ≠ 0)
    (dj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ w, v i w ≠ 0 → v j w = 0) : I.card ≤ d := by
  refine disjoint_support_indep he U d b hU hK I v hb hv fun J hJ c hc i hi => ?_
  obtain ⟨w, hw⟩ := Finsupp.ne_iff.1 (h0 i (hJ hi))
  have := DFunLike.congr_fun hc w
  rw [Finsupp.finsetSum_apply, sum_eq_single i] at this
  · simpa [show v i w ≠ 0 from hw] using this
  · intro j hj hne
    simp [dj i (hJ hi) j (hJ hj) hne.symm w hw]
  · intro h; exact absurd hi h
end LowDegreeOracle
#print axioms LowDegreeOracle.master
#print axioms LowDegreeOracle.joint_uniform
#print axioms LowDegreeOracle.disjoint_support_bound
