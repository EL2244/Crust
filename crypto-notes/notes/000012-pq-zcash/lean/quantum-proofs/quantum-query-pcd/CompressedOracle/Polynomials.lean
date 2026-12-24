import CompressedOracle.Picture
import QuantumLocator.PolynomialModels
/-! The picture of a polynomial oracle, from Lemma 10. -/
open Finset Classical Module MvPolynomial LowDegreeOracle LowDegreeOracle.Stair.QuantumLocator
noncomputable section
namespace QueryPcd
variable {K σ A : Type} [Field K] [Fintype K] [Fintype σ] [Fintype A] {V V' : Submodule K (MvPolynomial σ K)} [FiniteDimensional K V]
  [FiniteDimensional K V'] {ι n0 : ℕ} {B : (V →ₗ[K] A → K) → Finset (σ → Bool)} {ψ : (V →ₗ[K] A → K) → (σ → Bool) → A → K}
set_option linter.unusedSectionVars false
theorem dual_span {T : Type} [Fintype T] (N : Submodule K V) (L : T → Dual K V) (k : Dual K V)
    (h : ∀ p ∈ N, (∀ t, L t p = 0) → k p = 0) : ∃ a : T → K, ∀ p ∈ N, k p = ∑ t, a t * L t p := by
  have := mem_span_of_iInf_ker_le_ker (E := N) (L := fun t => L t ∘ₗ N.subtype) (K := k ∘ₗ N.subtype) fun p hp =>
    LinearMap.mem_ker.2 <| show k p.1 = 0 from h p.1 p.2 fun t => by simpa using (Submodule.mem_iInf _).1 hp t
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 this
  exact ⟨a, fun p hp => by simpa using (LinearMap.congr_fun ha ⟨p, hp⟩).symm⟩
/-- the label that reads the cube with coefficients γ -/
def cub (γ : (σ → Bool) → A → K) : V →ₗ[K] A → K := ∑ v, (pev V (pt K v)).smulRight (γ v)
def vanV (V : Submodule K (MvPolynomial σ K)) (J : Finset (σ → K)) : Submodule K V where
  carrier := {p | ∀ z ∈ J, eval z p.1 = 0}
  zero_mem' := by simp
  add_mem' a c z hz := by simp [a z hz, c z hz]
  smul_mem' c f a z hz := by simp [smul_eval, a z hz]
theorem split {J : Finset (σ → K)} {δ : V →ₗ[K] A → K} (h : Reads (J ∪ univ.image (pt K)) δ) : ∃ e γ, Reads J e ∧ δ = e + cub γ := by
  choose a ha using fun j => dual_span (vanV V J) (fun v => pev V (pt K v)) (LinearMap.proj j ∘ₗ δ) fun p hp z =>
    congrFun (h p fun x hx => (mem_union.1 hx).elim (hp x) fun hx => by
      obtain ⟨v, -, rfl⟩ := mem_image.1 hx; simpa using z v) j
  refine ⟨δ - cub fun v j => a j v, _, fun p hp => funext fun j => ?_, (sub_add_cancel _ _).symm⟩
  have := ha j p hp
  simp only [LinearMap.comp_apply, LinearMap.proj_apply] at this
  simp [cub, this, mul_comm]
theorem cub_delta (γ : (σ → Bool) → A → K) {w} {p : V} (h : ∀ v, eval (pt K v) p.1 = if v = w then 1 else 0) : cub γ p = γ w := by
  simp [cub, h]
theorem cub_van (γ : (σ → Bool) → A → K) {p : V} (h : ∀ v, eval (pt K v) p.1 = 0) : cub γ p = 0 := by simp [cub, h]
theorem orc_symm (f : Dual K V →ₗ[K] A → K) (l : Dual K V) (j) : l ((orc K V A).symm f j) = f l j := by
  conv_rhs => rw [← (orc K V A).apply_symm_apply f]
  rfl
theorem orc_eval (f : Dual K V →ₗ[K] A → K) (z j) : eval z ((orc K V A).symm f j).1 = f (pev V z) j := by rw [← orc_symm, pev_apply]
theorem chr_add (θ : AddChar K ℂ) (φ φ' : V →ₗ[K] A → K) (f) : chr θ (φ + φ') f = chr θ φ f * chr θ φ' f := by
  simp [chr, sum_add_distrib, AddChar.map_add_eq_mul]
instance : Fintype (V →ₗ[K] A → K) :=
  have : Finite V := Module.finite_of_finite K
  have : Finite (V →ₗ[K] A → K) := Finite.of_injective _ DFunLike.coe_injective
  Fintype.ofFinite _
variable (h : Locates (Z := A → K) V V' ι n0 B ψ) (one : 1 ∈ V')
def eqV (w : σ → Bool) : V := ⟨eqp K w, by simpa using h.room 1 one w⟩
/-- the offsets: ψ at untied points, the plain coordinate φ(eq_w) at tied ones -/
def offs (φ : V →ₗ[K] A → K) (w : σ → Bool) : A → K := if w ∈ B φ then φ (eqV h one w) else ψ φ w
/-- the labels with offsets 0, one for each c -/
def Base : Type := {φ : V →ₗ[K] A → K // offs h one φ = 0}
instance : Fintype (Base h one) := Subtype.fintype _
include h in
theorem B_cub (φ γ) : B (φ + cub γ) = B φ := h.tied _ _ fun p z => by simp [cub_van γ z]
theorem offs_cub (φ γ) : offs h one (φ + cub γ) = offs h one φ + γ := funext fun w => by
  simp only [offs, B_cub h, Pi.add_apply]
  split_ifs with c
  · rw [LinearMap.add_apply, cub_delta γ (w := w) fun v => by simp [eqV, eval_eqp]]
  · exact h.L0 φ γ w c
def base (φ : V →ₗ[K] A → K) : Base h one := ⟨φ + cub (-offs h one φ), by rw [offs_cub, add_neg_cancel]⟩
theorem base_eq {c c' : Base h one} {γ} (e : c'.1 = c.1 + cub γ) : c = c' := by
  have := offs_cub h one c.1 γ
  rw [← e, c'.2, c.2, zero_add] at this
  exact Subtype.ext (by rw [e, ← this]; simp [cub])
theorem psi0 {c : Base h one} {w} (n : w ∉ B c.1) : ψ c.1 w = 0 := by simpa [offs, n] using congrFun c.2 w
variable {θ : AddChar K ℂ} (hθ : θ ≠ 1)
def chF (θ : AddChar K ℂ) (φ : V →ₗ[K] A → K) : AddChar (Dual K V →ₗ[K] A → K) ℂ :=
  (chr θ φ).compAddMonoidHom (orc K V A).symm.toLinearMap.toAddMonoidHom
def rF (V : Submodule K (MvPolynomial σ K)) : (Dual K V →ₗ[K] A → K) →+ ((σ → Bool) → A → K) :=
  AddMonoidHom.mk' (fun f w => f (pev V (pt K w))) fun _ _ => rfl
theorem rF_apply (f : Dual K V →ₗ[K] A → K) (w) : rF V f w = f (pev V (pt K w)) := rfl
def vanF (V : Submodule K (MvPolynomial σ K)) (J : Finset (σ → K)) : AddSubgroup (Dual K V →ₗ[K] A → K) where
  carrier := {g | ∀ z ∈ J, g (pev V z) = 0}
  zero_mem' := by simp
  add_mem' a c z hz := by simp [a z hz, c z hz]
  neg_mem' a z hz := by simp [a z hz]
include hθ in
theorem near {J} {φ φ' : V →ₗ[K] A → K} (n : ∀ g ∈ vanF V J, rF V g = 0 → chF θ φ g = chF θ φ' g) :
    Reads (J ∪ univ.image (pt K)) (φ' - φ) := (chr_van hθ).1 fun ⟨v, hv⟩ => by
  have k : ∀ z ∈ J ∪ univ.image (pt K), orc K V A v (pev V z) = 0 := fun z hz => funext fun j => by
    rw [← orc_eval, LinearEquiv.symm_apply_apply]; exact hv z hz j
  simpa [chF] using n (orc K V A v) (fun z hz => k z (mem_union_left _ hz))
    (funext fun w => k _ (mem_union_right _ (mem_image_of_mem _ (mem_univ w))))
include hθ in
theorem near' {J} {φ φ' : V →ₗ[K] A → K} (n : ∀ g ∈ vanF V J, rF V g = 0 → chF θ φ g = chF θ φ' g) :
    ∃ e γ, Reads J e ∧ φ' = φ + e + cub γ := by
  obtain ⟨e, γ, a, b⟩ := split (near hθ n)
  exact ⟨e, γ, a, by rw [add_assoc, ← b, add_sub_cancel]⟩
theorem point {J w} {c c' : Base h one} {e γ} (a : Reads J e) (b : c'.1 = c.1 + e + cub γ) (n : w ∉ B c.1) (n' : w ∉ B c'.1)
    (s : ψ (c.1 + e) w = ψ c.1 w) (p : V) (p0 : ∀ z ∈ J, eval z p.1 = 0) (p1 : ∀ v, eval (pt K v) p.1 = if v = w then 1 else 0) (y) :
    ∃ g ∈ vanF V J, rF V g = @Pi.single _ (fun _ => A → K) _ (fun a b => propDecidable (a = b)) w y ∧ chF θ c.1 g = chF θ c'.1 g := by
  have g0 : γ w = 0 := by
    have := h.L0 (c.1 + e) γ w (by rwa [b, B_cub h] at n')
    rw [s, psi0 h one n, zero_add] at this
    exact this.symm.trans (by rw [← psi0 h one n', b]; rfl)
  have ev : ∀ z j, orc K V A (fun j => y j • p) (pev V z) j = y j * eval z p.1 := fun z j => by
    rw [← orc_eval, LinearEquiv.symm_apply_apply]; simp [smul_eval]
  refine ⟨orc K V A fun j => y j • p, fun z hz => funext fun j => by simp [ev, p0 z hz], funext fun v => funext fun j => ?_, ?_⟩
  · rw [rF_apply, ev, p1]; by_cases x : v = w <;> simp [x]
  · simp [chF, chr, b, a p p0, cub_delta γ p1, g0]
/-- the least set B⁺ -/
def Bplus (B : (V →ₗ[K] A → K) → Finset (σ → Bool)) (ψ : (V →ₗ[K] A → K) → (σ → Bool) → A → K) (J : Finset (σ → K))
    (φ : V →ₗ[K] A → K) : Finset (σ → Bool) := univ.filter fun w => ∃ e, Reads J e ∧ (w ∈ B (φ + e) ∨ ψ (φ + e) w ≠ ψ φ w)
theorem not_Bplus {J φ w} : w ∉ Bplus B ψ J φ ↔ ∀ e, Reads J e → w ∉ B (φ + e) ∧ ψ (φ + e) w = ψ φ w := by simp [Bplus]
include h in
theorem Bplus_sub {J φ e γ} (a : Reads J e) : Bplus B ψ J (φ + e + cub γ) ⊆ Bplus B ψ J φ := fun w => not_imp_not.1 fun n =>
  not_Bplus.2 fun e' a' => by
    have k := not_Bplus.1 n
    have s : Reads J (e + e') := fun p z => by simp [a p z, a' p z]
    rw [show φ + e + cub γ + e' = φ + (e + e') + cub γ by abel, B_cub h]
    exact ⟨(k _ s).1, (h.L0 _ γ w (k _ s).1).trans (by rw [(k _ s).2, ← (k _ a).2]; exact (h.L0 _ γ w (k _ a).1).symm)⟩
theorem off_union (S J : Finset (σ → K)) : #(offCube (S ∪ J)) ≤ #(offCube S) + #J := by
  rw [offCube, filter_union]
  exact (card_union_le _ _).trans (add_le_add le_rfl (card_filter_le _ _))
/-- The picture of a tuple of polynomials from V. -/
def polyPic (hθ : θ ≠ 1) (i1 : 1 ≤ ι) : Pic (Dual K V →ₗ[K] A → K) (σ → Bool) (A → K) (Base h one) (σ → K) where
  r := rF V
  onto H := ⟨orc K V A fun j => ∑ w, H w j • eqV h one w, funext fun v => funext fun j => by
    rw [rF_apply, ← orc_eval, LinearEquiv.symm_apply_apply]; simp [smul_eval, eqV, eval_eqp]⟩
  ch c := chF θ c.1
  orth c c' n := by
    obtain ⟨e, γ, a, b⟩ := near' hθ (J := ∅) fun g _ => n g
    obtain rfl : e = 0 := LinearMap.ext fun p => a p (by simp)
    exact base_eq h one (by rw [b, add_zero])
  compl g g0 z := by
    obtain ⟨l, hl⟩ := not_forall.1 fun k => g0 (LinearMap.ext k)
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hl
    obtain ⟨x, hx⟩ := not_forall.1 fun k => hθ (AddChar.ext _ _ k)
    let φ : V →ₗ[K] A → K := ((x / g l j) • l).smulRight (Pi.single j 1)
    have e : chF θ φ g = θ x := congrArg θ (by
      rw [sum_eq_single j (fun i _ n => by simp [φ, n]) (by simp)]
      simpa [φ, orc_symm] using div_mul_cancel₀ x hj)
    have cb : ∀ γ, chF θ (cub γ) g = 1 := fun γ => by
      have : ∀ i, cub γ ((orc K V A).symm g i) = 0 := fun i => cub_van γ fun v => by rw [orc_eval]; exact congrFun (congrFun z v) i
      simp [chF, chr, this]
    have inj : Function.Injective fun c : Base h one => base h one (c.1 + φ) := fun c c' k => by
      have := congrArg Subtype.val k
      refine base_eq h one (γ := -offs h one (c.1 + φ) + offs h one (c'.1 + φ)) ?_
      simp only [base, cub, Pi.add_apply, Pi.neg_apply, map_neg, map_add, ← LinearMap.smulRightₗ_apply, sum_add_distrib, sum_neg_distrib] at this ⊢
      linear_combination (norm := abel1) -this
    have s := (Finite.injective_iff_bijective.1 inj).sum_comp fun c : Base h one => chF θ c.1 g
    have m : ∀ a b : V →ₗ[K] A → K, chF θ (a + b) g = chF θ a g * chF θ b g := fun a b => chr_add θ a b _
    simp only [base, m, cb, e, mul_one, ← sum_mul] at s
    exact by_contra fun n => hx ((mul_eq_left₀ n).1 s)
  c0 := ⟨0, funext fun w => by simp [offs, h.start.1, h.start.2]⟩
  ch0 f := by simp [chF, chr]
  van := vanF V
  B c := B c.1
  B0 := h.start.1
  Bp J c := Bplus B ψ J c.1
  R' := locR V' (pt K)
  sub J c w hw := by_contra fun n => (not_Bplus.1 n 0 fun _ _ => rfl).1 (by rwa [add_zero])
  Bp_eq J c c' n := by
    obtain ⟨e, γ, a, b⟩ := near' hθ n
    obtain ⟨e', γ', a', b'⟩ := near' hθ fun g x y => (n g x y).symm
    exact Subset.antisymm (by rw [b']; exact Bplus_sub h a') (by rw [b]; exact Bplus_sub h a)
  loc J c c' n w hw y := by
    obtain ⟨e, γ, a, b⟩ := near' hθ n
    have k := not_Bplus.1 hw
    have n0 : w ∉ B c.1 := by simpa using (k 0 fun _ _ => rfl).1
    by_cases y0 : y = 0
    · exact ⟨0, zero_mem _, by simp [y0], by simp⟩
    have : ∃ p ∈ vanV V J, (∀ v : {v // v ≠ w}, pev V (pt K v) p = 0) ∧ pev V (pt K w) p ≠ 0 := by
      by_contra x
      push Not at x
      obtain ⟨t, ht⟩ := dual_span (vanV V J) (fun v : {v // v ≠ w} => pev V (pt K v)) _ x
      let γ : (σ → Bool) → A → K := fun v => if c : v = w then y else -t ⟨v, c⟩ • y
      have := (k (cub γ) fun p hp => by
        have := ht p hp
        rw [cub, LinearMap.sum_apply, Fintype.sum_eq_add_sum_subtype_ne _ w]
        simp only [γ, dif_pos, LinearMap.smulRight_apply, this, sum_smul, ← sum_add_distrib]
        exact sum_eq_zero fun v _ => by rw [dif_neg v.2, smul_smul, ← add_smul]; simp [mul_comm]).2
      rw [cub, h.L0 _ _ _ n0, add_eq_left] at this
      exact y0 (by simpa [γ] using this)
    obtain ⟨p, p0, p1, p2⟩ := this
    refine point h one a b n0 (by rw [b, B_cub h]; exact (k e a).1) (k e a).2 ((pev V (pt K w) p)⁻¹ • p)
      (Submodule.smul_mem _ _ p0) (fun v => ?_) y
    rw [← pev_apply, map_smul]
    split_ifs with x
    · rw [x]; exact inv_mul_cancel₀ p2
    · rw [p1 ⟨v, x⟩, smul_zero]
  far J c c' n w hw x x' y := by
    obtain ⟨e, γ, a, b⟩ := near' hθ n
    obtain ⟨o, q, hq, q1, q0⟩ := locR_kill _ hw
    refine point h one a b x x' (h.L2 _ J e a w hw x (by rwa [b, B_cub h] at x')) ⟨_, h.room q hq w⟩ (fun z hz => ?_) (fun v => ?_) y
    · by_cases u : ∀ v, pt K v ≠ z
      · simp [q0 z hz u]
      · push Not at u; obtain ⟨v, rfl⟩ := u
        simp [eval_eqp, show v ≠ w from fun e => o (e ▸ hz)]
    · by_cases e : v = w <;> simp [eval_eqp, e, q1]
  iota := ι
  iota_pos := i1
  n0 := n0
  uses j c := ∃ S, Reads S c.1 ∧ #(offCube S) ≤ j
  uses0 := ⟨∅, fun _ _ => rfl, by simp [offCube]⟩
  uses_mono _ _ _ l := fun ⟨S, a, b⟩ => ⟨S, a, b.trans l⟩
  uses_step J j c c' := fun ⟨S, a, b⟩ n => ⟨S ∪ J ∪ univ.image (pt K), fun p hp => by
      have := near hθ n p fun z hz => hp z (by rw [union_assoc]; exact mem_union_right _ hz)
      rwa [LinearMap.sub_apply, a p fun z hz => hp z (by simp [hz]), sub_zero] at this, by
      refine le_trans (card_le_card fun z hz => ?_) ((off_union S J).trans (add_le_add b le_rfl))
      obtain ⟨u, o⟩ := mem_filter.1 hz
      refine mem_filter.2 ⟨(mem_union.1 u).resolve_right fun k => ?_, o⟩
      obtain ⟨v, -, e⟩ := mem_image.1 k
      exact o v e⟩
  few J j c c' := fun ⟨S, s, t⟩ l n => by
    obtain ⟨e, γ, a, b⟩ := near' hθ n
    obtain ⟨B', k⟩ := h.L1 c.1 S J s ((off_union S J).trans (by omega))
    have sub : Bplus B ψ J c'.1 ⊆ B' := b ▸ (Bplus_sub h a).trans fun w => not_imp_not.1 fun o =>
      not_Bplus.2 fun e a => ⟨fun m => o ((k e a).1 m), (k e a).2.2 w o⟩
    have x := (k e a).2.1
    have u : #(J \ offCube J) + #(offCube J) = #J := card_sdiff_add_card_eq_card (filter_subset _ J)
    have := Nat.mul_le_mul_right #(J \ offCube J) i1
    suffices k : #(Bplus B ψ J c'.1 \ B c'.1) ≤ ι * #J by convert k
    refine (card_le_card (sdiff_subset_sdiff sub subset_rfl)).trans ?_
    rw [b, B_cub h, card_sdiff_of_subset (k e a).1, ← u, mul_add]
    omega
variable (i1 : 1 ≤ ι)
theorem polyPic_r (f w) : (polyPic h one hθ i1).r f w = f (pev V (pt K w)) := rfl
theorem polyPic_van (J g) : g ∈ (polyPic h one hθ i1).van J ↔ ∀ z ∈ J, g (pev V z) = 0 := Iff.rfl
theorem polyPic_R' : (polyPic h one hθ i1).R' = locR V' (pt K) := rfl
theorem polyPic_iota : (polyPic h one hθ i1).iota = ι := rfl
theorem polyPic_n0 : (polyPic h one hθ i1).n0 = n0 := rfl
end QueryPcd
