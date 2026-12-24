import QuantumLocator.QuantumLocator
import QuantumLocator.BadLabelWeight
/-! Lemma 10 as one property of sets B and offsets ψ on polynomial oracles, and Lemma 12(iv) from it. -/
open Finset Classical Module MvPolynomial
noncomputable section
namespace LowDegreeOracle.Stair.QuantumLocator
variable {K σ Z : Type*} [Field K] [Fintype σ] [AddCommGroup Z] [Module K Z] {V : Submodule K (MvPolynomial σ K)}
/-- e lies in ⟨J⟩: it reads a polynomial of V only at the points of J. -/
def Reads (J : Finset (σ → K)) (e : V →ₗ[K] Z) : Prop := ∀ p : V, (∀ z ∈ J, eval z p.1 = 0) → e p = 0
/-- The points of J off the cube. -/
def offCube (J : Finset (σ → K)) : Finset (σ → K) := J.filter fun z => ∀ w, pt K w ≠ z
/-- Lemma 10 for labels on V with values in Z; V' holds the polynomials q that define R'(J) = locR V' (pt K) J. -/
structure Locates (V V' : Submodule K (MvPolynomial σ K)) (ι n0 : ℕ) (B : (V →ₗ[K] Z) → Finset (σ → Bool))
    (ψ : (V →ₗ[K] Z) → (σ → Bool) → Z) : Prop where
  room : ∀ q ∈ V', ∀ w, q * eqp K w ∈ V
  start : B 0 = ∅ ∧ ψ 0 = 0
  tied : ∀ φ φ', (∀ p : V, (∀ w, eval (pt K w) p.1 = 0) → φ p = φ' p) → B φ = B φ'
  L0 : ∀ φ (γ : (σ → Bool) → Z), ∀ w ∉ B φ, ψ (φ + ∑ v, (pev V (pt K v)).smulRight (γ v)) w = ψ φ w + γ w
  L1 : ∀ φ A J, Reads A φ → (offCube (A ∪ J)).card ≤ n0 → ∃ B', ∀ e, Reads J e → B (φ + e) ⊆ B' ∧
    B'.card ≤ (B (φ + e)).card + ((J \ offCube J).card + ι * (offCube J).card) ∧ ∀ w ∉ B', ψ (φ + e) w = ψ φ w
  L2 : ∀ φ J e, Reads J e → ∀ w ∉ locR V' (pt K) J, w ∉ B φ → w ∉ B (φ + e) → ψ (φ + e) w = ψ φ w

theorem psi_congr {F R W : Type*} [Field F] [CommRing R] [Algebra F R] [Module F Z] {s : Setting F R W} {φ φ' : R →ₗ[F] Z}
    (h : ∀ p ∈ s.V, φ p = φ' p) (w : W) : psi s φ w = psi s φ' w := by
  by_cases c : ∃ q, InI s φ q ∧ s.ev w q = 1
  · obtain ⟨q, a, c⟩ := c
    rw [psi_eq a c, psi_eq (inI_congr (fun p x _ => h p x) a) c, h _ (s.hV q a.1 _ (s.h0 w))]
  · rw [psi, psi, dif_neg c, dif_neg fun ⟨q, a, d⟩ => c ⟨q, inI_congr (fun p x _ => (h p x).symm) a, d⟩]
theorem pt_inj : Function.Injective (pt K : (σ → Bool) → σ → K) := fun w w' e => by
  have := eval_eqp (F := K) w' w
  rw [e, eval_eqp, if_pos rfl] at this
  by_contra n; simp [n] at this
theorem locates (s : Setting K (MvPolynomial σ K) (σ → Bool)) [FiniteDimensional K s.A] [FiniteDimensional K s.A']
    (ev : ∀ w, s.ev w = aeval (pt K w)) (room : ∀ q ∈ s.A', ∀ w, q * eqp K w ∈ s.V)
    (h2 : ∀ w, ∀ q ∈ s.A, ∀ r ∈ s.A', q * r * s.eq w ∈ s.Wd) {ι N : ℕ} (b : Piv K (fun w => dl s (s.ev w)) ι N) :
    ∃ (B : (s.V →ₗ[K] Z) → _) (ψ : _), ∀ n0, (∀ U : Submodule K (Dual K s.A), finrank K U ≤ n0 → finrank K U ≤ N) →
      Locates s.V s.A' ι n0 B ψ := by
  obtain ⟨π, hπ⟩ := s.V.subtype.exists_leftInverse_of_injective s.V.ker_subtype
  have pr : ∀ p (h : p ∈ s.V), π p = ⟨p, h⟩ := fun p h => LinearMap.congr_fun hπ ⟨p, h⟩
  let pv : (σ → K) → MvPolynomial σ K →ₐ[K] K := fun z => aeval z
  let cu : Finset (σ → K) → Finset (σ → Bool) := fun J => univ.filter fun w => pt K w ∈ J
  have rd : ∀ {J J' : Finset (σ → K)} {e : s.V →ₗ[K] Z}, Reads J e → offCube J ⊆ J' → InE s (idl pv J') (cu J) (e ∘ₗ π) :=
    fun {J J' e} h sub p hp a c => by
      simp only [idl, Submodule.mem_iInf, RingHom.mem_ker] at a
      rw [LinearMap.comp_apply, pr p hp]
      refine h _ fun z hz => ?_
      by_cases o : ∀ w, pt K w ≠ z
      · simpa [pv, aeval_eq_eval] using a z (sub (mem_filter.2 ⟨hz, o⟩))
      · push Not at o; obtain ⟨w, rfl⟩ := o
        simpa [ev, aeval_eq_eval] using c w (by simpa [cu] using hz)
  let C : Submodule K (Dual K s.A) → Finset (σ → Bool) := fun T => if finrank K T ≤ N then b.B T else univ
  let B : (s.V →ₗ[K] Z) → Finset (σ → Bool) := fun φ => C (U s (φ ∘ₗ π))
  have out : ∀ {φ w}, w ∉ B φ → finrank K (U s (φ ∘ₗ π)) ≤ N ∧ w ∉ b.B (U s (φ ∘ₗ π)) := fun {φ w} h => by
    simp only [B, C] at h; split_ifs at h with c
    exacts [⟨c, h⟩, absurd (mem_univ w) h]
  refine ⟨B, fun φ => psi s (φ ∘ₗ π), fun n0 hn => ⟨room, ⟨?_, ?_⟩, fun φ φ' h => ?_, fun φ γ w hw => ?_, fun φ A J hA c => ?_,
    fun φ J e he w hw n n' => ?_⟩⟩
  · simp only [B, LinearMap.zero_comp, U_zero.1]
    simp [C, b.bot]
  · simp only [LinearMap.zero_comp, U_zero.2]
  · simp only [B, U_congr (s := s) (φ := φ ∘ₗ π) (φ' := φ' ∘ₗ π) fun p hp z => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, pr p hp]; exact h _ fun w => by simpa [ev, aeval_eq_eval] using z w]
  · rw [← (locator_shift b γ (out hw).1).2 w (out hw).2]
    exact psi_congr (fun p hp => by simp [pr p hp, ev, aeval_eq_eval]) w
  · have s1 : offCube A ⊆ offCube (A ∪ J) := filter_subset_filter _ subset_union_left
    have s2 : offCube J ⊆ offCube (A ∪ J) := filter_subset_filter _ subset_union_right
    have d : finrank K (Up s pv (φ ∘ₗ π) (offCube J)) ≤ N := hn _ (by
      have a := Up_le (φ := 0) (rd hA s1)
      have e := Up_dim (s := s) (pv := pv) (φ := (0 : _ →ₗ[K] Z)) (Jo := offCube (A ∪ J))
      rw [zero_add] at a
      rw [U_zero.1, finrank_bot, zero_add] at e
      exact (Submodule.finrank_mono (le_trans (sup_le_sup_left (Submodule.span_mono (coe_subset.2 (image_subset_image s2))) _) a)).trans
        (e.trans c))
    refine ⟨b.B (Up s pv (φ ∘ₗ π) (offCube J)) ∪ cu J, fun e he => ?_⟩
    obtain ⟨x0, x1, x2, x3, -⟩ := locator_coset b (rd he subset_rfl) d
    have : B (φ + e) = b.B (U s (φ ∘ₗ π + e ∘ₗ π)) := by
      simp only [B, LinearMap.add_comp]
      refine if_pos ((Submodule.finrank_mono (x0 ▸ le_sup_left)).trans d)
    have k : (cu J).card ≤ (J \ offCube J).card := card_le_card_of_injOn (pt K) (fun w hw =>
      mem_coe.2 (mem_sdiff.2 ⟨(mem_filter.1 hw).2, fun m => (mem_filter.1 m).2 w rfl⟩)) pt_inj.injOn
    rw [this]
    exact ⟨by convert x1, by convert x2.trans (add_le_add le_rfl (add_le_add k le_rfl)), fun w hw => x3 w (by convert hw)⟩
  · obtain ⟨a, r, rA, r1, r0⟩ := locR_kill _ hw
    have o := out n'
    rw [LinearMap.add_comp] at o ⊢
    exact locator_kill b (h2 w) (rd he subset_rfl) (by simpa [cu] using a) rA
      (fun z hz => by simpa [pv, aeval_eq_eval] using r0 z (mem_filter.1 hz).1 (mem_filter.1 hz).2) (by simpa [ev, aeval_eq_eval] using r1)
      (out n).1 o.1 (out n).2 o.2

variable {A : Type*} [Fintype A]
/-- The character of the label φ, on tuples f of polynomials. -/
def chr (θ : AddChar K ℂ) (φ : V →ₗ[K] A → K) : AddChar (A → V) ℂ where
  toFun f := θ (∑ j, φ (f j) j)
  map_zero_eq_one' := by simp
  map_add_eq_mul' f g := by simp [sum_add_distrib, AddChar.map_add_eq_mul]
/-- The values of f on a family of points. -/
def vals {T : Type*} (x : T → σ → K) (f : A → V) : T → A → K := fun t j => eval (x t) (f j).1
def van (V : Submodule K (MvPolynomial σ K)) (J : Finset (σ → K)) : Submodule K (A → V) where
  carrier := {f | ∀ z ∈ J, ∀ j, eval z (f j).1 = 0}
  zero_mem' := by simp
  add_mem' a c z hz j := by simp [a z hz j, c z hz j]
  smul_mem' c f a z hz j := by simp [smul_eval, a z hz j]
theorem chr_van {θ : AddChar K ℂ} (hθ : θ ≠ 1) {φ φ' : V →ₗ[K] A → K} {J} :
    (∀ n : (van (A := A) V J).toAddSubgroup, chr θ φ n.1 = chr θ φ' n.1) ↔ Reads J (φ' - φ) := by
  refine ⟨fun h p hp => funext fun j => by_contra fun n => hθ (AddChar.ext _ _ fun x => ?_), fun h n => congrArg θ (sum_congr rfl fun j _ =>
    (congrFun (sub_eq_zero.1 (h (n.1 j) fun z hz => n.2 z hz j)) j).symm)⟩
  have := h ⟨Pi.single j ((x / (φ' - φ) p j) • p), fun z hz i => by
    by_cases c : i = j
    · subst c; simp [smul_eval, hp z hz]
    · simp [c]⟩
  simp only [chr, AddChar.coe_mk] at this
  rw [sum_eq_single j (fun i _ c => by simp [c]) (by simp), sum_eq_single j (fun i _ c => by simp [c]) (by simp), Pi.single_eq_same] at this
  have e : φ' ((x / (φ' - φ) p j) • p) j = φ ((x / (φ' - φ) p j) • p) j + x := by
    rw [map_smul, map_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← sub_eq_iff_eq_add', ← mul_sub]
    exact div_mul_cancel₀ _ n
  rw [e, AddChar.map_add_eq_mul] at this
  exact (mul_eq_left₀ (AddChar.val_isUnit θ _).ne_zero).1 this.symm
theorem vals_add {T : Type*} (x : T → σ → K) (f n : A → V) : vals x (f + n) = vals x f + vals x n :=
  funext fun _ => funext fun _ => map_add (eval _) _ _
theorem vals_van {T : Type*} {x : T → σ → K} {J} (h : ∀ t, x t ∈ J) (f : A → V) {n : A → V} (a : n ∈ van V J) : vals x (f + n) = vals x f := by
  have a : ∀ z ∈ J, ∀ j, eval z (n j).1 = 0 := a
  funext t j; simp [vals, a _ (h t) j]
section
variable {J : Finset (σ → K)} {ξ : Finset (σ → Bool)} {p : ξ → V} (p0 : ∀ w, ∀ z ∈ J, eval z (p w).1 = 0)
  (p1 : ∀ w v, eval (pt K v) (p w).1 = if v = w then 1 else 0)
include p1 in
theorem comb_cube (y : ξ → K) (v : ξ) : eval (pt K v) (∑ w, y w • p w : V).1 = y v := by
  simp [smul_eval, p1, Subtype.val_inj]
include p0 in
theorem comb_off (y : ξ → K) : ∀ z ∈ J, eval z (∑ w, y w • p w : V).1 = 0 := fun z hz => by simp [smul_eval, p0 _ z hz]
include p0 p1
theorem Locates.same {V' : Submodule K (MvPolynomial σ K)} {ι n0 : ℕ} {B ψ} (h : Locates (Z := Z) V V' ι n0 B ψ)
    (hξ : ∀ w ∈ ξ, w ∉ locR V' (pt K) J) {φ φ'} (a : ∀ w ∈ ξ, w ∉ B φ ∧ ψ φ w = 0) (a' : ∀ w ∈ ξ, w ∉ B φ' ∧ ψ φ' w = 0)
    (k : Reads (J ∪ ξ.image (pt K)) (φ' - φ)) : Reads J (φ' - φ) := by
  obtain ⟨γ, g0, g1⟩ : ∃ γ : (σ → Bool) → Z, (∀ v ∉ ξ, γ v = 0) ∧ ∀ v : ξ, γ v = (φ' - φ) (p v) :=
    ⟨fun v => if m : v ∈ ξ then (φ' - φ) (p ⟨v, m⟩) else 0, fun v m => dif_neg m, fun v => dif_pos v.2⟩
  obtain ⟨t, ht⟩ : ∃ t, t = ∑ v, (pev V (pt K v)).smulRight (γ v) := ⟨_, rfl⟩
  have e : Reads J (φ' - φ - t) := fun q hq => by
    have := k (q - ∑ w : ξ, eval (pt K w) q.1 • p w) fun z hz => by
      rw [Submodule.coe_sub, map_sub]
      rcases mem_union.1 hz with hz | hz
      · rw [hq z hz, comb_off p0 _ z hz, sub_zero]
      · obtain ⟨v, m, rfl⟩ := mem_image.1 hz
        rw [comb_cube p1 _ ⟨v, m⟩, sub_self]
    rw [map_sub, map_sum] at this
    rw [LinearMap.sub_apply, ← this, ht, LinearMap.sum_apply, ← sum_subset (subset_univ ξ) fun v _ m => by simp [g0 v m], ← sum_coe_sort ξ]
    simp only [g1, map_smul, LinearMap.smulRight_apply, pev_apply]
  have g : γ = 0 := funext fun w => by
    by_cases m : w ∈ ξ
    swap; · exact g0 w m
    have tb : B (φ + (φ' - φ - t)) = B φ' := h.tied _ _ fun q z => by simp [ht, z]
    have l0 := h.L0 (φ + (φ' - φ - t)) γ w (tb ▸ (a' w m).1)
    rw [h.L2 φ J _ e w (hξ w m) (a w m).1 (tb ▸ (a' w m).1), (a w m).2, zero_add, ← ht, show φ + (φ' - φ - t) + t = φ' by abel, (a' w m).2] at l0
    exact l0.symm
  simpa [ht, g] using e
end
theorem Locates.fresh [Fintype K] [Fintype V] {V' : Submodule K (MvPolynomial σ K)} [FiniteDimensional K V'] {ι n0 : ℕ} {B ψ}
    (h : Locates (Z := A → K) V V' ι n0 B ψ) {θ : AddChar K ℂ} (hθ : θ ≠ 1) (J : Finset (σ → K)) (ξ : Finset (σ → Bool))
    (hξ : ∀ w ∈ ξ, w ∉ locR V' (pt K) J) (Bad : (J → A → K) → (ξ → A → K) → Prop) {ε : ℝ} (den : ∀ u, P (Bad u) ≤ ε)
    (Λ : Finset (V →ₗ[K] A → K)) (hΛ : ∀ φ ∈ Λ, ∀ w ∈ ξ, w ∉ B φ ∧ ψ φ w = 0) (c : (V →ₗ[K] A → K) → ℂ) :
    ∑ f, (if Bad (vals (↑) f) (vals (fun w => pt K w.1) f) then 1 else 0) * ‖∑ φ ∈ Λ, c φ * chr θ φ f‖ ^ 2
      ≤ ε * ∑ f, ‖∑ φ ∈ Λ, c φ * chr θ φ f‖ ^ 2 := by
  have : ∀ w : ξ, ∃ p : V, (∀ z ∈ J, eval z p.1 = 0) ∧ ∀ v, eval (pt K v) p.1 = if v = w then 1 else 0 := fun w => by
    obtain ⟨a, q, hq, q1, q0⟩ := locR_kill _ (hξ _ w.2)
    refine ⟨⟨_, h.room q hq w⟩, fun z hz => ?_, fun v => ?_⟩
    · by_cases o : ∀ v, pt K v ≠ z
      · simp [q0 z hz o]
      · push Not at o; obtain ⟨v, rfl⟩ := o
        simp [eval_eqp, show v ≠ w from fun e => a (e ▸ hz)]
    · by_cases e : v = w <;> simp [eval_eqp, e, q1]
  choose p p0 p1 using this
  have k := fun x y => BadLabelWeight.cell_bad_weight (G := A → V) (van V (J ∪ ξ.image (pt K))).toAddSubgroup (van V J).toAddSubgroup
    (fun f => Bad (vals (↑) f) (vals (fun w => pt K w.1) f)) ε x y Λ (chr θ) (fun φ a φ' a' k =>
      (chr_van hθ).2 (h.same p0 p1 hξ (hΛ φ a) (hΛ φ' a') ((chr_van hθ).1 k))) c
  refine k (fun f n => ?_) fun f => ?_
  · rw [vals_van (x := Subtype.val) (fun z : J => mem_union_left _ z.2) f n.2,
      vals_van (x := fun w : ξ => pt K w.1) (fun w => mem_union_right _ (mem_image_of_mem _ w.2)) f n.2]
  · refine le_trans (le_of_eq ?_) ((BadLabelWeight.coset_uniform (van (A := A) V J).toAddSubgroup
      (AddMonoidHom.mk' (vals fun w : ξ => pt K w.1) (vals_add _)) (fun y => ⟨fun j => ∑ w, y w j • p w,
        fun z hz j => comb_off p0 (fun w => y w j) z hz, ?_⟩) _ f).trans_le (den (vals (↑) f)))
    · refine congrArg P (funext fun n => ?_)
      rw [vals_van (x := Subtype.val) (fun z : J => z.2) f n.2, AddMonoidHom.mk'_apply]
    · funext v j; simp only [vals, AddMonoidHom.mk'_apply, comb_cube p1]
end LowDegreeOracle.Stair.QuantumLocator
