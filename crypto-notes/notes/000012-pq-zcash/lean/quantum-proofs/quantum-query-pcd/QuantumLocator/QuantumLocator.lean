import LowDegreePcd.PivotOffsets
import LowDegreePcd.GreedyMarginals
import LowDegreePcd.InformationSets
import LowDegreePcd.SlackLocator
/-! Lemma 10 (the quantum locator), in the individual-degree and total-degree models. -/
open Finset Classical Module
noncomputable section
namespace LowDegreeOracle.Stair.QuantumLocator
section piv
variable {F Φ W : Type*} [Field F] [AddCommGroup Φ] [Module F Φ] [Module.Finite F Φ]
/-- B(U): holds the points of U, monotone, growing by at most ι a dimension, up to dimension n0 -/
structure Piv (F : Type*) [Field F] [Module F Φ] (e : W → Φ) (ι n0 : ℕ) where
  B : Submodule F Φ → Finset W
  bot : B ⊥ = ∅
  mem : ∀ (U : Submodule F Φ) w, finrank F U ≤ n0 → e w ∈ U → w ∈ B U
  mono : ∀ U U' : Submodule F Φ, U ≤ U' → finrank F U' ≤ n0 → B U ⊆ B U'
  grow : ∀ U U' : Submodule F Φ, U ≤ U' → (B U').card + ι * finrank F U ≤ (B U).card + ι * finrank F U'
variable [Fintype W] [LinearOrder W] {e : W → Φ}
def pivLead (he : ∀ K, Sys F e K) (n0 : ℕ) : Piv F e 1 n0 :=
  have inj : Function.Injective (Fintype.linearCombination F e) :=
    (linearIndependent_iff.2 fun l => he _ l le_rfl).fintypeLinearCombination_injective
  have cd : ∀ U : Submodule F Φ, (RankRule.lead (U.comap (Fintype.linearCombination F e))).card =
      finrank F (U ⊓ LinearMap.range (Fintype.linearCombination F e) : Submodule F Φ) := fun U => by
    rw [RankRule.lead_card, (Submodule.equivMapOfInjective _ inj _).finrank_eq, Submodule.map_comap_eq, inf_comm]
  { B := fun U => RankRule.lead (U.comap (Fintype.linearCombination F e))
    bot := card_eq_zero.1 (by rw [cd, bot_inf_eq, finrank_bot])
    mem := fun U w _ h => RankRule.lead_single (by simpa using h)
    mono := fun _ _ h _ => RankRule.lead_mono (Submodule.comap_mono h)
    grow := fun U U' h => by simpa only [cd, one_mul] using GreedyMarginals.gap h _ }
def pivMarg {K n0 : ℕ} (he : Sys F e K) (hK : 4 * n0 + 1 ≤ K) : Piv F e 2 n0 :=
  have hI : ∀ Y Y' : Finset W, Y.card + Y'.card ≤ K → GreedyMarginals.sp (F := F) e Y ⊓ GreedyMarginals.sp e Y' ≤ GreedyMarginals.sp e (Y ∩ Y') := by
    rintro Y Y' h v ⟨a, b⟩
    obtain ⟨l, hl, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination F).1 a
    obtain ⟨l', hl', e'⟩ := (Finsupp.mem_span_image_iff_linearCombination F).1 b
    obtain rfl : l' = l := sub_eq_zero.1 (he _ ((card_le_card Finsupp.support_sub).trans ((card_union_le _ _).trans
      ((add_le_add (card_le_card (coe_subset.1 hl')) (card_le_card (coe_subset.1 hl))).trans (by omega))))
      (by rw [map_sub, e', sub_self]))
    exact (Finsupp.mem_span_image_iff_linearCombination F).2
      ⟨l', fun x hx => mem_coe.2 (mem_inter.2 ⟨hl hx, hl' hx⟩), rfl⟩
  { B := fun U => GreedyMarginals.B e U univ
    bot := card_eq_zero.1 (by
      have a := GreedyMarginals.B_card (e := e) (⊥ : Submodule F Φ) univ
      obtain ⟨Y, _, b⟩ := GreedyMarginals.ex_ht (e := e) (⊥ : Submodule F Φ) univ
      rw [b, GreedyMarginals.val, bot_inf_eq, finrank_bot] at a
      omega)
    mem := fun U w d h => GreedyMarginals.B_mem (mem_univ _) h fun Y c n m => by
      have := hI Y {w} (by simp; omega) ⟨m, Submodule.subset_span ⟨w, by simp, rfl⟩⟩
      rw [inter_singleton_of_notMem n] at this
      exact he.ne_zero (by omega) w (by simpa [GreedyMarginals.sp] using this)
    mono := fun U U' h d => GreedyMarginals.B_mono (fun Y Y' a b => hI Y Y' (by omega)) h d _
    grow := fun U U' h => GreedyMarginals.B_grow h _ }
end piv

variable {F R W Z Pt : Type*} [Field F] [CommRing R] [Algebra F R] [AddCommGroup Z] [Module F Z]
  (s : Setting F R W) (pv : Pt → R →ₐ[F] F)
def dl (g : R →ₐ[F] F) : Dual F s.A := g.toLinearMap ∘ₗ s.A.subtype
def Isub (φ : R →ₗ[F] Z) : Submodule F s.A where
  carrier := {q | InI s φ q}
  zero_mem' := ⟨zero_mem _, by simp⟩
  add_mem' := fun a b => ⟨Subtype.prop _, fun n hn z => by simp [add_mul, a.2 n hn z, b.2 n hn z]⟩
  smul_mem' := fun c q a => ⟨Subtype.prop _, fun n hn z => by simp [a.2 n hn z]⟩
def U (φ : R →ₗ[F] Z) : Submodule F (Dual F s.A) := (Isub s φ).dualAnnihilator
def psi (φ : R →ₗ[F] Z) (w : W) : Z :=
  if h : ∃ q, InI s φ q ∧ s.ev w q = 1 then φ (h.choose * s.eq w) else 0
/-- polynomials vanishing on the off-cube points Jo -/
def idl (Jo : Finset Pt) : Ideal R := ⨅ z ∈ Jo, RingHom.ker (pv z)
def Up (φ : R →ₗ[F] Z) (Jo : Finset Pt) : Submodule F (Dual F s.A) :=
  U s φ ⊔ Submodule.span F (Jo.image fun z => dl s (pv z) : Finset _)

variable {s pv} {φ φ' e : R →ₗ[F] Z} {w : W} {Jo : Finset Pt} {Jc : Finset W}
lemma psi_eq {q} (a : InI s φ q) (h : s.ev w q = 1) : psi s φ w = φ (q * s.eq w) := by
  have ex : ∃ q, InI s φ q ∧ s.ev w q = 1 := ⟨q, a, h⟩
  rw [psi, dif_pos ex, wd ex.choose_spec.1 a ex.choose_spec.2 h]
/-- B and the domain of ψ depend on c = φ|V0 only -/
theorem U_congr (h : ∀ p ∈ s.V, (∀ v, s.ev v p = 0) → φ p = φ' p) : U s φ = U s φ' := by
  unfold U; congr 1; ext q
  exact ⟨inI_congr h, inI_congr fun p a b => (h p a b).symm⟩
theorem U_zero : U s (0 : R →ₗ[F] Z) = ⊥ ∧ psi s (0 : R →ₗ[F] Z) = 0 := by
  refine ⟨?_, funext fun w => by simp [psi]⟩
  have : Isub s (0 : R →ₗ[F] Z) = ⊤ := eq_top_iff.2 fun q _ => ⟨q.2, by simp⟩
  rw [U, this, Submodule.dualAnnihilator_top]
variable [FiniteDimensional F s.A]
lemma kill {f : Dual F s.A} (h : f ∉ Up s pv φ Jo) : ∃ q : s.A, InI s φ q ∧ q.1 ∈ idl pv Jo ∧ f q = 1 := by
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := Up s pv φ Jo), Submodule.mem_dualAnnihilator] at h
  push Not at h
  obtain ⟨q, hq, n⟩ := h
  have hq' := Submodule.smul_mem _ (f q)⁻¹ hq
  refine ⟨(f q)⁻¹ • q, ?_, ?_, by simp [n]⟩
  · have := Submodule.dualCoannihilator_anti (le_sup_left : U s φ ≤ Up s pv φ Jo) hq'
    rwa [U, Subspace.dualAnnihilator_dualCoannihilator_eq] at this
  · simp only [idl, Submodule.mem_iInf, RingHom.mem_ker]
    exact fun z hz => (Submodule.mem_dualCoannihilator _).1 hq' _ (Submodule.mem_sup_right
      (Submodule.subset_span (mem_coe.2 (mem_image_of_mem _ hz))))
lemma kill0 (h : dl s (s.ev w) ∉ U s φ) : ∃ q, InI s φ q ∧ s.ev w q = 1 := by
  obtain ⟨q, a, _, b⟩ := kill (pv := s.ev) (Jo := ∅) (φ := φ) (f := dl s (s.ev w)) (by simpa [Up] using h)
  exact ⟨q, a, b⟩
lemma Up_le (he : InE s (idl pv Jo) Jc e) : Up s pv (φ + e) Jo ≤ Up s pv φ Jo := by
  refine sup_le (fun f hf => ?_) le_sup_right
  by_contra c
  obtain ⟨q, a, b, d⟩ := kill c
  exact one_ne_zero (d.symm.trans ((Submodule.mem_dualAnnihilator _).1 hf q ⟨a.1, fun n hn z => by
    simp [a.2 n hn z, he _ (s.hV q a.1 n hn) (Ideal.mul_mem_right _ _ b) (fun v _ => by simp [z v])]⟩))
lemma Up_dim : finrank F (Up s pv φ Jo) ≤ finrank F (U s φ) + Jo.card :=
  (Submodule.finrank_add_le_finrank_add_finrank _ _).trans
    (add_le_add le_rfl ((finrank_span_finset_le_card _).trans card_image_le))

variable {ι n0 : ℕ} (b : Piv F (fun w => dl s (s.ev w)) ι n0)
theorem locator_shift [Fintype W] (γ : W → Z) (d : finrank F (U s φ) ≤ n0) :
    U s (φ + ∑ v, (s.ev v).toLinearMap.smulRight (γ v)) = U s φ ∧
    ∀ w ∉ b.B (U s φ), psi s (φ + ∑ v, (s.ev v).toLinearMap.smulRight (γ v)) w = psi s φ w + γ w := by
  have h : ∀ p ∈ s.V, (∀ v, s.ev v p = 0) → φ p = (φ + ∑ v, (s.ev v).toLinearMap.smulRight (γ v)) p :=
    fun p _ z => by simp [z]
  refine ⟨(U_congr h).symm, fun w hw => ?_⟩
  obtain ⟨q, a, q1⟩ := kill0 fun m => hw (b.mem _ w d m)
  rw [psi_eq (inI_congr h a) q1, psi_eq a q1]
  simp [s.ev_eq, q1]
/-- B+ = B(U+) ∪ Jc is the same on the whole coset, holds B(c'), has at most k(J) more
points, and ψ is constant off it; dim U grows by at most |J \ C|. -/
theorem locator_coset (he : InE s (idl pv Jo) Jc e) (d : finrank F (Up s pv φ Jo) ≤ n0) :
    Up s pv (φ + e) Jo = Up s pv φ Jo ∧ b.B (U s (φ + e)) ⊆ b.B (Up s pv φ Jo) ∪ Jc ∧
    (b.B (Up s pv φ Jo) ∪ Jc).card ≤ (b.B (U s (φ + e))).card + (Jc.card + ι * Jo.card) ∧
    (∀ w ∉ b.B (Up s pv φ Jo) ∪ Jc, psi s (φ + e) w = psi s φ w) ∧
    finrank F (U s (φ + e)) ≤ finrank F (U s φ) + Jo.card := by
  have e1 : Up s pv (φ + e) Jo = Up s pv φ Jo := le_antisymm (Up_le he) (by
    have := Up_le (s := s) (φ := φ + e) (e := -e) (Jc := Jc) (pv := pv) (Jo := Jo) fun p x y z => by simp [he p x y z]
    rwa [add_neg_cancel_right] at this)
  have le : U s (φ + e) ≤ Up s pv φ Jo := e1 ▸ le_sup_left
  refine ⟨e1, (b.mono _ _ le d).trans subset_union_left, (card_union_le _ _).trans ?_, fun w hw => ?_,
    (Submodule.finrank_mono le).trans Up_dim⟩
  · have g := b.grow _ _ le
    have := Nat.mul_le_mul_left ι (e1 ▸ Up_dim (s := s) (pv := pv) (φ := φ + e) (Jo := Jo))
    rw [mul_add] at this
    omega
  · rw [mem_union, not_or] at hw
    obtain ⟨q, a, i, q1⟩ := kill fun m => hw.1 (b.mem _ w d m)
    rw [psi_eq (coset_invariance (w := w) he a i).1 q1, psi_eq a q1, (coset_invariance he a i).2 hw.2]
/-- (L2). r is the polynomial q_J of the page: it vanishes on the off-cube points Jo and is 1 at w. -/
theorem locator_kill (h2 : ∀ q ∈ s.A, ∀ r ∈ s.A', q * r * s.eq w ∈ s.Wd) (he : InE s (idl pv Jo) Jc e) (hw : w ∉ Jc)
    {r} (rA : r ∈ s.A') (r0 : ∀ z ∈ Jo, pv z r = 0) (r1 : s.ev w r = 1)
    (d : finrank F (U s φ) ≤ n0) (d' : finrank F (U s (φ + e)) ≤ n0)
    (n : w ∉ b.B (U s φ)) (n' : w ∉ b.B (U s (φ + e))) : psi s (φ + e) w = psi s φ w := by
  obtain ⟨q, a, q1⟩ := kill0 fun m => n (b.mem _ w d m)
  obtain ⟨q', a', q1'⟩ := kill0 fun m => n' (b.mem _ w d' m)
  rw [psi_eq a q1, psi_eq a' q1']
  exact coset_pair_product h2 he hw a a' q1 q1' rA (by simpa [idl, RingHom.mem_ker] using r0) r1

section inst
open MvPolynomial
variable (F) (σ : Type*) [Fintype σ]
def setInd (d : ℕ) (hd : 4 ≤ d) : Setting F (MvPolynomial σ F) (σ → Bool) where
  ev w := aeval (pt F w)
  eq := eqp F
  ev_eq v w := by simp [aeval_eq_eval, eval_eqp]
  V := restrictDegree σ F d
  A := restrictDegree σ F 1
  A' := restrictDegree σ F 1
  Wd := restrictDegree σ F (d - 1)
  hV q hq p hp := mem_indiv.2 fun i => by
    have := mem_indiv.1 hq i; have := mem_indiv.1 hp i
    exact (degreeOf_mul_le _ _ _).trans (by omega)
  h0 w := eqp_mem w (by omega)
  h1 w q hq := mem_indiv.2 fun i => by
    have := mem_indiv.1 hq i; have := mem_indiv.1 (eqp_mem (F := F) w le_rfl) i
    exact (degreeOf_mul_le _ _ _).trans (by omega)
theorem setInd_h2 (d hd w) : ∀ q ∈ (setInd F σ d hd).A, ∀ r ∈ (setInd F σ d hd).A',
    q * r * (setInd F σ d hd).eq w ∈ (setInd F σ d hd).Wd := fun q hq r hr => mem_indiv.2 fun i => by
  have := mem_indiv.1 hq i; have := mem_indiv.1 hr i; have := mem_indiv.1 (eqp_mem (F := F) w le_rfl) i
  have := degreeOf_mul_le i q r
  exact (degreeOf_mul_le _ _ (eqp F w)).trans (by omega)
instance (d hd) : FiniteDimensional F (setInd F σ d hd).A := inferInstanceAs (Module.Finite F (restrictDegree σ F 1))
/-- d ≥ 4, ι = 1, any n0, any order on the cube -/
def pivInd [LinearOrder (σ → Bool)] (d hd n0) : Piv F (fun w => dl (setInd F σ d hd) ((setInd F σ d hd).ev w)) 1 n0 :=
  pivLead (sys_indiv le_rfl) n0
def setTot (D δ δ' : ℕ) (hD : Fintype.card σ + 2 * δ + δ' ≤ D) : Setting F (MvPolynomial σ F) (σ → Bool) where
  ev w := aeval (pt F w)
  eq := eqp F
  ev_eq v w := by simp [aeval_eq_eval, eval_eqp]
  V := restrictTotalDegree σ F D
  A := restrictTotalDegree σ F δ
  A' := restrictTotalDegree σ F δ'
  Wd := restrictTotalDegree σ F (D - δ)
  hV q hq p hp := by
    rw [mem_restrictTotalDegree] at *
    exact (totalDegree_mul _ _).trans (by omega)
  h0 w := (mem_restrictTotalDegree _ _ _).2 ((td_eqp w).trans (by omega))
  h1 w q hq := by
    rw [mem_restrictTotalDegree] at *
    have := td_eqp (F := F) w
    exact (totalDegree_mul _ _).trans (by omega)
theorem setTot_h2 (D δ δ' hD w) : ∀ q ∈ (setTot F σ D δ δ' hD).A, ∀ r ∈ (setTot F σ D δ δ' hD).A',
    q * r * (setTot F σ D δ δ' hD).eq w ∈ (setTot F σ D δ δ' hD).Wd := fun q hq r hr => by
  simp only [setTot, mem_restrictTotalDegree] at *
  have := td_eqp (F := F) w
  have := totalDegree_mul q r
  exact (totalDegree_mul _ _).trans (by omega)
instance (D δ δ' hD) : FiniteDimensional F (setTot F σ D δ δ' hD).A :=
  inferInstanceAs (Module.Finite F (restrictTotalDegree σ F δ))
/-- D ≥ m + 2δ + δ', ι = 2, 2 n0 < 2^δ -/
def pivTot [LinearOrder (σ → Bool)] (D δ δ' hD n0) (h : 2 * n0 < 2 ^ δ) :
    Piv F (fun w => dl (setTot F σ D δ δ' hD) ((setTot F σ D δ δ' hD).ev w)) 2 n0 :=
  pivMarg (sys_total δ) (by rw [pow_succ]; omega)
end inst
end LowDegreeOracle.Stair.QuantumLocator
