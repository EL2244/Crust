import QuantumLocator.PolynomialModels
import QuantumLocator.CellCommutator
/-! Lemmas 10 and 12.  Definitions used: Reads, offCube, Locates, chr, vals, and pt, eqp, pev, locR, P for the oracle; ip, nn, sig, prj, fib
for one cell. -/
open Finset Classical MvPolynomial LowDegreeOracle LowDegreeOracle.Stair.QuantumLocator LowDegreeOracle.CellCommutator
noncomputable section
namespace QueryPcdResults
section locator
variable (K σ Z : Type*) [Field K] [Fintype σ] [AddCommGroup Z] [Module K Z]
/-- Lemma 10, individual degree d ≥ 4: ι = 1, and one choice of B and ψ for every n₀. -/
theorem locator_individual {d : ℕ} (hd : 4 ≤ d) :
    ∃ B ψ, ∀ n0, Locates (Z := Z) (restrictDegree σ K d) (restrictDegree σ K 1) 1 n0 B ψ := by
  letI := LinearOrder.lift' _ (Fintype.equivFin (σ → Bool)).injective
  haveI : FiniteDimensional K (setInd K σ d hd).A' := inferInstanceAs (Module.Finite K (restrictDegree σ K 1))
  obtain ⟨B, ψ, h⟩ := locates (Z := Z) (setInd K σ d hd) (fun _ => rfl) (fun q hq w => (setInd K σ d hd).hV q hq _ ((setInd K σ d hd).h0 w))
    (setInd_h2 K σ d hd) (pivInd K σ d hd _)
  exact ⟨B, ψ, fun n0 => h n0 fun U _ => U.finrank_le⟩
/-- Lemma 10, total degree D ≥ m + 2δ + δ': ι = 2 and n₀ < 2^(δ-1). -/
theorem locator_total {D δ δ' n0 : ℕ} (hD : Fintype.card σ + 2 * δ + δ' ≤ D) (hn : 2 * n0 < 2 ^ δ) :
    ∃ B ψ, Locates (Z := Z) (restrictTotalDegree σ K D) (restrictTotalDegree σ K δ') 2 n0 B ψ := by
  letI := LinearOrder.lift' _ (Fintype.equivFin (σ → Bool)).injective
  haveI : FiniteDimensional K (setTot K σ D δ δ' hD).A' := inferInstanceAs (Module.Finite K (restrictTotalDegree σ K δ'))
  obtain ⟨B, ψ, h⟩ := locates (Z := Z) (setTot K σ D δ δ' hD) (fun _ => rfl) (fun q hq w => by
    simp only [setTot, mem_restrictTotalDegree] at *
    exact (totalDegree_mul _ _).trans (by have := td_eqp (F := K) w; omega)) (setTot_h2 K σ D δ δ' hD) (pivTot K σ D δ δ' hD n0 hn)
  exact ⟨B, ψ, h n0 fun _ a => a⟩
/-- The prototype: m = 1312, a = 8, D = 2048, δ' = 23 and any δ up to 356.  Probe sets below 2^24 - 1 locate at most as many
cube points. -/
theorem locator_prototype {δ : ℕ} (h1 : 1 ≤ δ) (h2 : δ ≤ 356) :
    (∃ B ψ, Locates (Z := Fin 8 → GaloisField 2 128) (restrictTotalDegree (Fin 1312) (GaloisField 2 128) 2048)
      (restrictTotalDegree (Fin 1312) (GaloisField 2 128) 23) 2 (2 ^ (δ - 1) - 1) B ψ) ∧
    ∀ J, J.card < 2 ^ 24 - 1 → (locR (restrictTotalDegree (Fin 1312) (GaloisField 2 128) 23) (pt _) J).card ≤ J.card :=
  ⟨locator_total _ _ _ (δ := δ) (by simp; omega) (by
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le' h1
    have := Nat.two_pow_pos e
    rw [Nat.add_sub_cancel, pow_succ]; omega), fun J h => locR_card _ pt_inj (sys_total 23) J h⟩
variable {K σ Z} {V V' : Submodule K (MvPolynomial σ K)} {ι n0 : ℕ}
/-- After queries at J alone, all but k(J) cube points are untied with offsets 0, as fresh_cell asks of its labels. -/
theorem untied_after {B ψ} (h : Locates (Z := Z) V V' ι n0 B ψ) (J : Finset (σ → K)) (hJ : (offCube J).card ≤ n0) :
    ∃ T : Finset (σ → Bool), T.card ≤ (J \ offCube J).card + ι * (offCube J).card ∧
      ∀ e, Reads J e → ∀ w ∉ T, w ∉ B e ∧ ψ e w = 0 := by
  obtain ⟨T, k⟩ := h.L1 0 ∅ J (fun _ _ => rfl) (by simpa using hJ)
  refine ⟨T, by simpa [h.start.1] using (k 0 fun _ _ => rfl).2.1, fun e he w hw => ?_⟩
  obtain ⟨a, -, c⟩ := k e he
  rw [zero_add] at a c
  exact ⟨fun m => hw (a m), by rw [c w hw, h.start.2]; rfl⟩
/-- The plain coordinates φ(eq_w), with no tied point, fail: one query at z moves all 2^m of them. -/
theorem plain_coordinates_fail [Nontrivial Z] (m : ∀ w, eqp K w ∈ V) (z : σ → K) (hz : ∀ w, eval z (eqp K w) ≠ 0) (o : ∀ w, pt K w ≠ z)
    (n1 : 1 ≤ n0) (h : ι < 2 ^ Fintype.card σ) : ¬ Locates (Z := Z) V V' ι n0 (fun _ => ∅) fun φ w => φ ⟨_, m w⟩ := fun L => by
  obtain ⟨y, hy⟩ := exists_ne (0 : Z)
  have e : offCube {z} = {z} := filter_true_of_mem (by simpa using o)
  obtain ⟨B', k⟩ := L.L1 0 ∅ {z} (fun _ _ => rfl) (by simpa [e] using n1)
  obtain ⟨-, a, c⟩ := k ((pev V z).smulRight y) fun p hp => by simp [hp z]
  rw [eq_univ_of_forall (s := B') fun w => by_contra fun n => by simpa [hz w, hy] using c w n] at a
  simp [e] at a; omega
/-- Lemma 12(iv) on real states.  Labels in Λ leave the cell ξ untied with offsets 0, and J does not locate ξ.  Then every
superposition of their characters has at most a fraction ε of its weight on oracles f whose values on ξ are bad given f on J. -/
theorem fresh_cell {A : Type*} [Fintype A] [Fintype K] [Fintype V] [FiniteDimensional K V'] {B ψ} (h : Locates (Z := A → K) V V' ι n0 B ψ)
    {θ : AddChar K ℂ} (hθ : θ ≠ 1) (J : Finset (σ → K)) (ξ : Finset (σ → Bool)) (hξ : ∀ w ∈ ξ, w ∉ locR V' (pt K) J)
    (Bad : (J → A → K) → (ξ → A → K) → Prop) {ε : ℝ} (den : ∀ u, P (Bad u) ≤ ε)
    (Λ : Finset (V →ₗ[K] A → K)) (hΛ : ∀ φ ∈ Λ, ∀ w ∈ ξ, w ∉ B φ ∧ ψ φ w = 0) (c : (V →ₗ[K] A → K) → ℂ) :
    ∑ f, (if Bad (vals (↑) f) (vals (fun w => pt K w.1) f) then 1 else 0) * ‖∑ φ ∈ Λ, c φ * chr θ φ f‖ ^ 2
      ≤ ε * ∑ f, ‖∑ φ ∈ Λ, c φ * chr θ φ f‖ ^ 2 :=
  h.fresh hθ J ξ hξ Bad den Λ hΛ c
end locator

section cell
variable {Y T : Type*} [Fintype Y] [Nonempty Y] [Fintype T]
/-- A cell holds a value or ⊥ = none.  The states ⊥ and |+⟩, and the swap Σ = 1 - χ₀χ₀* for χ₀ = |+⟩ - |⊥⟩. -/
def bot : Option Y → ℂ := fun o => o.elim 1 fun _ => 0
def plus : Option Y → ℂ := fun o => o.elim 0 fun _ => ((√(Fintype.card Y))⁻¹ : ℝ)
def swap : (Option Y → ℂ) → Option Y → ℂ := sig (plus - bot)
theorem plus_sq (S : Finset Y) : nn (plus - bot) (S.map .some) = S.card / Fintype.card Y ∧ nn plus (S.map .some) = S.card / Fintype.card Y := by
  simp [nn, plus, bot, div_eq_mul_inv]
/-- Σ exchanges ⊥ and |+⟩, and fixes what is orthogonal to both. -/
theorem cell_swap : swap bot = (plus : Option Y → ℂ) ∧ swap plus = (bot : Option Y → ℂ) ∧
    ∀ v : Option Y → ℂ, v none = 0 → ip plus v univ = 0 → swap v = v := by
  have n : (Fintype.card Y : ℂ) * ((√(Fintype.card Y) : ℂ)⁻¹ * (√(Fintype.card Y) : ℂ)⁻¹) = 1 := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    exact mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero)
  refine ⟨funext fun o => ?_, funext fun o => ?_, fun v a c => funext fun o => ?_⟩
  · simp [swap, sig, ip, Fintype.sum_option, plus, bot]
  · simp [swap, sig, ip, Fintype.sum_option, plus, bot, n]
  · have : ip (plus - bot) v univ = 0 := by simpa [ip, Fintype.sum_option, plus, bot, a] using c
    simp [swap, sig, this]
/-- Lemma 12(i) to (iii): Υ has density at most η, and g is constant outside it. -/
theorem one_cell (Υ : Finset Y) {η : ℝ} (den : (Υ.card : ℝ) / Fintype.card Y ≤ η) (g : Option Y → T) (τ0 : T)
    (hg : ∀ o ∉ Υ.map .some, g o = τ0) (χ : Option Y → ℂ) :
    nn (swap (prj (Υ.map .some) χ) - prj (Υ.map .some) (swap χ)) univ ≤ 2 * η * nn χ univ ∧
    (η ≤ 1 / 1000 → √(∑ τ, nn (swap (prj (fib g τ) χ) - prj (fib g τ) (swap χ)) univ) ≤ 2.1 * √η * √(nn χ univ)) ∧
    (ip plus χ univ = 0 → ∑ τ, ‖ip plus χ (fib g τ)‖ ^ 2 ≤ 2 * η * nn χ (Υ.map .some)) := by
  have h2 : nn (plus - bot : Option Y → ℂ) univ ≤ 2 := by
    simp [nn, Fintype.sum_option, plus, bot]; norm_num
  have hL := (plus_sq Υ).1.trans_le den
  exact ⟨cell_commutator _ χ h2 hL, fun h => (cell_commutator_fibres _ χ g τ0 hg h2 hL).trans (mul_le_mul_of_nonneg_right
    (fibres_const η ((nn0 _ _).trans hL) h) (Real.sqrt_nonneg _)), cell_overlap_weight _ χ g τ0 hg ((plus_sq Υ).2.trans_le den)⟩
end cell
end QueryPcdResults
#print axioms QueryPcdResults.locator_individual
#print axioms QueryPcdResults.locator_total
#print axioms QueryPcdResults.locator_prototype
#print axioms QueryPcdResults.untied_after
#print axioms QueryPcdResults.plain_coordinates_fail
#print axioms QueryPcdResults.fresh_cell
#print axioms QueryPcdResults.cell_swap
#print axioms QueryPcdResults.one_cell
