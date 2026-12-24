import CompressedOracle.Emulator
import CompressedOracle.Models
import CompressedOracle.TrueRuns
/-! Corollary 11.  Definitions used: Pic, Pic.Reads, nn, cut; Prog, QRun and the emulator Prog.emu; picInd and picTot. -/
open Finset Classical Matrix Module MvPolynomial LowDegreeOracle LowDegreeOracle.Stair.QuantumLocator QueryPcd
open scoped BigOperators
noncomputable section
namespace QueryPcdResults
variable {K σ A M : Type} [Field K] [Fintype K] [Fintype σ] [Fintype A] [Fintype M]
instance (V : Submodule K (MvPolynomial σ K)) [FiniteDimensional K V] : Fintype (Dual K V →ₗ[K] A → K) :=
  have : Finite (Dual K V) := Module.finite_of_finite K
  have : Finite (Dual K V →ₗ[K] A → K) := Finite.of_injective _ DFunLike.coe_injective
  Fintype.ofFinite _
/-- Corollary 11, individual degree d ≥ 4. The emulator reads H at one point for each cube point and at two for each other point,
and for every H its memory has the law that it has under a uniform f with f = H on the cube. -/
theorem emulator_individual {d n0 : ℕ} (hd : 4 ≤ d) (P : Prog (picInd K σ A hd n0) M) (h : P.off ≤ n0) :
    QRun _ _ _ (P.cube + 2 * P.off) (fun H => P.emu H) ∧ ∀ H (E : M → Prop), nn (cut (fun x => E x.2.2) (P.emu H)) =
      𝔼 f ∈ univ.filter fun f : Dual K (restrictDegree σ K d) →ₗ[K] A → K => (fun w => f (pev _ (pt K w))) = H, nn (cut E (P.run f)) :=
  ⟨by have := P.emu_queries; rw [show (picInd K σ A hd n0).iota = 1 from rfl] at this; exact QRun.inst this, fun H E => ((nn_inst _).trans (P.emu_law h H E)).trans (expect_congr (by ext f; simp only [mem_filter, mem_univ, true_and]; exact Iff.rfl) fun _ _ => rfl)⟩
/-- Corollary 11, total degree D ≥ m + 2δ + δ', with four points of H for each point off the cube. -/
theorem emulator_total {D δ δ' n0 : ℕ} (hD : Fintype.card σ + 2 * δ + δ' ≤ D) (hn : 2 * n0 < 2 ^ δ) (P : Prog (picTot K σ A hD hn) M)
    (h : P.off ≤ n0) :
    QRun _ _ _ (P.cube + 4 * P.off) (fun H => P.emu H) ∧ ∀ H (E : M → Prop), nn (cut (fun x => E x.2.2) (P.emu H)) =
      𝔼 f ∈ univ.filter fun f : Dual K (restrictTotalDegree σ K D) →ₗ[K] A → K => (fun w => f (pev _ (pt K w))) = H, nn (cut E (P.run f)) :=
  ⟨by have := P.emu_queries; rw [show (picTot K σ A hD hn).iota = 2 from rfl] at this; exact QRun.inst this, fun H E => ((nn_inst _).trans (P.emu_law h H E)).trans (expect_congr (by ext f; simp only [mem_filter, mem_univ, true_and]; exact Iff.rfl) fun _ _ => rfl)⟩
/-- The budget binds: the states under H and H' differ only if the run reads a point, and they have norm 1. -/
theorem budget {Cu Y : Type} {q χ} (h : QRun Cu Y M q χ) : (q = 0 → ∀ H H', χ H = χ H') ∧ ∀ H, star (χ H) ⬝ᵥ χ H = 1 := by
  induction h with
  | start m0 => exact ⟨fun _ _ _ => rfl, fun _ => by simp [dotProduct]⟩
  | step O S S' k _ inv _ iso hk ih =>
    refine ⟨fun z H H' => ?_, fun H => by rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, iso, vecMul_one, ih.2]⟩
    beta_reduce
    rw [ih.1 (by omega) H H', show O H = O H' from Matrix.ext fun m' m => inv H H' m' m fun p hp => by
      have := hk m; have := card_pos.2 ⟨p, hp⟩; omega]
/-- The count binds: each amplitude is a combination of functions that read H on at most q points. -/
theorem budget_degree {Cu Y : Type} {q χ} (h : QRun Cu Y M q χ) (m : M) : (fun H => χ H m) ∈
    Submodule.span ℂ {g : (Cu → Y) → ℂ | ∃ S : Finset Cu, #S ≤ q ∧ ∀ H H', (∀ p ∈ S, H p = H' p) → g H = g H'} := by
  induction h with
  | start m0 => exact Submodule.subset_span ⟨∅, le_rfl, fun _ _ _ => rfl⟩
  | @step _ _ _ _ q χ O S S' k _ inv _ _ hk ih =>
    rw [show (fun H => (O H *ᵥ χ H) m) = ∑ x, fun H => O H m x * χ H x by funext H; simp [mulVec, dotProduct]]
    refine Submodule.sum_mem _ fun x _ => ?_
    refine Submodule.span_induction (p := fun g _ => (fun H => O H m x * g H) ∈ Submodule.span ℂ _) ?_ ?_ ?_ ?_ (ih x)
    · rintro g ⟨T, a, b⟩
      exact Submodule.subset_span ⟨T ∪ S x, (card_union_le _ _).trans (add_le_add a (hk x)), fun H H' e => by
        beta_reduce; rw [inv H H' m x fun p hp => e p (mem_union_right _ hp), b H H' fun p hp => e p (mem_union_left _ hp)]⟩
    · simp only [Pi.zero_apply, mul_zero]; exact Submodule.zero_mem _
    · intro g g' _ _ a b
      simp only [Pi.add_apply, mul_add]; exact Submodule.add_mem _ a b
    · intro c g _ a
      simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c]; exact Submodule.smul_mem _ c a
/-- the usual query, |z, y⟩ ↦ |z, y + f(z)⟩ -/
def query {V : Submodule K (MvPolynomial σ K)} (f : Dual K V →ₗ[K] A → K) : Matrix ((σ → K) × (A → K) × M) ((σ → K) × (A → K) × M) ℂ :=
  fun x y => if x = (y.1, y.2.1 + f (pev V y.1), y.2.2) then 1 else 0
/-- It is a step on one point, which is in superposition over all of K^m. -/
theorem query_step {V V' : Submodule K (MvPolynomial σ K)} [FiniteDimensional K V] [FiniteDimensional K V'] {ι n0 B ψ}
    (h : Locates (Z := A → K) V V' ι n0 B ψ) (one) {θ : AddChar K ℂ} (hθ : θ ≠ 1) (i1) :
    (polyPic h one hθ i1).Reads (query (M := M)) (fun x => offCube {x.1}) (fun x => onCube {x.1}) (fun x => offCube {x.1})
      (fun x => onCube {x.1}) ∧ (∀ f : Dual K V →ₗ[K] A → K, (query (M := M) f)ᴴ * query f = 1) ∧
    ∀ z : σ → K, #(offCube {z}) + #(onCube {z}) = 1 := by
  refine ⟨polyPic_reads h one hθ i1 (query (M := M)) (fun x => {x.1}) (fun x => {x.1}) (fun f g x y e => by simp only [query, e _ (mem_singleton_self _)])
    fun f x y n => by rw [show x = _ from by_contra fun e => n (if_neg e)], fun f => ?_, fun z => ?_⟩
  · ext ⟨z, y, m⟩ ⟨z', y', m'⟩
    simp only [mul_apply, conjTranspose_apply, query, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true, one_apply, Prod.mk.injEq]
    by_cases a : z = z' <;> by_cases b : m = m'
    · subst a b; by_cases d : y = y' <;> simp [d, eq_comm]
    all_goals simp [a, b, eq_comm]
  · by_cases o : ∀ w, pt K w ≠ z
    · rw [show offCube {z} = {z} from filter_true_of_mem (by simpa using o), show onCube {z} = ∅ from filter_false_of_mem (by simpa using o)]
      simp
    · push Not at o; obtain ⟨w, rfl⟩ := o
      rw [show offCube {pt K w} = ∅ from filter_false_of_mem (by simp), show onCube {pt K w} = {w} by ext v; simp [onCube, pt_inj.eq_iff]]
      simp
end QueryPcdResults
#print axioms QueryPcdResults.emulator_individual
#print axioms QueryPcdResults.emulator_total
#print axioms QueryPcdResults.budget
#print axioms QueryPcdResults.budget_degree
#print axioms QueryPcdResults.query_step
