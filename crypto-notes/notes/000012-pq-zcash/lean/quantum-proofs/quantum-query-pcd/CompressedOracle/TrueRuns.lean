import CompressedOracle.Runs
import CompressedOracle.Functions
import CompressedOracle.Polynomials
/-! Runs under the true oracle. -/
open Finset Classical Matrix
noncomputable section
namespace QueryPcd
section
variable {F Cu Y C Pt ι L Ω : Type} [AddCommGroup F] [Fintype F] [AddCommGroup Y] [Fintype Y] [Fintype C] [Fintype Cu] [Fintype ι]
  [Fintype Ω] {cl : Cu → ι}
/-- χ (f, m) is the amplitude of the oracle f, which is uniform, and of the memory m. The cells of out have weight 0. -/
inductive TrueRun (π : Pic F Cu Y C Pt) (cl : Cu → ι) (out : Finset ι) : (M : Type) → [Fintype M] → ℕ → ℝ → (F × M → ℂ) → Prop
  | start {M : Type} [Fintype M] (m0 : M) : TrueRun π cl out M 0 0 fun x => if x.2 = m0 then ((√(Fintype.card F))⁻¹ : ℝ) else 0
  | step {M M' : Type} [Fintype M] [Fintype M'] {n t χ} (O : F → Matrix M' M ℂ) {J S J' S'} (k : ℕ) :
      TrueRun π cl out M n t χ → π.Reads O J S J' S' → (∀ f, (O f)ᴴ * O f = 1) → (∀ m, π.weight cl out (J m) (S m) ≤ k) →
      TrueRun π cl out M' (n + k) (t + √k) fun x => ∑ m, O x.1 x.2 m * χ (x.1, m)
theorem TrueRun.run {π : Pic F Cu Y C Pt} {out : L → Finset ι} {l0 : L} (ok : L → Req cl Y L Ω → ℕ → Prop) {M : Type} [Fintype M] {n t χ}
    (h : TrueRun π cl (out l0) M n t χ) : Run π cl out l0 ok M (fun _ => l0) n t 0 (π.plain χ) := by
  induction h with
  | start m0 => exact .start m0
  | step O k _ rd iso wt ih => rw [← π.hat_plain]; exact .step O k ih rd iso (fun _ _ _ _ => rfl) wt
end
open Module MvPolynomial LowDegreeOracle LowDegreeOracle.Stair.QuantumLocator
variable {K σ A : Type} [Field K] [Fintype K] [Fintype σ] [Fintype A] {V V' : Submodule K (MvPolynomial σ K)} [FiniteDimensional K V]
  [FiniteDimensional K V'] {ι n0 : ℕ} {B ψ} (h : Locates (Z := A → K) V V' ι n0 B ψ) (one : 1 ∈ V') {θ : AddChar K ℂ} (hθ : θ ≠ 1) (i1 : 1 ≤ ι)
/-- the cube points among Q -/
def onCube (Q : Finset (σ → K)) : Finset (σ → Bool) := univ.filter fun w => pt K w ∈ Q
/-- A step that is controlled on the values of f at the points Q m reads their off-cube part and their cube part. -/
theorem polyPic_reads {M M' : Type} (O : (Dual K V →ₗ[K] A → K) → Matrix M' M ℂ) (Q : M → Finset (σ → K)) (Q' : M' → Finset (σ → K))
    (inv : ∀ f g m' m, (∀ z ∈ Q m, f (pev V z) = g (pev V z)) → O f m' m = O g m' m) (keep : ∀ f m' m, O f m' m ≠ 0 → Q' m' = Q m) :
    (polyPic h one hθ i1).Reads O (fun m => offCube (Q m)) (fun m => onCube (Q m)) (fun m => offCube (Q' m)) fun m => onCube (Q' m) where
  inv f g m' m a b := inv _ _ _ _ fun z hz => by
    rw [LinearMap.add_apply, add_eq_left]
    by_cases o : ∀ w, pt K w ≠ z
    · exact a z (mem_filter.2 ⟨hz, o⟩)
    · push Not at o; obtain ⟨w, rfl⟩ := o
      exact b w (mem_filter.2 ⟨mem_univ _, hz⟩)
  keep f m' m n := by simp only [keep f m' m n, and_self]
end QueryPcd
