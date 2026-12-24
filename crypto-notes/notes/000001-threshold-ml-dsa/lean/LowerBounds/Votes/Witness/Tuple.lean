import LowerBounds.Votes.Proof.Tuple
import LowerBounds.Reductions.Main
/-! # The count of bits: the stock signer meets its premise, and independence is needed

The premise of `Tuple.Claim` on one call is met by the stock ML-DSA-65 signer with `L` attempts on uniform nonces, with
`p = L 2^(-25600)`, for any keys and messages fixed ahead. In a small case the bound is met, and it fails when the
parties' calls are not independent. -/
noncomputable section
namespace LowerBounds.Votes.Tuple.Witness
open Classical Finset Common MeasureTheory
open scoped ENNReal

/-- Each of `N` parties makes `s` stock signing calls, with its own key, on messages fixed ahead. The node's reading is
any. -/
def stockCalls (H : Bytes → Out) (expandA : Rho → Mat) (L N s : ℕ) (sk : Fin N → (Rho × Mat) × Pair)
    (m : Fin N → Fin s → Bytes) (msg : (Fin N → Fin s → Option Sig) → Fin N → List Bool)
    (found : Fin N → List Bool → Finset Sig) : Calls N s (Fin s → Option Sig) Sig where
  ρ i := each s fun k => (Reductions.stock H expandA L).sign (sk i) (m i k)
  sig _ k x := x k
  msg := msg
  found := found

/-- **The stock signer.** One call returns any one signature with chance at most `L 2^(-25600)`. -/
theorem stock_meets (H : Bytes → Out) (expandA : Rho → Mat) (L N s : ℕ) (sk : Fin N → (Rho × Mat) × Pair)
    (m : Fin N → Fin s → Bytes) (msg : (Fin N → Fin s → Option Sig) → Fin N → List Bool)
    (found : Fin N → List Bool → Finset Sig) (i : Fin N) (k : Fin s) (σ : Sig) :
    ((stockCalls H expandA L N s sk m msg found).ρ i).toOuterMeasure
      {x | (stockCalls H expandA L N s sk m msg found).sig i k x = some σ} ≤ L / 2 ^ 25600 := by
  have e : {x : Fin s → Option Sig | x k = some σ} = {x | ∀ j : Fin 1, x ((fun _ => k) j) ∈ {o | o = some σ}} := by
    ext x
    simp
  simp only [stockCalls]
  rw [e, each_box_inj s _ (fun _ : Fin 1 => k) (fun a b _ => Subsingleton.elim a b), Fin.prod_univ_one]
  refine le_trans (le_of_eq ?_) (Reductions.freshSignature H expandA L (sk i) (m i k) σ)
  simp only [Reductions.chance]
  congr 1
  ext o
  simp

/-- Three parties with one call each, whose signature is a fair bit. The node reads no bits from them and takes the
bit `true`. -/
def bits : Calls 3 1 Bool Bool where
  ρ _ := unif Bool
  sig _ _ x := some x
  msg _ _ := []
  found _ _ := {true}

/-- The law in which the three parties share one bit. -/
def shared : PMF (Fin 3 → Bool) := (unif Bool).map fun b _ => b

theorem readsFrom_iff (ν : Fin 3 → Bool) : bits.ReadsFrom univ 3 0 ν ↔ ∀ i, ν i = true := by
  constructor
  · rintro ⟨R, -, hc, -, h⟩ i
    have hR : R = univ := (card_eq_iff_eq_univ R).1 (by simpa using hc)
    subst hR
    obtain ⟨k, hk⟩ := (h i (mem_univ i)).2 true (by simp [bits])
    simpa [bits] using hk
  · intro h
    refine ⟨univ, subset_refl _, by simp, by simp [bits], fun i _ => ⟨by simp [bits], fun σ hσ => ⟨0, ?_⟩⟩⟩
    simp only [bits, mem_singleton] at hσ
    simp [bits, hσ, h i]

/-- **The bound is met, and it needs independent calls.** Each call meets the premise with `p = 1/2`. Drawn
independently, the three bits are all true with chance 1/8, within the bound of 1/4. If the three parties share one
bit, each call alone is as before, and the chance is 1/2. -/
theorem control :
    (∀ i k σ, (bits.ρ i).toOuterMeasure {x | bits.sig i k x = some σ} ≤ 1 / 2) ∧
    (each 3 bits.ρ).toOuterMeasure {ν | bits.ReadsFrom univ 3 0 ν} = 1 / 8 ∧
    bound (univ : Finset (Fin 3)).card 1 3 0 (1 / 2) = 1 / 4 ∧
    shared.toOuterMeasure {ν | bits.ReadsFrom univ 3 0 ν} = 1 / 2 := by
  have half : ∀ b : Bool, (unif Bool).toOuterMeasure {x | x = b} = 1 / 2 := by
    intro b
    rw [show {x : Bool | x = b} = {b} from rfl, PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply]
    simp
  have hset : {ν : Fin 3 → Bool | bits.ReadsFrom univ 3 0 ν} = {ν | ∀ i, ν i ∈ ({true} : Set Bool)} := by
    ext ν
    simp [readsFrom_iff]
  refine ⟨fun i k σ => ?_, ?_, ?_, ?_⟩
  · simp only [bits, Option.some.injEq]
    exact (half σ).le
  · rw [hset, each_box]
    simp only [bits, Fin.prod_univ_three]
    rw [show ({true} : Set Bool) = {x | x = true} from rfl, half]
    norm_num [ENNReal.div_eq_inv_mul, ← ENNReal.mul_inv, ENNReal.inv_pow]
  · simp only [bound, card_univ, Fintype.card_fin]
    norm_num [ENNReal.div_eq_inv_mul, ENNReal.inv_pow]
    rw [pow_succ, mul_comm, mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one,
      show (4 : ℝ≥0∞) = 2 ^ 2 by norm_num]
    simp only [ENNReal.inv_pow]
  · rw [hset, shared, PMF.toOuterMeasure_map_apply]
    rw [show ((fun b (_ : Fin 3) => b) ⁻¹' {ν : Fin 3 → Bool | ∀ i, ν i ∈ ({true} : Set Bool)}) = {x | x = true} by
      ext b
      simp]
    exact half true

end LowerBounds.Votes.Tuple.Witness
