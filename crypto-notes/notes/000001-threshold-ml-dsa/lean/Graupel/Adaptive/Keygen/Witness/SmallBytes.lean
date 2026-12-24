import Graupel.Adaptive.Keygen.Witness.BytesSpec
import Common.Tools.Product
import Graupel.Keygen.Whole.Proof.Laws.Chains
/-! # Key generation under adaptive corruption: the tape of the samplers' bytes -/
noncomputable section
set_option synthInstance.maxSize 2048
namespace Graupel.Adaptive.Keygen.Control
open Classical Finset Function Common
open Graupel.Keygen.Whole (Draw Place Digit Group maskChain errorDraw)

/-! ## Its law -/
section
variable {ι α β : Type}
theorem unif_pi [Fintype ι] [Fintype α] [Nonempty α] {_ : Fintype (ι → α)} : unif (ι → α) = Subgaussian.pi fun _ : ι => unif α :=
  PMF.ext fun y => by
    simp only [Subgaussian.pi_apply, unif_apply, prod_const, card_univ, Fintype.card_eq_nat_card, Nat.card_fun, Nat.cast_pow, ENNReal.inv_pow]
theorem map_pi [Fintype ι] [Fintype α] [Nonempty α] [Fintype (ι → α)] {f : ι → α → β} {p : ι → PMF β}
    (h : ∀ i, (unif α).map (f i) = p i) : ((unif (ι → α)).map fun w i => f i (w i)) = Subgaussian.pi p := by
  rw [unif_pi, ← Subgaussian.pi_map, funext h]
theorem mean_fold (p : PMF ℤ) (G) : ∀ (n : ℕ) (ws : List ℕ) (p₀ : PMF ℤ), ws.length ≤ n →
    mean (ws.foldl (fun acc (k : ℕ) => do let v ← acc; let x ← p; pure (v + k * x)) p₀) G =
      mean p₀ fun a => mean (each n fun _ => p) fun v => G (a + ∑ k : Fin n, ws.getD k 0 * v k)
  | _, [], _, _ => by simp only [List.foldl_nil, List.getD_nil, Nat.cast_zero, zero_mul, sum_const_zero, add_zero, mean_const]
  | n + 1, k :: ws, p₀, h => by
    rw [List.foldl_cons, mean_fold p G n ws _ (Nat.le_of_succ_le_succ h)]
    simp only [each, mean_bind', mean_pure', Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ,
      List.getD_cons_zero, List.getD_cons_succ, add_assoc]
end
theorem scan_law (s K) : (unif Sixteen).map (scan s K) = tableDraw s K 16 := rfl
theorem summed_law (i named) (h : i + named.length ≤ 20) : (unif Word).map (summed i named) = Keygen.Whole.chain i named := by
  refine ext_mean fun G => ?_
  rw [Keygen.Whole.chain, weightedSum, mean_fold _ G 20 _ _ (by simpa using h), mean_pure', ← Subgaussian.pi_eq_each,
    ← map_pi (f := fun _ => scan 13.2 155) fun _ => scan_law .., mean_map, mean_map]
  simp only [zero_add, summed]
theorem mask_law (i) : (unif Word).map (maskRead i) = maskChain i := by
  unfold maskRead maskChain
  dsimp only
  split_ifs <;> exact summed_law _ _ (by decide)
theorem error_law (g) : (unif Word).map (errorRead g) = errorDraw g := by
  unfold errorRead errorDraw
  split_ifs
  · exact summed_law _ _ (by decide)
  · refine ext_mean fun G => ?_
    rw [← scan_law, mean_map, mean_map, unif_pi, Subgaussian.pi_eq_each]
    simp only [each, mean_bind', mean_pure', Fin.cons_zero, mean_const]
theorem each_law {α β : Type} [Fintype α] [Nonempty α] {f : α → β} {p : PMF β} (h : (unif α).map f = p) (n : ℕ) :
    ((unif (Fin n → α)).map fun w k => f (w k)) = each n fun _ => p := (map_pi fun _ => h).trans (Subgaussian.pi_eq_each _)
theorem parts_law (g) : ((unif (Fin 4 → Fin 15360 → Word)).map fun w a k => errorRead g (w a k)) = partsOf (errorDraw g) :=
  each_law (each_law (error_law g) 15360) 4
theorem mean_pi {ι α β : Type} [Fintype ι] [Fintype α] [Nonempty α] [Fintype (ι → α)] {f : ι → α → β} {p : ι → PMF β}
    (h : ∀ i, (unif α).map (f i) = p i) (G) : mean (indep p) G = mean (unif (ι → α)) fun w => G fun i => f i (w i) := by
  rw [Keygen.Whole.Samplers.indep_eq, ← map_pi h, mean_map]
theorem words_law : (unif Words).map Words.read = Draw.law := by
  refine ext_mean fun G => (mean_map ..).trans (Eq.symm ?_)
  simp only [Draw.law, mean_bind', mean_pure']
  refine (mean_pi (fun _ => summed_law _ _ (by simp)) _).trans (Eq.trans (congrArg _ (funext fun _ => ?_)) (mean_unif_prod _).symm)
  refine (mean_pi (fun _ => summed_law _ _ (by simp)) _).trans (Eq.trans (congrArg _ (funext fun _ => ?_)) (mean_unif_prod _).symm)
  refine (mean_pi mask_law _).trans (Eq.trans (congrArg _ (funext fun _ => ?_)) (mean_unif_prod _).symm)
  iterate 3 refine (mean_pi (fun _ => summed_law _ _ (by simp)) _).trans (Eq.trans (congrArg _ (funext fun _ => ?_)) (mean_unif_prod _).symm)
  exact mean_pi (α := Fin 4 → Fin 15360 → Word) (f := fun g w a k => errorRead g (w a k)) (p := fun g => partsOf (errorDraw g))
    (fun g => by with_reducible exact parts_law g) _
/-- The tape whose coins are uniform bytes, from which the table samplers read the draws. -/
def bytes : Tape := ⟨Words, unif Words, Words.read, words_law⟩
theorem bytes_tape : FromBytes := ⟨bytes, .refl _, PMF.map_id _, rfl⟩
end Graupel.Adaptive.Keygen.Control
