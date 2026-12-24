import ExactSeeds.Proof.KeyBatchLaw
import ExactSeeds.Proof.LinesShort
/-! # The chance that key generation gives no key -/
noncomputable section
namespace ExactSeeds.Proof
open Classical Finset ExactSeeds.Lines ExactSeeds.KeyBatch KeyBatch
open Common hiding shown
open scoped ENNReal

theorem KeyBatch.mean_short (c g : ℕ) : (mean (openings c g) fun o => ind (¬ o.Full)) ≤
    (unif (Fin c → Fq)).toOuterMeasure {a | #{l | a l ^ 3 ≠ 0} < 10 * g} +
      (unif (Fin (g * 5) → Fp)).toOuterMeasure {r | #{i | shown 0 ((r i).val + 3) ≠ none} < 2816} := by
  simp only [openings, draw, mean_map', mean_bind', mean_pure', Early.Full, mean_const, not_and_or, not_le, ← mean_ind]
  rw [← mean_add_const]
  refine mean_mono _ fun a _ => (mean_ind_or_le ..).trans (le_of_eq ?_)
  rw [mean_const]
theorem KeyBatch.no_key {c g : ℕ} (E : Rho → Mat) (rule : Residues c g → PMF (Entries g)) (h : Picks E rule) :
    (do let ξ ← draw c g; let T ← rule ξ; pure (Run.key ⟨E, ξ, T⟩)).toOuterMeasure {none} =
      mean (openings c g) fun o => ind (¬ o.Full) := by
  have e := congrArg (mean · fun y => ind (y.2 = none)) (keyBatchLaw c g E rule h)
  have none_iff (o : Early c g) (s : Pair) : (o.gives s).map sharings = none ↔ ¬ o.Full := by
    unfold Early.gives
    split_ifs with f <;> simp [f]
  simp only [mean_bind', mean_pure', none_iff, mean_const] at e
  rw [show ({none} : Set (Option Sharings)) = {k | k = none} from rfl, ← mean_ind]
  simpa only [mean_bind', mean_pure'] using e
theorem KeyBatch.few_equal {α : Type} [Fintype α] [Nonempty α] (z : α) {K : α → Prop} (e : ∀ a, K a ↔ a ≠ z) {b n N : ℕ}
    [∀ s : Fin n → α, DecidablePred fun i => K (s i)] (hb : Fintype.card α = b) (hN : N ≤ n)
    (t : b ^ n * 2 ^ 100 ≤ 2 ^ 30 * b ^ n + lowCount 1 b n (n - N) * 2 ^ 100) :
    (unif (Fin n → α)).toOuterMeasure {s | #{i | K (s i)} < N} ≤ 1 / 2 ^ 70 := by
  convert short_le K hb (by
    rw [show ({a | K a} : Finset α) = univ.erase z by ext a; simp [e], card_erase_add_one (mem_univ _), card_univ, hb]) hN t
theorem KeyBatch.few_cubes {n N : ℕ} (hn : n = 6308) (hN : N = 6300) :
    (unif (Fin n → Fq)).toOuterMeasure {a | #{l | a l ^ 3 ≠ 0} < N} ≤ 1 / 2 ^ 70 :=
  few_equal 0 cube_ne (ZMod.card q) (by omega) (by rw [hn, hN]; decide +kernel)
theorem KeyBatch.few_lines {n : ℕ} (hn : n = 3150) :
    (unif (Fin n → Fp)).toOuterMeasure {r | #{i | shown 0 ((r i).val + 3) ≠ none} < 2816} ≤ 1 / 2 ^ 70 :=
  hn ▸ shortfall.2 0 (3150, 2816) (by simp)
theorem keyEnough : Enough := fun E rule h => by
  refine (no_key E rule h).trans_le ((mean_short 6308 630).trans ((add_le_add (few_cubes rfl rfl) (few_lines rfl)).trans (le_of_eq ?_)))
  rw [← two_mul, pow_succ' 2 69, one_div, one_div, ENNReal.mul_inv (by simp) (by simp), ← mul_assoc,
    ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
end ExactSeeds.Proof
