import Refine.Glaze.Proof.Third.One
import Refine.Glaze.Proof.Tables.Ends
import Rime.Mldsa87.Proof.Figures.Samp
import Rime.Proof.Lemmas.Sampler.SOrder
import Pingo.Scores.Proof.Product
/-! # Kept tries, and their distance from a product of Gaussians -/
noncomputable section
namespace Refine.Glaze.Third
open Rust Finset Classical Function Play Real Rime.Lemmas.Sampler
open Common (Bytes unif renyi gaussVec gauss)
open Rime.Mldsa87.Constants (voidCap void_pow)
open scoped ENNReal
variable {α β γ ι : Type}

theorem map_le_map (p : PMF α) {f : α → β} {g : α → γ} {b c} (h : ∀ a, f a = b → g a = c) : p.map f b ≤ p.map g c := by
  rw [PMF.map_apply, PMF.map_apply]
  refine ENNReal.tsum_le_tsum fun a => ?_
  split_ifs with h1 h2
  · rfl
  · exact absurd (h a h1.symm).symm h2
  all_goals exact zero_le
/-- The factor that the condition on a kept try costs. -/
def gain : ℝ≥0∞ := .ofReal (1 / (1 - voidCap))
theorem kept {w : ℕ} {k : Bytes → Option α} (d : α) (h : (bytesLaw w).map k none ≤ .ofReal voidCap) :
    ∃ p, Law (firstKept w k) p ∧ ∀ y, p y ≤ gain * (bytesLaw w).map k (some y) := by
  have h1 : voidCap < 1 := by unfold voidCap; norm_num
  have h0 : 0 ≤ voidCap := by unfold voidCap; positivity
  have v : (bytesLaw w).toOuterMeasure {b | ¬ (k b).isSome = true} ≤ .ofReal voidCap := by
    rwa [show {b | ¬ (k b).isSome = true} = k ⁻¹' {none} by ext b; cases e : k b <;> simp [e], ← PMF.toOuterMeasure_map_apply,
      PMF.toOuterMeasure_apply_singleton]
  have le := Shared.GamesRime.given_le v h0 h1
  have su := Shared.GamesRime.given_support v h1
  obtain ⟨b, hb⟩ := (Common.given (bytesLaw w) fun b => (k b).isSome = true).support_nonempty
  refine ⟨_, (Law.bytes w).loop k d (.kept w k) (firstKept_step w k)
    ⟨b, fun z => hb (le_antisymm ((le b).trans (by rw [z, mul_zero])) zero_le), su b hb⟩, fun y => ?_⟩
  rw [PMF.map_apply, PMF.map_apply, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun b => ?_
  by_cases c : (k b).isSome = true
  · obtain ⟨x, e⟩ := Option.isSome_iff_exists.1 c
    simp only [e, Option.getD_some, Option.some.injEq]
    split_ifs
    exacts [le b, zero_le]
  · rw [show Common.given (bytesLaw w) (fun b => (k b).isSome = true) b = 0 from by_contra fun z => c (su b z), ite_self]
    exact zero_le
theorem hasLaw_of {S : Flow → ℕ → Option (α × ℕ)} (near : Local S) {g : α → β} {p}
    (h : Law (fun f i => (S f i).map fun y => (g y.1, y.2)) p) : HasLaw S g p := ⟨near, fun i b => by
  rw [← h.mass i b]
  congr 1
  ext f
  rcases c : S f i with _ | ⟨a, j⟩ <;> simp [gives, c]⟩
theorem law_of {S : Flow → ℕ → Option (α × ℕ)} {p} (h : HasLaw S id p) : Law S p := ⟨h.1, fun i b => by
  rw [← h.2 i b]
  congr 1
  ext f
  rcases c : S f i with _ | ⟨a, j⟩ <;> simp [gives, c]⟩

theorem mass_le (B : Blk) : ∑' y, ENNReal.ofReal (PV B y) ≤ 1 := by
  obtain ⟨W, z, s⟩ := S.PV_fin B
  rw [tsum_eq_sum (s := W) fun y hy => by rw [z y hy, ENNReal.ofReal_zero], ← ENNReal.ofReal_sum_of_nonneg fun _ _ => Hop.PV_nonneg _ _, s,
    ENNReal.ofReal_one]
/-- The moment of one value at the variance v. -/
def moment (v : ℕ × ℕ) : ℝ≥0∞ := ∑' y : ℤ, ENNReal.ofReal (PV (blk v.1 v.2) y) ^ (16384 : ℝ) * gauss √(v.1 / v.2) 0 y ^ (1 - 16384 : ℝ)
theorem renyi_le [Fintype ι] {p : PMF (ι → ℤ)} (n : ℕ) (v : ι → ℕ × ℕ) (e : ι → ℝ)
    (h : ∀ y, p y ≤ gain ^ n * ∏ i, ENNReal.ofReal (PV (blk (v i).1 (v i).2) (y i))) (m : ∀ i, moment (v i) ≤ .ofReal (exp (16383 * e i))) :
    renyi 16384 p (gaussVec fun i => √((v i).1 / (v i).2)) ≤ .ofReal (exp (16383 * (∑ i, e i + n * 2 ^ (-118.1 : ℝ)))) := by
  have c0 : 0 ≤ 1 / (1 - voidCap) := by unfold voidCap; norm_num
  have g : (gain ^ n) ^ (16384 : ℝ) ≤ .ofReal (exp (16383 * (n * 2 ^ (-118.1 : ℝ)))) := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, mul_comm (n : ℝ), ENNReal.rpow_mul, ENNReal.rpow_natCast, gain,
      ENNReal.ofReal_rpow_of_nonneg c0 (by norm_num), mul_left_comm, exp_nat_mul, ENNReal.ofReal_pow (exp_pos _).le]
    exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal void_pow) _
  rw [Common.renyi_eq_sum]
  refine (ENNReal.tsum_le_tsum (g := fun y => (gain ^ n) ^ (16384 : ℝ) * ∏ i, ENNReal.ofReal (PV (blk (v i).1 (v i).2) (y i)) ^ (16384 : ℝ) *
    gauss √((v i).1 / (v i).2) 0 (y i) ^ (1 - 16384 : ℝ)) fun y => ?_).trans ?_
  · refine (mul_le_mul_left (ENNReal.rpow_le_rpow (h y) (by norm_num)) _).trans (le_of_eq ?_)
    rw [gaussVec, Common.indep_apply, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), prod_mul_distrib, mul_assoc,
      ENNReal.prod_rpow_of_nonneg (show (0 : ℝ) ≤ 16384 by norm_num), ENNReal.prod_rpow_of_ne_top fun _ _ => PMF.apply_ne_top _ _]
  rw [ENNReal.tsum_mul_left, Pingo.Scores.Proof.tsum_pi_prod fun i (y : ℤ) => ENNReal.ofReal (PV (blk (v i).1 (v i).2) y) ^ (16384 : ℝ) *
    gauss √((v i).1 / (v i).2) 0 y ^ (1 - 16384 : ℝ)]
  refine (mul_le_mul' g (prod_le_prod' fun i _ => m i)).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => (exp_pos _).le, ← exp_sum, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, ← mul_sum]
  congr 2; ring

local instance : Countable Fips204.R := Vector.toList_inj.mp |> fun (h : ∀ {a b : Fips204.R}, a.toList = b.toList → a = b) =>
  Function.Injective.countable (f := Vector.toList) fun _ _ => h
/-- Sample1, as coefficients. -/
theorem one_kept (v : ℕ × ℕ) : ∃ p, Law (fun f i => (Nonce.sample1 v f i).map fun y => (fun c : Fin 256 => y.1[c], y.2)) p ∧
    ∀ y, p y ≤ gain ^ 1 * ∏ c, ENNReal.ofReal (PV (blk v.1 v.2) (y c)) := by
  have W : Gauss.words v 1 = 369 + 4 * (blk v.1 v.2).m.sum := rfl
  obtain ⟨p, l, b⟩ := kept (k := fun b => one (blk v.1 v.2) (Nonce.plane (Gauss.words v 1) b)) (w := Gauss.words v 1 * 8) default
    (by rw [W]; exact (one_none _).trans (ENNReal.ofReal_le_ofReal (by unfold voidCap; norm_num)))
  refine ⟨_, l.map fun y (c : Fin 256) => y[c], fun y => ?_⟩
  have : p.map (fun y (c : Fin 256) => y[c]) y ≤ p (.ofFn y) := by
    conv_rhs => rw [← PMF.map_id p]
    exact map_le_map p fun a e => by rw [← e]; exact Vector.ext fun c hc => by simp
  refine this.trans ((b _).trans ?_)
  rw [pow_one, W, ← ENNReal.ofReal_prod_of_nonneg fun _ _ => Hop.PV_nonneg _ _]
  refine mul_le_mul_right ((one_some _ _).trans (le_of_eq ?_)) _
  exact congrArg _ (prod_congr rfl fun c _ => by rw [getElem!_pos (Vector.ofFn y) c.val c.isLt, Vector.getElem_ofFn])
theorem oneLaw : One := by
  intro v h
  have W : Gauss.words v 1 = 369 + 4 * (blk v.1 v.2).m.sum := rfl
  refine ⟨fun i => ?_, ?_⟩
  · have l := (Law.bytes (Gauss.words v 1 * 8)).map fun b => (one (blk v.1 v.2) (Nonce.plane (Gauss.words v 1) b)).isSome
    have m := map_le_map (bytesLaw (Gauss.words v 1 * 8)) (f := fun b => (one (blk v.1 v.2) (Nonce.plane (Gauss.words v 1) b)).isSome)
      (g := fun b => one (blk v.1 v.2) (Nonce.plane (Gauss.words v 1) b)) (b := false) (c := none) fun b e =>
        Option.not_isSome_iff_eq_none.1 (ne_true_of_eq_false e)
    have n := one_none (blk v.1 v.2)
    rw [← W, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat] at n
    refine le_trans (MeasureTheory.measure_mono fun f hf => ?_) ((l.mass i false).le.trans (m.trans n))
    have z : (one (blk v.1 v.2) (Nonce.plane (Gauss.words v 1) (Mldsa.read f i (Gauss.words v 1 * 8)))).isSome = false :=
      eq_false_of_ne_true fun c => let ⟨y, e⟩ := Option.isSome_iff_exists.1 c; hf y (firstKept_first e)
    exact ⟨i + Gauss.words v 1 * 8, by simp only [Option.map_some, z]⟩
  obtain ⟨p, l, b⟩ := one_kept v
  refine ⟨p, hasLaw_of (.kept _ _) l, (renyi_le 1 (fun _ => v) (fun _ => 2 ^ (-92.43 : ℝ)) b fun _ => Rime.Constants.one_value h).trans (le_of_eq ?_)⟩
  simp
theorem apart : Apart := by
  intro l k t p₂ p₁ n h₂ h₁
  have s (x : List Fips204.R) := (law_of h₁).map (x.set l)
  refine Law.hasLaw (((law_of h₂).bind (fun x => (s x).near) fun x _ => s x).congr (fun f i => ?_) rfl) id (PMF.map_id _).symm
  rw [Nonce.draw]
  cases Nonce.draw₂ l k t f i <;> simp [n]

end Refine.Glaze.Third
