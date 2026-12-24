import Rime.Proof.Figures.Spec
import Rime.Proof.Lemmas.Sampler.Hop
import Rime.Proof.Lemmas.Sampler.Mask
import Shared.Join.Count.Map
open Common
noncomputable section
namespace Rime.Constants
open Classical Finset Function Shared.Games Rime.Lemmas.Sampler Real
open scoped ENNReal

theorem maskOf_val (X : Fin 99 → Block) (p : Fin (5 * 256)) : (maskOf X p).val = maskVal (Fof X) 10 p := by
  have hp : p.val / 13 < 99 := by omega
  simp only [maskOf, maskVal, ZMod.val_natCast, leInt, le, B.slice, Fof, show maskC 10 = 13 from rfl, dif_pos hp]
  rw [sum_range]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [dif_pos (by omega), dif_pos (by omega)]

theorem maskLaw_nonneg (n b r : ℕ) : 0 ≤ maskLaw n b r := by unfold maskLaw; positivity
theorem maskS_nonneg (n b : ℕ) (a : ℝ) : 0 ≤ maskS n b a :=
  sum_nonneg fun r _ => mul_nonneg (rpow_nonneg (maskLaw_nonneg n b r) _) (by positivity)

theorem map_eq_count {Ω β : Type} [Fintype Ω] [Nonempty Ω] (f : Ω → β) (b : β) (E : Ω → Prop) [DecidablePred E]
    (h : ∀ ω, f ω = b ↔ E ω) : (unif Ω).map f b = .ofReal ((#(univ.filter E) : ℝ) / Fintype.card Ω) := by
  rw [Hop.map_unif_apply, ENNReal.ofReal_div_of_pos (by exact_mod_cast Fintype.card_pos),
    ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, filter_congr fun ω _ => h ω]
theorem card_blocks (n : ℕ) : (Fintype.card (Fin n → Block) : ℝ) = 256 ^ (n * 136) := by
  simp only [Fintype.card_fun, Fintype.card_fin]
  rw [← pow_mul, mul_comm, Nat.cast_pow, Nat.cast_ofNat]

theorem mask_count (n : ℕ) (h : maskCalls 10 = n) (x : ℕ → ℕ) {_ : Fintype (Fin n → Block)}
    {_ : DecidablePred fun X : Fin n → Block => ∀ p ∈ range 1280, maskVal (Fof X) 10 p = x p} :
    (#(univ.filter fun X : Fin n → Block => ∀ p ∈ range 1280, maskVal (Fof X) 10 p = x p) : ℝ) / 256 ^ (n * 136) =
      ∏ p ∈ range 1280, maskLaw qM 80 (x p) := by
  subst h
  convert mask_law 10 (by norm_num) (by norm_num) x

theorem mask_apply (v : Vec 5 Fq) :
    (unif (Fin 99 → Block)).map maskOf v = ∏ p, ENNReal.ofReal (maskLaw qM 80 (v p).val) := by
  let x (p : ℕ) : ℕ := if h : p < 1280 then (v ⟨p, h⟩).val else 0
  have hx : ∀ p : Fin (5 * 256), x p = (v p).val := fun p => dif_pos p.2
  rw [map_eq_count maskOf v (fun X => ∀ p ∈ range 1280, maskVal (Fof X) 10 p = x p) fun X => ?_, card_blocks,
    ← ENNReal.ofReal_prod_of_nonneg fun _ _ => maskLaw_nonneg _ _ _]
  · refine congrArg _ ((mask_count 99 rfl x).trans ?_)
    rw [prod_range]
    exact prod_congr rfl fun p _ => congrArg _ (hx p)
  · refine ⟨fun e p hp => ?_, fun e => funext fun p => ZMod.val_injective _ ?_⟩
    · rw [hx ⟨p, mem_range.1 hp⟩, ← e]; exact (maskOf_val X ⟨p, mem_range.1 hp⟩).symm
    · rw [maskOf_val, e p (mem_range.2 p.2), hx]

theorem moment_one (n b : ℕ) (a : ℝ) (ha : 0 ≤ a) : ∑' r : ZMod (n + 1), ENNReal.ofReal (maskLaw (n + 1) b r.val) ^ a *
    (((n + 1 : ℕ) : ℝ≥0∞)⁻¹) ^ (1 - a) = .ofReal (maskS (n + 1) b a) := by
  have hn : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  rw [tsum_fintype, maskS, ENNReal.ofReal_sum_of_nonneg fun r _ =>
    mul_nonneg (rpow_nonneg (maskLaw_nonneg _ b r) _) (by positivity), sum_range]
  refine sum_congr rfl fun (r : Fin (n + 1)) _ => ?_
  rw [ENNReal.ofReal_mul (rpow_nonneg (maskLaw_nonneg _ b r) _), ← ENNReal.ofReal_rpow_of_nonneg (maskLaw_nonneg _ b r) ha,
    ← ENNReal.ofReal_rpow_of_pos (by positivity), one_div, ENNReal.ofReal_inv_of_pos hn, ENNReal.ofReal_natCast]
  rfl

theorem moment_one' (n : ℕ) (h : n = qM) (b : ℕ) (a : ℝ) (ha : 0 ≤ a) :
    ∑' r : ZMod n, ENNReal.ofReal (maskLaw qM b r.val) ^ a * ((n : ℝ≥0∞)⁻¹) ^ (1 - a) = .ofReal (maskS qM b a) := by
  rw [← h]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by rw [h]; rfl⟩
  exact moment_one m b a ha

theorem maskS_le : maskS qM 80 16384 ≤ exp (16383 * 2 ^ (-105.1 : ℝ)) := by
  have h := mask80_16384_spec
  have e : ((16384 : ℕ) : ℝ) = 16384 := by norm_num
  rw [e] at h
  generalize maskS qM 80 16384 = S at h ⊢
  have h2 : (2 : ℝ) ^ (-105.18 : ℝ) ≤ 2 ^ (-105.1 : ℝ) := rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  rw [div_le_iff₀ (by norm_num)] at h
  refine (le_exp_log _).trans (exp_le_exp.2 (h.trans ?_))
  linarith

theorem moment_of_prod {n : ℕ} {β : Type} [Fintype β] [Nonempty β] {a : ℝ} (ha : 0 ≤ a) (p : PMF (Fin n → β)) (f : β → ℝ≥0∞)
    (h : ∀ v, p v = ∏ i, f (v i)) : moment a p (unif _) = (∑' r, f r ^ a * ((Fintype.card β : ℝ≥0∞)⁻¹) ^ (1 - a)) ^ n := by
  have hu : ∀ v : Fin n → β, unif (Fin n → β) v = ∏ _p : Fin n, (Fintype.card β : ℝ≥0∞)⁻¹ := fun v => by
    rw [PMF.uniformOfFintype_apply, prod_const, card_univ, Fintype.card_fun, Nat.cast_pow, ENNReal.inv_pow]
  have e : ∀ v, p v ^ a * unif (Fin n → β) v ^ (1 - a) = ∏ i, f (v i) ^ a * ((Fintype.card β : ℝ≥0∞)⁻¹) ^ (1 - a) := fun v => by
    rw [h, hu, prod_mul_distrib, ENNReal.prod_rpow_of_nonneg ha, ENNReal.prod_rpow_of_ne_top fun _ _ => by simp]
  simp only [moment, e]
  rw [Shared.Join.tsum_prod_pi fun (_ : Fin n) (r : β) => f r ^ a * ((Fintype.card β : ℝ≥0∞)⁻¹) ^ (1 - a), prod_const, card_univ,
    Fintype.card_fin]

theorem mask_moment : moment 16384 ((unif (Fin 99 → Block)).map maskOf) (unif _) ≤ .ofReal (exp (16383 * mask)) := by
  rw [moment_of_prod (by norm_num) _ (fun r : Fq => .ofReal (maskLaw qM 80 r.val)) mask_apply, ZMod.card, moment_one' q rfl 80 16384 (by norm_num)]
  refine (pow_le_pow_left' (ENNReal.ofReal_le_ofReal maskS_le) _).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_pow (exp_pos _).le, ← exp_nat_mul]; unfold mask; congr 2; push_cast; ring
end Rime.Constants
