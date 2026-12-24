import Common.Tools.Prog
import Moulin.Proof.Oracle.Lifted.Base
import MoulinMajority.Lines.Model.Functions
noncomputable section
namespace Moulin.Proof.Lines.Seed
open Classical Finset Function Shared.Games Common
open Shared.Gauss (Key)
open scoped ENNReal

theorem digits_inj {b : ℕ} : ∀ {n : ℕ} {x y : Fin n → ℕ}, (∀ i, x i < b) → (∀ i, y i < b) →
    ∑ i, x i * b ^ i.val = ∑ i, y i * b ^ i.val → x = y
  | 0, _, _, _, _, _ => funext fun i => i.elim0
  | n + 1, x, y, hx, hy, h => by
    have e (z : Fin (n + 1) → ℕ) : ∑ i, z i * b ^ i.val = z 0 + b * ∑ i : Fin n, z i.succ * b ^ i.val := by
      rw [Fin.sum_univ_succ, mul_sum]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
      exact congrArg _ (sum_congr rfl fun i _ => by ring)
    rw [e, e] at h
    have b0 : 0 < b := (Nat.zero_le _).trans_lt (hx 0)
    have h0 : x 0 = y 0 := by
      have := congrArg (· % b) h
      simpa only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hx 0), Nat.mod_eq_of_lt (hy 0)] using this
    rw [h0] at h
    have := digits_inj (x := fun i => x i.succ) (y := fun i => y i.succ) (fun _ => hx _) (fun _ => hy _)
      (Nat.eq_of_mul_eq_mul_left b0 (Nat.add_left_cancel h))
    exact funext fun i => Fin.cases h0 (fun i => congrFun this i) i
theorem digits_lt {b : ℕ} : ∀ {n : ℕ} {x : Fin n → ℕ}, (∀ i, x i < b) → ∑ i, x i * b ^ i.val < b ^ n
  | 0, _, _ => by simp
  | n + 1, x, hx => by
    rw [Fin.sum_univ_castSucc]
    have a := digits_lt (x := fun i : Fin n => x i.castSucc) fun _ => hx _
    have c := Nat.mul_le_mul_right (b ^ n) (Nat.succ_le_of_lt (hx (Fin.last n)))
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [pow_succ]; nlinarith
theorem mod_of_bytes {a a' : ℕ} : ∀ n, (∀ i < n, a / 256 ^ i % 256 = a' / 256 ^ i % 256) → a % 256 ^ n = a' % 256 ^ n
  | 0, _ => by simp [Nat.mod_one]
  | n + 1, h => by
    rw [pow_succ, Nat.mod_mul, Nat.mod_mul, mod_of_bytes n fun i hi => h i (by omega), h n (by omega)]
def number (ω : Omega) : ℕ := ∑ j : Fin 10, (ω (j.castLE (by decide))).val * P ^ j.val
theorem number_lt (ω : Omega) : number ω < P ^ 10 := digits_lt fun _ => ZMod.val_lt _
theorem eq_of {ω ω' : Omega} (r : rhoOf ω = rhoOf ω') (d : number ω / 256 ^ 32 = number ω' / 256 ^ 32) (a : ω 10 = ω' 10)
    (b : ω 11 = ω' 11) : ω = ω' := by
  have m : number ω % 256 ^ 32 = number ω' % 256 ^ 32 := mod_of_bytes 32 fun i hi => congrArg Fin.val (congrFun r ⟨i, hi⟩)
  have n : number ω = number ω' := by rw [← Nat.div_add_mod (number ω) (256 ^ 32), d, m, Nat.div_add_mod]
  have x := digits_inj (b := P) (x := fun j : Fin 10 => (ω (j.castLE (by decide))).val)
    (y := fun j : Fin 10 => (ω' (j.castLE (by decide))).val) (fun _ => ZMod.val_lt _) (fun _ => ZMod.val_lt _) n
  funext j
  by_cases hj : j.val < 10
  · exact ZMod.val_injective _ (congrFun x ⟨j, hj⟩)
  · have : j = 10 ∨ j = 11 := by omega
    rcases this with e | e <;> rw [e]
    exacts [a, b]
theorem card_fibre {N : ℕ} (hN : P ^ 10 / 256 ^ 32 < N) (rho : Key) : Nat.card {ω : Omega // rhoOf ω = rho} ≤ N * (P * P) := by
  have c : Nat.card (Fin N × Fp × Fp) = N * (P * P) := by rw [Nat.card_prod, Nat.card_prod, Nat.card_fin, Nat.card_zmod]
  rw [← c]
  refine Nat.card_le_card_of_injective (fun ω => (⟨number ω.1 / 256 ^ 32, (Nat.div_le_div_right (number_lt _).le).trans_lt hN⟩,
    ω.1 10, ω.1 11)) fun ω ω' e => Subtype.ext ?_
  exact eq_of (ω.2.trans ω'.2.symm) (congrArg (·.1.val) e) (congrArg (·.2.1) e) (congrArg (·.2.2) e)
theorem mass_le_of {A K : Type} [Fintype A] [Nonempty A] [Fintype K] [Nonempty K] (r : A → K) {c : ℝ}
    (h : ∀ k, (Nat.card {x // r x = k} : ℝ) * Nat.card K ≤ c * Nat.card A) (ω : A) :
    unif A ω ≤ .ofReal c * (unif K (r ω) * given (unif A) (r · = r ω) ω) := by
  have ne : ∃ x ∈ {x | r x = r ω}, x ∈ (unif A).support := ⟨ω, rfl, PMF.mem_support_uniformOfFintype _⟩
  have num := h (r ω)
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at num
  have pos : 0 < #{x | r x = r ω} := card_pos.2 ⟨ω, mem_filter.2 ⟨mem_univ _, rfl⟩⟩
  have tot : ∑' x, {x | r x = r ω}.indicator (unif A) x = #{x | r x = r ω} * (Fintype.card A : ℝ≥0∞)⁻¹ := by
    rw [tsum_fintype, ← nsmul_eq_mul, ← sum_const, sum_filter]
    exact sum_congr rfl fun x _ => by simp only [Set.indicator, Set.mem_ofPred_eq, PMF.uniformOfFintype_apply]
  rw [given, dif_pos ne, PMF.filter_apply, tot, Set.indicator_of_mem (show ω ∈ {x | r x = r ω} from rfl)]
  simp only [PMF.uniformOfFintype_apply]
  have F0 : (0 : ℝ) < #{x | r x = r ω} := by exact_mod_cast pos
  have P0 : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have K0 : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  generalize #{x | r x = r ω} = F at *; generalize Fintype.card A = N at *; generalize Fintype.card K = L at *
  have c0 : 0 ≤ c := by
    by_contra n
    nlinarith [mul_pos F0 K0, mul_neg_of_neg_of_pos (not_le.1 n) P0]
  have cast (n : ℕ) (h : (0 : ℝ) < n) : ((n : ℝ≥0∞))⁻¹ = .ofReal (n : ℝ)⁻¹ := by rw [ENNReal.ofReal_inv_of_pos h, ENNReal.ofReal_natCast]
  rw [cast _ P0, cast _ K0, ← ENNReal.ofReal_natCast F, ← ENNReal.ofReal_mul F0.le, ← ENNReal.ofReal_inv_of_pos (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul c0]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [show c * ((L : ℝ)⁻¹ * ((N : ℝ)⁻¹ * (F * (N : ℝ)⁻¹)⁻¹)) = c * N / (F * L) * (N : ℝ)⁻¹ by field_simp]
  exact le_mul_of_one_le_left (by positivity) ((one_le_div (by positivity)).2 num)
theorem card_omega : Nat.card Omega = P ^ 12 := by rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin]
theorem card_key : Nat.card Key = 256 ^ 32 := by rw [Nat.card_fun, Nat.card_fin, Nat.card_fin]
theorem num_le {F K N : ℕ} (a : F * K * 2 ^ 180 ≤ (2 ^ 180 + 1) * N) : (F : ℝ) * K ≤ (1 + 1 / 2 ^ 180) * N := by
  have a' : (F : ℝ) * K * 2 ^ 180 ≤ (2 ^ 180 + 1) * N := by exact_mod_cast a
  have t : (0 : ℝ) < 2 ^ 180 := by positivity
  generalize (2 : ℝ) ^ 180 = T at *
  rw [show (1 + 1 / T) * N = (T + 1) * N / T by field_simp, le_div_iff₀ t]; exact a'
theorem big : (P ^ 10 / 256 ^ 32 + 1) * (P * P) * 256 ^ 32 * 2 ^ 180 ≤ (2 ^ 180 + 1) * P ^ 12 := by decide +kernel
theorem mass_le (ω : Omega) : unif Omega ω ≤ .ofReal (1 + 1 / 2 ^ 180) *
    (unif Key (rhoOf ω) * given (unif Omega) (rhoOf · = rhoOf ω) ω) := by
  refine mass_le_of rhoOf (fun k => ?_) ω
  rw [card_omega, card_key]
  exact num_le ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (card_fibre (Nat.lt_succ_self _) k))).trans big)
theorem mean_le_of {A K : Type} (p : PMF A) (q : PMF K) (u : K → PMF A) (r : A → K) {c : ℝ≥0∞} (h : ∀ x, p x ≤ c * (q (r x) * u (r x) x))
    (f : K → A → ℝ≥0∞) : avg p (fun x => f (r x) x) ≤ c * avg q fun k => avg (u k) (f k) := by
  unfold avg
  simp only [← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  refine ENNReal.tsum_le_tsum fun x => le_trans ?_ (ENNReal.le_tsum (r x))
  rw [← mul_assoc (q _), ← mul_assoc c]
  exact mul_le_mul_left (h x) _
theorem mean_le (f : Key → Omega → ℝ≥0∞) : avg (unif Omega) (fun ω => f (rhoOf ω) ω) ≤ .ofReal (1 + 1 / 2 ^ 180) *
    avg (unif Key) fun rho => avg (given (unif Omega) (rhoOf · = rho)) (f rho) :=
  mean_le_of (unif Omega) (unif Key) (fun rho => given (unif Omega) (rhoOf · = rho)) rhoOf mass_le f
end Moulin.Proof.Lines.Seed
