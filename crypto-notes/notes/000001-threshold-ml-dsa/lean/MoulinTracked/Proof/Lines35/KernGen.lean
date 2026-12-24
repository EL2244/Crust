import MoulinTracked.Proof.Lines35.HighDefs
import MoulinTracked.Proof.Lines35.ZeroTail

open Finset
open scoped Classical

namespace MoulinTracked.Proof.Lines35.Kern

open Moulin.Proof.Renyi MoulinTracked.Proof.Signs MoulinTracked.Proof.Signs35 MoulinTracked.Proof.Signs35.Names MoulinTracked.Proof.Lines35.High

lemma Kc_eq {c : ℝ} (h0 : 0 ≤ c) (h1 : c < 1) (u v : ℝ) : Kc c u v = mehler c u v := by
  unfold Kc mehler
  congr 2
  have : 1 - c ≠ 0 := by linarith
  have : 1 + c ≠ 0 := by linarith
  rw [show 1 - c ^ 2 = (1 - c) * (1 + c) by ring]
  field_simp
  ring

lemma card_coin : (Fintype.card (LCoin 93) : ℝ) = 2 ^ 95 := by simp [LCoin]; norm_num

noncomputable def coef (Φ : LCoin 93 → LCoin 93 → ℝ) (T : Finset (Fin 93)) : ℝ :=
  (∑ ω : LCoin 93, ∑ ω' : LCoin 93, Φ ω ω' * chiT ω.1 T * chiT ω'.1 T) / (2 ^ 95 * 2 ^ 95)

lemma lc_sq (ρ : ℝ) (l : Fin H) (T : Finset (Fin 93)) (k : ℕ) :
    lc lines ρ l T k ^ 2 = (ρ ^ 2) ^ k * coef (fun ω ω' => h k (zl l ω) * h k (zl l ω')) T := by
  unfold lc coef zl
  rw [card_coin, mul_pow, ← pow_mul, mul_comm k 2, pow_mul, div_pow, pow_two (∑ ω, _), sum_mul_sum, pow_two (2 ^ 95 : ℝ)]
  exact congrArg (fun s => (ρ ^ 2) ^ k * (s / (2 ^ 95 * 2 ^ 95)))
    (sum_congr rfl fun ω _ => sum_congr rfl fun ω' _ => by ring)

theorem nT_hasSum {c : ℝ} (h0 : 0 ≤ c) (h1 : c < 1) (l : Fin H) (T : Finset (Fin 93)) :
    HasSum (fun k => c ^ k * lc lines 1 l T k ^ 2) (nT c l T) := by
  have hs := (hasSum_sum (s := univ) fun (ω : LCoin 93) _ => hasSum_sum (s := univ) fun (ω' : LCoin 93) _ =>
    ((herm_mehler c (zl l ω) (zl l ω') h0 h1).mul_right (chiT ω.1 T)).mul_right (chiT ω'.1 T)).div_const (2 ^ 95 * 2 ^ 95)
  unfold nT
  simp only [Kc_eq h0 h1]
  refine (congrArg (HasSum · _) (funext fun k => ?_)).mpr hs
  rw [lc_sq, one_pow, one_pow, one_mul, coef, ← mul_div_assoc, mul_sum]
  refine congrArg (· / (2 ^ 95 * 2 ^ 95 : ℝ)) (sum_congr rfl fun ω _ => ?_)
  rw [mul_sum]
  exact sum_congr rfl fun ω' _ => by ring

theorem nT_hasSum' {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) (l : Fin H) (T : Finset (Fin 93)) :
    HasSum (fun k => x ^ k * lc lines rho l T k ^ 2) (nT (x * (24 / 25)) l T) := by
  refine (congrArg (HasSum · _) (funext fun k => ?_)).mpr (nT_hasSum (by positivity) (by linarith) l T)
  rw [lc_sq, lc_sq, rho_sq, mul_pow]
  ring

theorem bessel {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) (l : Fin H) (T : Finset (Fin 93)) (s : Finset ℕ) :
    ∑ k ∈ s, x ^ k * lc lines rho l T k ^ 2 ≤ nT (x * (24 / 25)) l T :=
  sum_le_hasSum s (fun _ _ => by positivity) (nT_hasSum' h0 h1 l T)

theorem nT_empty (l : Fin H) : 1 ≤ nT (24 / 25) l ∅ ∧ nT (24 / 25) l ∅ ≤ 1 + 980 / 2 ^ 40 := by
  have hs := nT_hasSum' zero_le_one le_rfl l ∅
  simp only [one_pow, one_mul] at hs
  refine ⟨?_, hasSum_le_of_sum_le hs fun s => ?_⟩
  · have := sum_le_hasSum {0} (fun _ _ => sq_nonneg _) hs
    simpa [lc_zero] using this
  · obtain ⟨n, hn⟩ := s.exists_nat_subset_range
    have h2 : ∑ k ∈ range (n + 1), lc lines rho l ∅ k ^ 2 = ∑ k ∈ range (n + 1), Gen.dl lines rho l k ^ 2 + 1 := by
      rw [sum_range_succ', sum_range_succ', lc_zero]
      simp [Gen.dl]
    have h3 := Zero.line_X (Zero.typ l) rho_sq (n + 1)
    refine (sum_le_sum_of_subset_of_nonneg (hn.trans (range_mono n.le_succ)) fun _ _ _ => sq_nonneg _).trans ?_
    linarith

def mulS (σ ζ : Fin 93 → Bool) : Fin 93 → Bool := fun x => σ x == ζ x

lemma sgn_mulS (σ ζ : Fin 93 → Bool) (x : Fin 93) : sgn (mulS σ ζ) x = sgn σ x * sgn ζ x := by
  unfold sgn mulS
  cases σ x <;> cases ζ x <;> simp

noncomputable def mean (Φ : LCoin 93 → LCoin 93 → ℝ) (ζ : Fin 93 → Bool) : ℝ :=
  (∑ σ : Fin 93 → Bool, ∑ e : Bool × Bool, ∑ e' : Bool × Bool, Φ (σ, e) (mulS σ ζ, e')) / 2 ^ 97

theorem coef_sum (Φ : LCoin 93 → LCoin 93 → ℝ) (ζ : Fin 93 → Bool) : ∑ T, coef Φ T * chiT ζ T = mean Φ ζ := by
  have e : ∀ ω ω' : LCoin 93, ∑ T, Φ ω ω' * chiT ω.1 T * chiT ω'.1 T * chiT ζ T =
      Φ ω ω' * if mulS ω.1 ζ = ω'.1 then (2 : ℝ) ^ 93 else 0 := fun ω ω' => by
    rw [← chi_sum, mul_sum]
    refine sum_congr rfl fun T _ => ?_
    have : chiT (mulS ω.1 ζ) T = chiT ω.1 T * chiT ζ T := by simp only [chiT, sgn_mulS, prod_mul_distrib]
    rw [this]; ring
  simp only [coef, div_mul_eq_mul_div, ← sum_div, sum_mul]
  rw [sum_comm, sum_congr rfl fun ω _ => sum_comm, sum_congr rfl fun ω _ => sum_congr rfl fun ω' _ => e ω ω', mean,
    Fintype.sum_prod_type, div_eq_div_iff (by positivity) (by positivity), sum_mul, sum_mul]
  refine sum_congr rfl fun σ _ => ?_
  rw [sum_mul, sum_mul]
  refine sum_congr rfl fun e1 _ => ?_
  rw [Fintype.sum_prod_type, sum_comm, sum_mul, sum_mul]
  refine sum_congr rfl fun e2 _ => ?_
  simp only [mul_ite, mul_zero, sum_ite_eq, mem_univ, if_true]
  ring

lemma DeltaW_eq (n : Fin H → Finset (Fin 93) → ℝ) (l : Fin H) (ζ : Fin 93 → Bool) :
    DeltaW n l ζ = ∑ T, n l T * chiT ζ T - n l ∅ := by
  rw [DeltaW, ← add_sum_erase univ (fun T => n l T * chiT ζ T) (mem_univ ∅)]
  simp [chiT]

section gen
variable {ι Pt : Type} [Fintype ι] [DecidableEq ι] [Fintype Pt] [DecidableEq Pt]

lemma gen_avg (G : PLines ι Pt 93) (n : ι → Finset (Fin 93) → ℝ) (w : ℝ) :
    ∑ S ∈ univ.filter (EvenS G), w ^ (lns S).card * ∏ l ∈ lns S, n l (S l) =
      avg fun ζ : Pt → Bool => ∏ l, (1 + w * ∑ T ∈ (univ : Finset (Finset (Fin 93))).erase ∅,
        n l T * chiT (fun k => ζ (G.pt l k)) T) := by
  let cf : ι → Finset (Fin 93) → ℝ := fun l T => if T = ∅ then 1 else w * n l T
  have e1 : ∀ (ζ : Pt → Bool) l, 1 + w * ∑ T ∈ (univ : Finset (Finset (Fin 93))).erase ∅,
      n l T * chiT (fun k => ζ (G.pt l k)) T = ∑ T, cf l T * ∏ x ∈ T, sgn ζ (G.pt l x) := fun ζ l => by
    rw [← add_sum_erase univ _ (mem_univ ∅), mul_sum]
    simp only [cf, if_true, prod_empty, mul_one]
    exact congrArg (1 + ·) (sum_congr rfl fun T hT => by rw [if_neg (ne_of_mem_erase hT), mul_assoc]; rfl)
  have e2 : ∀ S : Names.Sub ι 93, ∏ l, cf l (S l) = w ^ (lns S).card * ∏ l ∈ lns S, n l (S l) := fun S => by
    rw [← prod_subset (subset_univ (lns S)) fun l _ hl => by simp only [cf, S_empty hl, if_true], ← prod_const,
      ← prod_mul_distrib]
    exact prod_congr rfl fun l hl => if_neg (mem_filter.1 hl).2.ne_empty
  simp only [avg, e1, Fintype.prod_sum, prod_mul_distrib]
  rw [sum_comm, sum_div, sum_filter]
  refine sum_congr rfl fun S _ => ?_
  rw [← mul_sum, sum_pts, e2]
  split_ifs
  · simp
  · simp

end gen

theorem genW_eq (n : Fin H → Finset (Fin 93) → ℝ) (w : ℝ) :
    genW n w = avg fun ζ : Point → Bool => ∏ l, (1 + w * DeltaW n l fun k => ζ (point l k)) :=
  gen_avg lines n w

end MoulinTracked.Proof.Lines35.Kern
