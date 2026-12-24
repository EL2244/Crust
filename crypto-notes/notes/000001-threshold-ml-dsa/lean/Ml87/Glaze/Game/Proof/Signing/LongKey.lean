import Ml87.Glaze.Game.Proof.Signing.PartsPlan
import Ml87.Glaze.Game.Proof.Keys
import Ml87.Glaze.Common.Tools.Subgaussian
import Ml87.Glaze.Common.Tools.GaussTail
import Ml87.Glaze.Common.Tools.RingConj
import Ml87.Glaze.Common.Tools.Challenge
-- A copy of `Glaze.Game.Proof.Signing.LongKey` at the constants of ML-DSA-87.
/-! # Most keys are short -/
noncomputable section
namespace Glaze.Game.Signing
open Common hiding Vec
open Common.Subgaussian JointTest Classical Real
open Finset hiding image pi
open scoped ENNReal
namespace Lengths
variable {X ι κ : Type} [Fintype ι] [Fintype κ] {P : PMF X} {φ : X → ι → ℝ} {v : ℝ}

theorem proxy_sum (h : Proxy P φ v) : Proxy (pi fun _ : κ => P) (fun s i => ∑ k, φ (s k) i) (Fintype.card κ * v) := fun a => by
  simp only [mul_sum]
  simp only [sum_comm (s := (univ : Finset ι)) (t := (univ : Finset κ)), ofReal_exp_sum (univ : Finset κ)]
  rw [mean_pi_prod (fun _ => P) fun _ x => .ofReal (exp (∑ i, a i * φ x i))]
  refine (prod_le_prod' fun _ _ => h a).trans_eq ?_
  rw [← ofReal_exp_sum, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
  congr 2; ring
theorem proxy_tail (h : Proxy P φ v) {r : ℝ} (hr : 0 < r) (hv : v = r ^ 2) (a : ι → ℝ) (ha : ∑ i, a i ^ 2 ≤ 64) :
    mean P (fun x => ind ¬ |∑ i, a i * φ x i| ≤ 9.3 * 8 * r) ≤ .ofReal (2 * exp (-43)) := by
  have one (a : ι → ℝ) (ha : ∑ i, a i ^ 2 ≤ 64) : mean P (fun x => ind (9.3 * 8 * r ≤ ∑ i, a i * φ x i)) ≤ .ofReal (exp (-43)) := by
    have k := h fun i => 9.3 / (8 * r) * a i
    simp only [mul_assoc, mul_pow, ← mul_sum] at k
    refine (Gauss.chernoff _ (fun x => ∑ i, a i * φ x i) (by positivity) k).trans (ENNReal.ofReal_le_ofReal (exp_le_exp.2 ?_))
    have e : v * (9.3 / (8 * r)) ^ 2 = 9.3 ^ 2 / 64 := by rw [hv]; field_simp; norm_num
    have f : 9.3 / (8 * r) * (9.3 * 8 * r) = 9.3 ^ 2 := by field_simp
    rw [← mul_assoc, e, f]
    linarith
  rw [two_mul, ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le]
  refine le_trans (mean_ind_mono _ fun x _ hx => ?_)
    ((mean_ind_or_le _ _ _).trans (add_le_add (one a ha) (one (-a) (by simpa using ha))))
  simpa only [Pi.neg_apply, neg_mul, sum_neg_distrib] using le_abs.1 (not_le.1 hx).le
/-- A coefficient of `c v` is a linear form in `v` of the length of `c`. -/
theorem exists_form {n : ℕ} (c : Chal) (j : Fin (n * 256)) : ∃ a : Fin (n * 256) → ℝ, ∑ i, a i ^ 2 = ∑ k, (c k : ℝ) ^ 2 ∧
    ∀ y : Common.Vec n ℤ, ((scale c y j : ℤ) : ℝ) = ∑ i, a i * y i := by
  have e (p : Fin n) (k : Fin 256) : (finProdFinEquiv (p, k)).divNat = p ∧ (finProdFinEquiv (p, k)).modNat = k := by
    simpa only [finProdFinEquiv_symm_apply, Prod.mk.injEq] using finProdFinEquiv.symm_apply_apply (p, k)
  refine ⟨fun i => if i.divNat = j.divNat then (if i.modNat ≤ j.modNat then c (j.modNat - i.modNat) else -c (j.modNat - i.modNat)) else 0,
    ?_, fun y => ?_⟩ <;> rw [Negacyclic.sum_places, sum_eq_single j.divNat (fun p _ h => by simp [e, h]) (by simp)]
  · rw [← (Equiv.subLeft j.modNat).sum_comp fun k => (c k : ℝ) ^ 2]
    exact sum_congr rfl fun k _ => by simp only [e, if_true, Equiv.subLeft_apply]; split_ifs <;> ring
  · simp only [e, if_true, scale, ringMul]
    push_cast; rfl

variable {ρ : Row}
theorem rows_var : ∀ ρ ∈ rows, 0 < ρ.α ∧ (∀ a ∈ ρ.α₀, 0 < a) ∧ ρ.T - 1 ≤ ρ.N := by decide +kernel
theorem rows_widths : ∀ ρ ∈ rows, ρ.width.1 = 1 ∧ 0 < ρ.width.2 := by decide +kernel
theorem width_pos (h : ρ ∈ rows) : (0 : ℝ) < ρ.width.1 ∧ (0 : ℝ) < ρ.width.2 :=
  ⟨by rw [(rows_widths ρ h).1]; norm_num, Rat.cast_pos.2 (rows_widths ρ h).2⟩
theorem var_pos (h : ρ ∈ rows) : 0 < keyVar ρ := by
  obtain ⟨a, b, c⟩ := rows_var ρ h
  have := Nat.choose_pos c
  rw [keyVar, Rat.cast_pos]
  cases e : ρ.α₀ with
  | none => exact mul_pos (Nat.cast_pos.2 this) a
  | some x => exact b x e
theorem secret_proxy (h : ρ ∈ rows) (φ : Pair →+ ι → ℝ) {r : ℝ} (one : ∀ a, 0 < a → Proxy (wide ρ a) φ (r * a)) :
    Proxy (deal ρ) (fun d => φ d.secret) (r * keyVar ρ) := fun a => by
  obtain ⟨h1, h2, -⟩ := rows_var ρ h
  have at' (p : Finset (Party ρ) → PMF Pair) (g : Pair → ℝ≥0∞) : mean (pi p) (fun e => g (e ∅)) = mean (p ∅) g := by
    simpa using mean_pi_apart p ∅ g (fun _ => 1) fun _ _ => rfl
  simp only [deal, mean_bind', mean_pure', indep_eq_pi, Deal.secret]
  simp only [fun p (s : Pair) => at' p fun u => .ofReal (exp (∑ i, a i * φ (s - u) i)), Row.noise, if_true, keyVar]
  cases e : ρ.α₀ with
  | none =>
    have k := proxy_sum (κ := PieceSet ρ) (one ρ.α (Rat.cast_pos.2 h1)) a
    rw [Fintype.card_finset_len, Fintype.card_fin, mul_left_comm] at k
    simpa only [Option.elim_none, mean_pure', sub_zero, map_sum, Finset.sum_apply, Option.getD_none, Rat.cast_mul, Rat.cast_natCast] using k
  | some x =>
    simpa [neg_sq] using one x (Rat.cast_pos.2 (h2 x e)) (-a)
/-- The two parts, over the reals. -/
def first : Pair →+ Fin (7 * 256) → ℝ := .mk' (fun x i => x.1 i) fun _ _ => funext fun _ => Int.cast_add ..
def second : Pair →+ Fin (8 * 256) → ℝ := .mk' (fun x i => x.2 i) fun _ _ => funext fun _ => Int.cast_add ..
theorem proxy_each {n : ℕ} {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    Proxy (each n fun _ => gauss (√a * r)) (fun x i => (x i : ℝ)) (r ^ 2 * a) := by
  have := (proxy_gauss (s := √a * r) (by positivity)).pi (ι := Fin n)
  rwa [pi_eq_each, mul_pow, sq_sqrt ha.le, mul_comm a] at this
theorem first_proxy (h : ρ ∈ rows) : Proxy (deal ρ) (fun d i => (d.secret.1 i : ℝ)) (ρ.width.1 ^ 2 * keyVar ρ) :=
  secret_proxy h first fun a ha b => by
    simpa only [wide, gauss₂, mean_bind', mean_pure', first, AddMonoidHom.mk'_apply, mean_const] using proxy_each ha (width_pos h).1 b
theorem second_proxy (h : ρ ∈ rows) : Proxy (deal ρ) (fun d i => (d.secret.2 i : ℝ)) (ρ.width.2 ^ 2 * keyVar ρ) :=
  secret_proxy h second fun a ha b => by
    simpa only [wide, gauss₂, mean_bind', mean_pure', second, AddMonoidHom.mk'_apply, mean_const] using proxy_each ha (width_pos h).2 b
theorem part_tail {n : ℕ} {f : X → Common.Vec n ℤ} {r : ℝ} (h : Proxy P (fun x i => (f x i : ℝ)) (r ^ 2 * v)) (hr : 0 < r) (hv : 0 < v) (o : Out) :
    mean P (fun x => ind ¬ ∀ j, |((scale (sampleInBall o) (f x) j : ℤ) : ℝ)| ≤ 9.3 * 8 * r * √v) ≤ .ofReal (n * 512 * exp (-43)) := by
  refine (mean_ind_mono _ fun x _ hx => ?_).trans ((mean_ind_exists_le univ P fun j x =>
    ¬ |((scale (sampleInBall o) (f x) j : ℤ) : ℝ)| ≤ 9.3 * 8 * r * √v).trans ((sum_le_card_nsmul _ _ (.ofReal (2 * exp (-43))) fun j _ => ?_).trans_eq ?_))
  · exact (not_forall.1 hx).imp fun j k => ⟨mem_univ j, k⟩
  · obtain ⟨a, h1, h2⟩ := exists_form (sampleInBall o) j
    simp only [h2, mul_assoc _ r]
    refine proxy_tail h (by positivity) (by rw [mul_pow, sq_sqrt hv.le]) a ?_
    rw [h1, ← square_cast]
    exact_mod_cast (sampleInBall_square o).trans (by norm_num)
  · rw [card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; push_cast; ring
theorem exp_neg_le (n : ℕ) : exp (-n) ≤ 0.368 ^ n := by
  rw [← mul_neg_one, exp_nat_mul]
  exact pow_le_pow_left₀ (exp_pos _).le (exp_neg_one_lt_d9.le.trans (by norm_num)) _
end Lengths
open Lengths

theorem shortMostly : ShortMostly := by
  intro ρ h
  have v := var_pos h
  obtain ⟨w1, w2⟩ := width_pos h
  have : Countable (Deal ρ) := Function.Injective.countable (f := fun d => (d.piece, d.estimate)) fun ⟨_, _⟩ ⟨_, _⟩ e => by
    cases e; rfl
  have len := (first_proxy h).len (by positivity) (y := 0.35) (T := 1792 * 1.35 * ρ.width.1 ^ 2 * keyVar ρ) (by norm_num)
    (by rw [Fintype.card_fin]; push_cast; linarith)
  have cap := Common.markov (deal ρ) (fun d => mean (Common.unif Out) fun o => ind ¬ Capped d (sampleInBall o)) (.ofReal 0.000002)
  rw [mean_comm] at cap
  have each (o : Out) : mean (deal ρ) (fun d => ind ¬ Capped d (sampleInBall o)) ≤ .ofReal (0.000002 * 9e-10) := by
    simp only [Capped, not_and_or]
    refine (mean_ind_or_le ..).trans ((add_le_add (part_tail (first_proxy h) w1 v o)
      (part_tail (second_proxy h) w2 v o)).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    have := exp_neg_le 43
    exact ENNReal.ofReal_le_ofReal (by norm_num at this ⊢; linarith)
  replace cap := cap.trans (mean_le _ fun o _ => each o)
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.mul_le_mul_iff_right (by norm_num) ENNReal.ofReal_ne_top] at cap
  simp only [ShortKey, not_and_or]
  refine (mean_ind_or_le ..).trans ((add_le_add ((mean_mono _ fun d _ => ?_).trans len)
    ((mean_ind_mono _ fun d _ k => (not_le.1 k).le).trans cap)).trans ?_)
  · split_ifs with k
    exacts [(ind_neg (not_not.2 k)).le, ind_le_one _]
  · have e : exp (-(Fintype.card (Fin (7 * 256)) * 0.35 ^ 2 / (4 * (1 + 0.35)))) ≤ 0.368 ^ 29 :=
      (exp_le_exp.2 (by norm_num)).trans (exp_neg_le 29)
    rw [← ENNReal.ofReal_add (by positivity) (by norm_num), ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_inv_of_pos (by norm_num),
      ← ENNReal.ofReal_pow (by norm_num)]
    exact ENNReal.ofReal_le_ofReal ((add_le_add e le_rfl).trans (by norm_num))

end Glaze.Game.Signing
