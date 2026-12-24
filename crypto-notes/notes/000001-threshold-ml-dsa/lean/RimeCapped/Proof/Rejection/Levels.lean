import RimeCapped.Proof.Rejection.Signer
import Common.Tools.ChallengeLaw
/-! # Means over a uniform set and the challenge of a fresh value -/
noncomputable section
namespace RimeCapped.Reject
open Classical Finset Function Real Common Row
open scoped ENNReal
variable {ρ : Row} {κ : Choice} {g : Seed → Out} {x : Pair}
attribute [local irreducible] Ball

/-! ## A balanced table -/
/-- The first 48 bytes of a uniform answer are uniform. -/
theorem mean_seed (φ : Seed → ℝ≥0∞) : mean (unif Out) (fun o => φ fun i => (take 48 o).getD i 0) = mean (unif Seed) φ := by
  let e : Seed × (Fin 208 → Fin 256) ≃ Out := Fin.appendEquiv 48 208
  have he (v : Seed × (Fin 208 → Fin 256)) : (fun i : Fin 48 => (take 48 (e v)).getD i 0) = v.1 := funext fun i => by
    rw [take, ← Fin.ofFn_take_eq_take_ofFn (by norm_num : 48 ≤ 256), List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn, Fin.take_apply]
    exact Fin.append_left v.1 v.2 i
  rw [← mean_unif_congr e, mean_unif_prod]
  simp only [he, mean_const]
theorem mean_chal (hg : Balanced g) (f : Challenge → ℝ≥0∞) (h0 : ∀ c ∉ Ball, f c = 0) :
    mean (unif Out) (fun o => f (chal g o)) ≤ .ofReal (1 + 1 / 2 ^ 74) * ((∑ c ∈ Ball, f c) / #Ball) := by
  have e : mean (unif Out) (fun o => f (chal g o)) = mean ((fun s => sampleInBall (g s)) <$> unif Seed) f := by
    rw [mean_map']; exact mean_seed fun s => f (sampleInBall (g s))
  rw [e, mean, tsum_eq_sum (s := Ball) fun c hc => by rw [h0 c hc, mul_zero], ENNReal.div_eq_inv_mul, ← mul_assoc, mul_sum]
  refine sum_le_sum fun c hc => mul_le_mul_left ((hg c hc).trans_eq ?_) _
  rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.2 Ball_nonempty.card_pos), ENNReal.ofReal_natCast, div_eq_mul_inv]

/-! ## Uniform pairs -/
/-- The mean over a uniform pair of a set and a challenge of weight 49. -/
def pairMean (F : Places ρ.m × Challenge → ℝ≥0∞) : ℝ≥0∞ := (∑ y ∈ univ ×ˢ Ball, F y) / (Fintype.card (Places ρ.m) * #Ball)
theorem sets_le (hg : Balanced g) (F : Places ρ.m × Challenge → ℝ≥0∞) (h0 : ∀ y, y.2 ∉ Ball → F y = 0) :
    (∑ I, mean (unif Out) fun o => F (I, chal g o)) / Fintype.card (Places ρ.m) ≤ .ofReal (1 + 1 / 2 ^ 74) * pairMean F := by
  refine (ENNReal.div_le_div_right (sum_le_sum fun I _ => mean_chal hg (fun c => F (I, c)) fun c hc => h0 (I, c) hc) _).trans_eq ?_
  rw [pairMean, sum_product, ← mul_sum, mul_div_assoc]
  simp only [div_eq_mul_inv, ← sum_mul]
  rw [ENNReal.mul_inv (.inr (ENNReal.natCast_ne_top _)) (.inl (ENNReal.natCast_ne_top _)), mul_assoc, mul_comm (_ : ℝ≥0∞)⁻¹]
theorem pairMean_mono {F F' : Places ρ.m × Challenge → ℝ≥0∞} (h : ∀ y, F y ≤ F' y) : pairMean F ≤ pairMean F' :=
  ENNReal.div_le_div_right (sum_le_sum fun y _ => h y) _
theorem pairMean_add (F F' : Places ρ.m × Challenge → ℝ≥0∞) : pairMean (fun y => F y + F' y) = pairMean F + pairMean F' := by
  simp only [pairMean, sum_add_distrib, ENNReal.add_div]
theorem pairMean_const (a : ℝ≥0∞) : pairMean (ρ := ρ) (fun _ => a) ≤ a := by
  rw [pairMean, sum_const, card_product, card_univ, nsmul_eq_mul, Nat.cast_mul, mul_comm _ a, mul_div_assoc]
  exact mul_le_of_le_one_right' ENNReal.div_self_le_one
theorem pairMean_sum (s : Finset ℕ) (a : ℕ → ℝ≥0∞) (F : ℕ → Places ρ.m × Challenge → ℝ≥0∞) :
    pairMean (fun y => ∑ z ∈ s, a z * F z y) = ∑ z ∈ s, a z * pairMean (F z) := by
  simp only [pairMean, div_eq_mul_inv, ← mul_assoc, ← sum_mul]
  rw [sum_comm]; simp only [mul_sum]
theorem pairMean_ind (h : ρ.m ≤ 256) (E : Places ρ.m × Challenge → Prop) : pairMean (fun y => ind (E y)) = .ofReal (share ρ E) := by
  have := places_nonempty h
  rw [share, ENNReal.ofReal_div_of_pos (mul_pos (Nat.cast_pos.2 Fintype.card_pos) (Nat.cast_pos.2 Ball_nonempty.card_pos)),
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, pairMean, card_filter]
  simp only [ind, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

/-! ## The levels -/
theorem level_le (F : Fit ρ κ) {z z' : ℕ} (h : z ≤ z') (h' : z' ≤ ρ.Z) : ρ.level z ≤ ρ.level z' := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact (ih (Nat.le_of_succ_le h')).trans (F.levels.2 _ h').1
theorem level_mem (F : Fit ρ κ) {z : ℕ} (h : z ≤ ρ.Z) : ρ.level z ∈ Set.Icc 0 (ρ.level ρ.Z) :=
  ⟨F.levels.1.trans (level_le F z.zero_le h), level_le F h le_rfl⟩
/-- ψ does not fall up to ν_Z, and is not negative there. -/
theorem psi_mono (h : Prices) (F : Fit ρ κ) : MonotoneOn (κ.psi ρ.M) (Set.Icc 0 (ρ.level ρ.Z)) ∧ 0 ≤ κ.psi ρ.M 0 := by
  obtain ⟨f, f0⟩ := (h ρ κ F).1 (κ.flagCost ρ.M) (by simp)
  obtain ⟨r, -⟩ := (h ρ κ F).1 (κ.releaseCost ρ.M) (by simp)
  obtain ⟨M, -, R, -⟩ := F.orders
  have M0 : 0 ≤ 1 / ρ.M := by positivity
  have M1 : 0 ≤ 1 - 1 / ρ.M := sub_nonneg.2 ((div_le_one (by linarith)).2 M.le)
  have R0 : 0 ≤ κ.R := by linarith
  refine ⟨fun a ha b hb l => ?_, ?_⟩
  · have := f ha hb l; have := r ha hb l
    unfold Choice.psi; gcongr
  · have a := one_le_exp (mul_nonneg R0 f0)
    have b := one_le_exp (add_nonneg (mul_nonneg R0 f0) (mul_nonneg R0 (le_max_right (κ.releaseCost ρ.M 0 - κ.Γ0) 0)))
    unfold Choice.psi; nlinarith
/-- Summation by parts. -/
theorem le_levels {f : ℝ → ℝ} {l : ℕ → ℝ} {b ν : ℝ} (hf : MonotoneOn f (Set.Icc 0 b)) (h0 : 0 ≤ ν) : ∀ Z, (∀ z ≤ Z, l z ∈ Set.Icc 0 b) →
    (∀ z < Z, l z ≤ l (z + 1)) → ν ≤ l Z → f ν ≤ f (l 0) + ∑ z ∈ range Z, if l z < ν then f (l (z + 1)) - f (l z) else 0
  | 0, m, _, h => by simpa using hf ⟨h0, h.trans (m 0 le_rfl).2⟩ (m 0 le_rfl) h
  | Z + 1, m, s, h => by
    rw [sum_range_succ]
    split_ifs with c
    · have below (z : ℕ) (hz : z ≤ Z) : l z ≤ l Z := by
        induction hz using Nat.decreasingInduction with
        | self => exact le_rfl
        | of_succ k hk ih => exact (s k (by omega)).trans ih
      rw [sum_congr rfl fun z hz => if_pos ((below z (mem_range.1 hz).le).trans_lt c), sum_range_sub fun z => f (l z)]
      have := hf ⟨h0, h.trans (m _ le_rfl).2⟩ (m _ le_rfl) h
      linarith
    · simpa using le_levels hf h0 Z (fun z hz => m z (by omega)) (fun z hz => s z (by omega)) (not_lt.1 c)

theorem nu_nonneg (I : Places ρ.m) (c : Challenge) (v : Centre) : 0 ≤ nu I c v := sqrt_nonneg _
attribute [local irreducible] chal nu
theorem levels_of (h : Prices) : Levels := by
  intro ρ κ F g x hg key
  have ball {I : Places ρ.m} {c : Challenge} (a : ρ.admits I c) : c ∈ Ball := (F.passes c (F.admits I c a).1).1
  have e0 : (0 : ℝ) ≤ 1 + 1 / 2 ^ 74 := by positivity
  obtain ⟨mono, zero⟩ := psi_mono h F
  have step (z : ℕ) (hz : z ∈ range ρ.Z) : 0 ≤ κ.psi ρ.M (ρ.level (z + 1)) - κ.psi ρ.M (ρ.level z) := sub_nonneg.2
    (mono (level_mem F (mem_range.1 hz).le) (level_mem F (mem_range.1 hz)) (F.levels.2 z (mem_range.1 hz)).1)
  have first : 0 ≤ κ.psi ρ.M (ρ.level 0) := zero.trans (mono ⟨le_rfl, (level_mem F le_rfl).1⟩ (level_mem F ρ.Z.zero_le) F.levels.1)
  have rate (z : ℕ) (hz : z ∈ range ρ.Z) : 0 ≤ κ.p z := (F.levels.2 z (mem_range.1 hz)).2.1.le
  refine ⟨?_, ?_, add_nonneg first (sum_nonneg fun z hz => mul_nonneg (rate z hz) (step z hz))⟩
  · refine (sets_le hg (fun y => ind (ρ.Over x (ρ.level ρ.Z) y)) fun y hy => ind_neg fun o => hy (ball o.1)).trans ?_
    rw [pairMean_ind F.sizes.2.2.1, ENNReal.ofReal_mul e0]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal key.2) _
  · let G (y : Places ρ.m × Challenge) : ℝ≥0∞ := ind (ρ.admits y.1 y.2) * (.ofReal (κ.psi ρ.M (ρ.level 0)) + ∑ z ∈ range ρ.Z,
      .ofReal (κ.psi ρ.M (ρ.level (z + 1)) - κ.psi ρ.M (ρ.level z)) * ind (ρ.Over x (ρ.level z) y))
    have below (I : Places ρ.m) : psiMean κ g x I ≤ mean (unif Out) fun o => G (I, chal g o) := mean_mono _ fun o _ => by
      dsimp only [G]
      split_ifs with c
      · rw [ind_pos c.1, one_mul]
        refine (ENNReal.ofReal_le_ofReal (le_levels mono (nu_nonneg ..) ρ.Z (fun z => level_mem F) (fun z hz => (F.levels.2 z hz).1) c.2)).trans
          (ENNReal.ofReal_add_le.trans (add_le_add_right ?_ _))
        rw [ENNReal.ofReal_sum_of_nonneg fun z hz => by split_ifs; exacts [step z hz, le_rfl]]
        refine sum_le_sum fun z _ => ?_
        split_ifs with d
        · rw [ind_pos (show ρ.Over x (ρ.level z) (I, chal g o) from And.intro c.1 d), mul_one]
        · simp
      · exact zero_le
    refine (ENNReal.div_le_div_right (sum_le_sum fun I _ => below I) _).trans
      ((sets_le hg G fun y hy => mul_eq_zero_of_left (ind_neg fun o => hy (ball o)) _).trans ?_)
    rw [ENNReal.ofReal_mul e0]
    refine mul_le_mul_right ((pairMean_mono fun y => mul_le_of_le_one_left' (ind_le_one _)).trans ?_) _
    rw [pairMean_add, pairMean_sum, bracket, ENNReal.ofReal_add first (sum_nonneg fun z hz => mul_nonneg (rate z hz) (step z hz)),
      ENNReal.ofReal_sum_of_nonneg fun z hz => mul_nonneg (rate z hz) (step z hz)]
    refine add_le_add (pairMean_const _) (sum_le_sum fun z hz => ?_)
    rw [pairMean_ind F.sizes.2.2.1, ENNReal.ofReal_mul (rate z hz), mul_comm]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (key.1 z (mem_range.1 hz))) _
end RimeCapped.Reject
