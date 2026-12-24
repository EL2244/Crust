import RimeCapped.Proof.Any.Check.Tilt
import RimeCapped.Proof.Check.KeyCheck
import Common.Tools.Renyi
/-! # Lemma 1 for any signer set: the check on rests

The count of the fixed set holds for each rest, a union covers all pairs of a holder and a signer set, and Hölder's inequality carries the bound to the samplers. -/
noncomputable section
namespace RimeCapped.Any
open Classical Finset Real Common Row RimeCapped.Check
open scoped ENNReal
variable {G : Sharing} {κ : Choice} {ℓ : ℕ}

namespace Check
/-- The real vector x is good. -/
def GoodRest (κ : Choice) (ℓ : ℕ) (x : Centre) : Prop :=
  (∀ z < G.ρ.Z, share G.ρ (Over x (G.ρ.level z)) ≤ κ.p z) ∧ share G.ρ (Over x (G.ρ.level G.ρ.Z)) ≤ 2 ^ ℓ * topRate G.ρ
section One
variable {X : Type} {P : PMF X} {φ : X → Centre} (F : Fit G κ ℓ) (hm : ∀ (I : Places G.ρ.m) c, Admissible I c →
  mean P (fun x => .ofReal (exp (G.ρ.χ * nu I c (φ x) ^ 2 - G.ρ.excess (φ x)))) ≤ 2 * .ofReal (exp G.ρ.Ω0))
include F hm

theorem over_pair {ν : ℝ} (hν : 0 ≤ ν) (y : Places G.ρ.m × Challenge) :
    mean P (fun x => ind (G.ρ.excess (φ x) ≤ 0 ∧ Over (φ x) ν y)) ≤ .ofReal (meanRate G.ρ ν) := by
  by_cases h : G.ρ.admits y.1 y.2
  · have χ := F.row.1.pieces.2.2.1
    calc _ ≤ mean P fun x => .ofReal (exp (-(G.ρ.χ * ν ^ 2))) * .ofReal (exp (G.ρ.χ * nu y.1 y.2 (φ x) ^ 2 - G.ρ.excess (φ x))) :=
          mean_mono _ fun x _ => by
            by_cases hx : G.ρ.excess (φ x) ≤ 0 ∧ Over (φ x) ν y
            · rw [ind_pos hx, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, ENNReal.one_le_ofReal, one_le_exp_iff]
              linarith [hx.1, mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hν hx.2.2.le 2) χ.le]
            · simp [ind_neg hx]
      _ ≤ .ofReal (exp (-(G.ρ.χ * ν ^ 2))) * (2 * .ofReal (exp G.ρ.Ω0)) := by
          rw [mean_mul]; exact mul_le_mul_right (hm _ _ (F.row.1.admits _ _ h).2) _
      _ = _ := by
          rw [meanRate, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, sub_eq_neg_add, exp_add, ENNReal.ofReal_mul (exp_pos _).le,
            mul_left_comm]
  · simp [Over, h]

theorem over_share {ν : ℝ} (hν : 0 ≤ ν) :
    mean P (fun x => ind (G.ρ.excess (φ x) ≤ 0) * .ofReal (share G.ρ (Over (φ x) ν))) ≤ .ofReal (meanRate G.ρ ν) := by
  set S : Finset (Places G.ρ.m × Challenge) := univ ×ˢ Ball with hS
  have card : (Fintype.card (Places G.ρ.m) * #Ball : ℝ) = #S := by rw [hS, card_product, card_univ, Nat.cast_mul]
  rcases S.eq_empty_or_nonempty with h | h
  · have zero (E) : share G.ρ E = 0 := by rw [share, card, h, card_empty, Nat.cast_zero, div_zero]
    simp only [zero, ENNReal.ofReal_zero, mul_zero, mean_const, zero_le]
  have pos : (0 : ℝ) < #S := Nat.cast_pos.2 h.card_pos
  have e (x : X) : ind (G.ρ.excess (φ x) ≤ 0) * .ofReal (share G.ρ (Over (φ x) ν)) =
      (#S : ℝ≥0∞)⁻¹ * ∑ y ∈ S, ind (G.ρ.excess (φ x) ≤ 0 ∧ Over (φ x) ν y) := by
    simp only [ind_and, ← mul_sum]
    rw [mul_left_comm, share, card, ← hS, ENNReal.ofReal_div_of_pos pos, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, ENNReal.div_eq_inv_mul,
      card_filter]
    simp only [ind, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  simp only [e]
  rw [mean_mul, mean_sum]
  refine (mul_le_mul_right (sum_le_card_nsmul S _ _ fun y _ => over_pair F hm hν y) _).trans_eq ?_
  rw [nsmul_eq_mul, ← mul_assoc, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 h.card_pos.ne') (ENNReal.natCast_ne_top _), one_mul]

theorem over_rate {ν p : ℝ} (hν : 0 ≤ ν) (hp : 0 < p) :
    mean P (fun x => ind (G.ρ.excess (φ x) ≤ 0 ∧ p < share G.ρ (Over (φ x) ν))) ≤ .ofReal (min 1 (meanRate G.ρ ν / p)) := by
  rw [ENNReal.ofReal_min, ENNReal.ofReal_one, le_min_iff, ENNReal.ofReal_div_of_pos hp,
    ENNReal.le_div_iff_mul_le (.inl (ENNReal.ofReal_pos.2 hp).ne') (.inl ENNReal.ofReal_ne_top), ← mean_mul_const]
  refine ⟨mean_ind_le_one .., le_trans (mean_mono _ fun x _ => ?_) (over_share F hm hν)⟩
  by_cases hx : G.ρ.excess (φ x) ≤ 0 ∧ p < share G.ρ (Over (φ x) ν)
  · rw [ind_pos hx, ind_pos hx.1]; exact mul_le_mul_right (ENNReal.ofReal_le_ofReal hx.2.le) _
  · simp [ind_neg hx]

/-- One rest passes its check and is not good. -/
theorem one_rest {D : Draws G} (N : D.Near κ) : mean P (fun x => mean D.samples fun s => ind (G.check (φ x) s ∧ ¬ GoodRest (G := G) κ ℓ (φ x))) ≤
    .ofReal ((G.ρ.Z + 1) / 2 ^ (130 + ℓ)) := by
  let bad (z : ℕ) (p : ℝ) (x : X) : Prop := G.ρ.excess (φ x) ≤ 0 ∧ p < share G.ρ (Over (φ x) (G.ρ.level z))
  have lv := F.row.1.levels.2
  have one (x : X) : mean D.samples (fun s => ind (G.check (φ x) s ∧ ¬ GoodRest (G := G) κ ℓ (φ x))) ≤
      ∑ z ∈ range G.ρ.Z, ind (bad z (κ.p z) x) * .ofReal (binomial G.ρ.nc (G.ρ.count z) (κ.p z)) + ind (bad G.ρ.Z (2 ^ ℓ * topRate G.ρ) x) := by
    by_cases top : bad G.ρ.Z (2 ^ ℓ * topRate G.ρ) x
    · exact (mean_ind_le_one ..).trans (ind_pos top ▸ le_add_self)
    by_cases h : ∃ z < G.ρ.Z, bad z (κ.p z) x
    · obtain ⟨z, hz, b⟩ := h
      refine le_trans ?_ (le_add_right (single_le_sum (f := fun z => ind (bad z (κ.p z) x) * .ofReal (binomial G.ρ.nc (G.ρ.count z) (κ.p z)))
        (fun _ _ => zero_le) (mem_range.2 hz)))
      rw [ind_pos b, one_mul]
      refine le_trans (mean_ind_mono _ fun s _ hs => ?_)
        (few_hits D.pair (fun s => ∀ y ∈ s, Over (φ x) (G.ρ.level z) y) (lv z hz).2.1.le (b.2.le.trans (N.pair _)) G.ρ.nc (G.ρ.count z))
      convert (F.check _ s hs.1).2 z hz
    · refine le_of_eq_of_le ((mean_ind_eq_zero ..).2 fun s _ hs => hs.2 ?_) zero_le
      have ex := (F.check _ s hs.1).1
      exact ⟨fun z hz => not_lt.1 fun lt => h ⟨z, hz, ex, lt⟩, not_lt.1 fun lt => top ⟨ex, lt⟩⟩
  have rate : 0 < meanRate G.ρ (G.ρ.level G.ρ.Z) := by unfold meanRate; positivity
  have low (z : ℕ) (hz : z ∈ range G.ρ.Z) : mean P (fun x => ind (bad z (κ.p z) x) * .ofReal (binomial G.ρ.nc (G.ρ.count z) (κ.p z))) ≤
      .ofReal (1 / 2 ^ (130 + ℓ)) := by
    obtain ⟨-, p0, p1, -⟩ := lv z (mem_range.1 hz)
    rw [mean_mul_const, mul_comm]
    refine (mul_le_mul_right (over_rate F hm (level_nonneg F.row.1 z (mem_range.1 hz).le) p0) _).trans ?_
    rw [← ENNReal.ofReal_mul (binomial_nonneg p0.le p1)]
    exact ENNReal.ofReal_le_ofReal (F.levels.2 z (mem_range.1 hz))
  have high : mean P (fun x => ind (bad G.ρ.Z (2 ^ ℓ * topRate G.ρ) x)) ≤ .ofReal (1 / 2 ^ (130 + ℓ)) :=
    (over_rate F hm (level_nonneg F.row.1 _ le_rfl) (by unfold topRate; positivity)).trans
      (ENNReal.ofReal_le_ofReal ((min_le_right ..).trans_eq (by rw [topRate, pow_add]; field_simp)))
  refine (mean_mono _ fun x _ => one x).trans ?_
  rw [mean_add, mean_sum]
  refine (add_le_add (sum_le_card_nsmul _ _ _ low) high).trans_eq ?_
  rw [card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring
end One

/-- The bound for exact draws. -/
theorem exact_check (F : Fit G κ ℓ) {D : Draws G} (N : D.Near κ) :
    mean (Subgaussian.pi exact) (fun z => mean D.checks fun s => ind ((keyOf z).Passes s ∧ ¬ GoodRests κ ℓ (keyOf z))) ≤
      .ofReal ((G.ρ.Z + 1) / 2 ^ 130) := by
  let E (k : Key G) (x : Party G × Signers G) (s : G.ρ.Samples) : Prop := G.check (k.rest x.1 x.2) s ∧ ¬ GoodRest (G := G) κ ℓ (k.rest x.1 x.2)
  have union (k : Key G) : mean D.checks (fun s => ind (k.Passes s ∧ ¬ GoodRests κ ℓ k)) ≤ ∑ x ∈ pairs G, mean D.samples fun s => ind (E k x s) := by
    refine (mean_ind_mono _ (E' := fun s : Checks G => ∃ x ∈ pairs G, E k x (s x.1)) fun s _ hs => ?_).trans
      ((mean_ind_exists_le _ _ fun x (s : Checks G) => E k x (s x.1)).trans_eq
        (sum_congr rfl fun x _ => Gauss.mean_each_coord (fun _ => D.samples) x.1 fun s => ind (E k x s)))
    by_contra h
    exact hs.2 fun i hi S hS => not_not.1 fun bad => h ⟨(i, S), mem_filter.2 ⟨mem_univ _, hi, hS⟩, hs.1 i hi S hS, bad⟩
  refine (mean_mono _ fun z _ => union _).trans ?_
  rw [mean_sum]
  refine (sum_le_card_nsmul _ _ _ fun x hx => one_rest F (fun _ _ => moment F (mem_filter.1 hx).2.2) N).trans ?_
  rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right
    (show (#(pairs G) : ℝ) ≤ 2 ^ ℓ by exact_mod_cast card_pairs F) (by positivity)).trans_eq ?_)
  rw [pow_add]; field_simp

theorem renyi_pi {ι β : Type} [Fintype ι] {a : ℝ} (ha : 1 < a) {p p' : ι → PMF β} {r : ℝ≥0∞} (h : ∀ i, renyi a (p i) (p' i) ≤ r) :
    renyi a (Subgaussian.pi p) (Subgaussian.pi p') ≤ r ^ Fintype.card ι := by
  rw [← indep_eq_pi, ← indep_eq_pi]
  exact (renyi_map ha ..).trans (renyi_each_pow ha _ fun _ => h _)
end Check
open Check

theorem restCheck : RestCheck := by
  intro G κ ℓ F D N
  let drawn : Entry G → PMF Pair := Sum.elim (fun _ => sure D.piece) fun X => sure (D.noise #X.1)
  have k0 := N.piece.1.1
  have close := renyi_pi (a := 2 ^ 14) (by norm_num) (p := drawn) (p' := exact) (by rintro (U | X); exacts [N.piece.1.2, (N.piece.2 _ X.2).2])
  rw [show D.key = (Subgaussian.pi drawn).map keyOf from keys_eq drawn, mean_map]
  refine (mean_le_renyi (by norm_num) (ne_top_of_le_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) close) fun _ => mean_ind_le_one ..).trans ?_
  rw [goodTerm, ENNReal.ofReal_mul (exp_pos _).le, ← ENNReal.ofReal_rpow_of_pos (by positivity), one_div]
  refine mul_le_mul' ((ENNReal.rpow_le_rpow close (by positivity)).trans ?_) (ENNReal.rpow_le_rpow (exact_check F N) (by norm_num))
  rw [← ENNReal.ofReal_pow (exp_pos _).le, ← exp_nat_mul, ENNReal.ofReal_rpow_of_pos (exp_pos _), ← exp_mul, Fintype.card_sum]
  refine ENNReal.ofReal_le_ofReal (exp_le_exp.2 ?_)
  push_cast
  nlinarith [mul_nonneg (show (0 : ℝ) ≤ Fintype.card (PieceSet G) + Fintype.card (Group G) by positivity) k0]
end RimeCapped.Any
