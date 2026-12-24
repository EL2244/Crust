import Ml87.Pingo.Rate.Proof.Base.Rate.Count
import Ml87.Pingo.Rate.Proof.Base.Rate.Pairs
-- A copy of `Pingo.Rate.Proof.Ramp`, cut to what is used here.
/-! # A rest on a ramp is a weighted sum of Gaussian pairs, up to its rounding -/
noncomputable section
namespace Pingo.Rate
open Classical Finset Real Common Common.Spectrum Coin Ramp
open scoped ENNReal

/-- The weight that a rest keeps on a piece with `k` holders in the active set. -/
def keep (K : Ramp) (g k : ℕ) : ℚ :=
  1 / k - ∑ a ∈ range K.s, (k - 1).choose a * (g - k).choose (K.s - 1 - a) * ((K.beta.getD a 0 : ℕ) / 2 ^ 20 : ℚ)
/-- The sums of the squared weights on pieces and on noises. -/
def onPieces (K : Ramp) (ρ : Row) : ℚ := ∑ a ∈ range (holders ρ),
  (ρ.active - 1).choose a * (ρ.N - ρ.active).choose (holders ρ - 1 - a) * (keep K (holders ρ) (a + 1) / 1024) ^ 2
def onNoises (K : Ramp) (ρ : Row) : ℚ := ∑ a ∈ range K.s,
  (ρ.active - 1).choose a * (ρ.N - ρ.active).choose (K.s - 1 - a) * ((K.beta.getD a 0 : ℕ) / 2 ^ 30 : ℚ) ^ 2

variable {ρ : Row} {K : Ramp} {i : Fin ρ.N} {A : Finset (Fin ρ.N)}
variable (K i A) in
/-- The weight of an estimate. -/
def onEst (G : Sets ρ.N K.s) : ℝ := if i ∈ G.1 then -((K.beta.getD (#(G.1 ∩ A) - 1) 0 : ℕ) / 2 ^ 30) else 0
variable (K i A) in
/-- The weight of a piece. -/
def onPiece (V : Sets ρ.N (ρ.active - 1)) : ℝ :=
  (if i ∉ V.1 then 1 / (#(A \ V.1) * 1024 : ℝ) else 0) + ∑ G with Disjoint V.1 G.1, onEst K i A G
variable (i A) in
/-- The rest before its rounding. -/
def unrounded (d : K.Draw ρ) (c : Place) : ℝ :=
  ∑ V, (if i ∉ V.1 then 1 / (#(A \ V.1) * 1024 : ℝ) else 0) * coeffAt c (d.piece V) + ∑ G, onEst K i A G * coeffAt c (d.est G)

theorem sum_onEst (hi : i ∈ A) (hA : #A = ρ.active) (hs : 0 < K.s) : ∑ G, onEst K i A G ^ 2 = onNoises K ρ := by
  have := sum_holding (mem_univ i) hi hs fun a => ((K.beta.getD a 0 : ℕ) / 2 ^ 30 : ℝ) ^ 2
  rw [univ_inter, ← compl_eq_univ_sdiff, card_compl, Fintype.card_fin, hA, sum_filter] at this
  unfold onNoises; push_cast
  rw [← this]
  exact sum_congr rfl fun G _ => by simp [onEst]

theorem sum_onPiece (hi : i ∈ A) (hA : #A = ρ.active) (hs : 0 < K.s) : ∑ V, onPiece K i A V ^ 2 = onPieces K ρ := by
  have a0 : 0 < ρ.active := hA ▸ card_pos.2 ⟨i, hi⟩
  have aN : ρ.active ≤ ρ.N := hA ▸ (card_le_univ A).trans_eq (Fintype.card_fin _)
  have := sum_holding (mem_univ i) hi (show 0 < holders ρ from Nat.succ_pos _) fun a => ((keep K (holders ρ) (a + 1) : ℝ) / 1024) ^ 2
  rw [univ_inter, ← compl_eq_univ_sdiff, card_compl, Fintype.card_fin, hA, sum_filter] at this
  unfold onPieces; push_cast
  rw [← this]
  have c1 (V : Sets ρ.N (ρ.active - 1)) : #V.1ᶜ = holders ρ := by rw [card_compl, Fintype.card_fin, V.2, holders]; omega
  refine sum_bij' (fun V _ => ⟨V.1ᶜ, c1 V⟩) (fun H _ => ⟨H.1ᶜ, by rw [card_compl, Fintype.card_fin, H.2, holders]; omega⟩)
    (fun _ _ => mem_univ _) (fun _ _ => mem_univ _) (fun _ _ => Subtype.ext (compl_compl _)) (fun _ _ => Subtype.ext (compl_compl _))
    fun V _ => ?_
  by_cases h : i ∈ V.1
  · rw [if_neg (by simp [h]), onPiece, if_neg (not_not.2 h), sum_eq_zero (f := onEst K i A) fun G hG =>
      if_neg fun hG' => disjoint_left.1 (mem_filter.1 hG).2 h hG']
    simp
  · have e : V.1ᶜ ∩ A = A \ V.1 := by ext; simp [and_comm]
    have k0 : 0 < #(A \ V.1) := card_pos.2 ⟨i, mem_sdiff.2 ⟨hi, h⟩⟩
    have c2 := card_inter_add_card_sdiff V.1ᶜ A
    have := sum_holding (mem_compl.2 h) hi hs fun a => ((K.beta.getD a 0 : ℕ) / 2 ^ 20 : ℝ)
    rw [show #(V.1ᶜ \ A) = holders ρ - #(V.1ᶜ ∩ A) by rw [← c1 V]; omega, e] at this
    rw [if_pos (by simp [h]), onPiece, if_pos h, e, Nat.sub_add_cancel k0, keep]
    push_cast
    rw [← this, sub_div, div_div, sum_div, sub_eq_add_neg, ← sum_neg_distrib, sum_filter, sum_filter]
    congr 2
    refine sum_congr rfl fun G _ => ?_
    simp only [onEst, subset_compl_iff_disjoint_left]
    by_cases h1 : i ∈ G.1 <;> by_cases h2 : Disjoint V.1 G.1 <;> simp [h1, h2]
    ring

theorem tilt_ramp (hi : i ∈ A) (hA : #A = ρ.active) (hs : 0 < K.s) (big : 18 ≤ K.piece.1 ∧ 18 ≤ K.piece.2 ∧ 18 ≤ K.noise.1 ∧ 18 ≤ K.noise.2)
    {μ : Place → ℝ} (hμ : ∀ c, 0 ≤ μ c ∧ 2 * μ c * byPart ((onPieces K ρ * K.piece.1 + onNoises K ρ * K.noise.1 : ℚ) : ℝ)
      (onPieces K ρ * K.piece.2 + onNoises K ρ * K.noise.2 : ℚ) c ≤ 1) :
    Tilt (K.draw ρ) (unrounded i A) (byPart (onPieces K ρ * K.piece.1 + onNoises K ρ * K.noise.1 : ℚ)
      (onPieces K ρ * K.piece.2 + onNoises K ρ * K.noise.2 : ℚ)) μ
      (.ofReal (1 + Gauss.delta 3) ^ (3840 * (Fintype.card (Sets ρ.N K.s) + Fintype.card (Sets ρ.N (ρ.active - 1))))) := by
  have e : (byPart (onPieces K ρ * K.piece.1 + onNoises K ρ * K.noise.1 : ℚ) (onPieces K ρ * K.piece.2 + onNoises K ρ * K.noise.2 : ℚ) :
      Place → ℝ) = (fun c => (∑ G, onEst K i A G ^ 2) * byPart (K.noise.1 : ℝ) K.noise.2 c) +
        fun c => (∑ V, onPiece K i A V ^ 2) * byPart (K.piece.1 : ℝ) K.piece.2 c := funext fun c => by
    rw [sum_onEst hi hA hs, sum_onPiece hi hA hs, Pi.add_apply]; unfold byPart; split_ifs <;> push_cast <;> ring
  have p (x : ℕ × ℕ) (c : Place) : (0 : ℝ) ≤ byPart (x.1 : ℝ) x.2 c := by unfold byPart; split_ifs <;> positivity
  have n0 (c) : 0 ≤ (∑ G, onEst K i A G ^ 2) * byPart (K.noise.1 : ℝ) K.noise.2 c := mul_nonneg (by positivity) (p _ c)
  have p0 (c) : 0 ≤ (∑ V, onPiece K i A V ^ 2) * byPart (K.piece.1 : ℝ) K.piece.2 c := mul_nonneg (by positivity) (p _ c)
  rw [e] at hμ ⊢
  rw [mul_add, pow_add]
  refine Tilt.bind (ψ := fun s c => ∑ V, onPiece K i A V * coeffAt c (s V)) n0 p0 (fun c => (hμ c).1) (fun s => ?_) ?_
  · refine (Tilt.map (g := fun e => (⟨s, e⟩ : K.Draw ρ))).2 ?_
    convert tilt_wide (onEst K i A) big.2.2.1 big.2.2.2 (fun G => ∑ V with Disjoint V.1 G.1, s V) fun c => ⟨(hμ c).1, by
      have := (hμ c).2; have := mul_nonneg (hμ c).1 (p0 c); rw [Pi.add_apply] at *; linarith⟩ using 3 with G y c
    · convert rfl
    simp only [unrounded, onPiece, add_mul, sum_add_distrib, map_sub, map_sum, Int.cast_sub, Int.cast_sum, mul_sub, sum_sub_distrib,
      sum_mul, mul_sum, add_sub_add_left_eq_sub, sub_right_inj, sum_filter]
    rw [sum_comm]
    exact sum_congr rfl fun G _ => sum_congr rfl fun V _ => by split_ifs <;> simp
  · have := tilt_wide (onPiece K i A) big.1 big.2.1 0 (μ := fun c => μ c / (1 + 2 * μ c *
      ((∑ G, onEst K i A G ^ 2) * byPart (K.noise.1 : ℝ) K.noise.2 c))) fun c => by
        have a := (hμ c).1; have b := (hμ c).2; have n := mul_nonneg a (n0 c)
        rw [Pi.add_apply] at b
        refine ⟨div_nonneg a (by linarith), le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (div_le_self a (by linarith)) zero_le_two) (p0 c)) (by linarith)⟩
    simpa using this

/-- The rest lies on the grid, within half a step of its value before rounding. -/
theorem rest_near (hi : i ∈ A) (hA : #A = ρ.active) (shape : Shape) (d : K.Draw ρ) (p : Fin 15) (k : Fin 256) :
    (∃ n : ℤ, (1024 * scale ρ : ℕ) * (d.part shape i A).rest p k = n) ∧
    |(d.part shape i A).rest p k - unrounded i A d (p, k)| ≤ (1 / (2048 * scale ρ) : ℚ) := by
  have L0 : 0 < scale ρ := Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.2 fun x hx => by have := (mem_Icc.1 hx).1; simp; omega)
  have L : (0 : ℝ) < scale ρ := by exact_mod_cast L0
  set cut := Pieces.coeff (∑ G with i ∈ G.1, K.beta.getD (#(G.1 ∩ A) - 1) 0 • d.est G) p k with hcut
  set m := (scale ρ * cut + 2 ^ 19) / 2 ^ 20 with hm
  have e : (d.part shape i A).rest p k = (∑ V with i ∉ V.1, (Pieces.coeff (d.piece V) p k : ℝ) / #(A \ V.1) - m / scale ρ) / 1024 := rfl
  rw [e]
  constructor
  · refine ⟨∑ V with i ∉ V.1, Pieces.coeff (d.piece V) p k * (scale ρ / #(A \ V.1) : ℕ) - m, ?_⟩
    push_cast
    rw [show (1024 * scale ρ : ℝ) * ((∑ V with i ∉ V.1, (Pieces.coeff (d.piece V) p k : ℝ) / #(A \ V.1) - m / scale ρ) / 1024) =
      scale ρ * ∑ V with i ∉ V.1, (Pieces.coeff (d.piece V) p k : ℝ) / #(A \ V.1) - m by field_simp, mul_sum]
    congr 1
    refine sum_congr rfl fun V hV => ?_
    have k0 : 0 < #(A \ V.1) := card_pos.2 ⟨i, mem_sdiff.2 ⟨hi, (mem_filter.1 hV).2⟩⟩
    have k1 : #(A \ V.1) ≤ holders ρ := (card_le_card (show _ ⊆ V.1ᶜ from fun x hx => mem_compl.2 (mem_sdiff.1 hx).2)).trans (by
      rw [card_compl, Fintype.card_fin, V.2, holders]; omega)
    have dv : #(A \ V.1) ∣ scale ρ := dvd_lcm (f := id) (mem_Icc.2 ⟨k0, le_min k1 ((card_le_card sdiff_subset).trans hA.le)⟩)
    rw [← Int.natCast_div, Int.cast_natCast, Nat.cast_div dv (by positivity)]; ring
  · have u : unrounded i A d (p, k) = (∑ V with i ∉ V.1, (Pieces.coeff (d.piece V) p k : ℝ) / #(A \ V.1) - cut / 2 ^ 20) / 1024 := by
      rw [hcut, show Pieces.coeff _ p k = coeffAt (p, k) _ from rfl, map_sum, unrounded, sub_div, sum_div, sum_filter, Int.cast_sum,
        sum_div, sum_div, sum_filter, sub_eq_add_neg, ← sum_neg_distrib]
      refine congrArg₂ (· + ·) (sum_congr rfl fun V _ => ?_) (sum_congr rfl fun G _ => ?_)
      · split_ifs
        · rw [zero_mul]
        · rw [div_div, one_div_mul_eq_div]; rfl
      · unfold onEst; split_ifs
        · rw [map_nsmul, nsmul_eq_mul]; push_cast; ring
        · simp
    have b : (2 : ℝ) ^ 20 * m ≤ scale ρ * cut + 2 ^ 19 ∧ (scale ρ * cut : ℝ) ≤ 2 ^ 20 * m + 2 ^ 19 := by
      exact_mod_cast (by omega : 2 ^ 20 * m ≤ scale ρ * cut + 2 ^ 19 ∧ scale ρ * cut ≤ 2 ^ 20 * m + 2 ^ 19)
    rw [u, ← sub_div, sub_sub_sub_cancel_left, show ((cut : ℝ) / 2 ^ 20 - m / scale ρ) / 1024 =
      (scale ρ * cut - 2 ^ 20 * m) / 2 ^ 19 * (1 / (2048 * scale ρ)) by field_simp; ring, abs_mul]
    push_cast
    rw [abs_of_pos (a := 1 / (2048 * (scale ρ : ℝ))) (by positivity)]
    refine mul_le_of_le_one_left (by positivity) ?_
    rw [abs_div, abs_of_pos (a := (2 : ℝ) ^ 19) (by positivity), div_le_one (by positivity), abs_le]
    constructor <;> linarith [b.1, b.2]
end Pingo.Rate
