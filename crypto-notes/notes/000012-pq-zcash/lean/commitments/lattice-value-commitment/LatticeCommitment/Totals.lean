import LatticeCommitment.Bounds
import LatticeCommitment.PadsHiding
import LatticeCommitment.Atomicity
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-! The errors γ, τ₀ and δ at the two parameter sets, and the bounds on hiding and atomicity that result. -/
open Real Finset BigOperators FiniteLaw

set_option exponentiation.threshold 500

namespace LatticeCommitment

instance : Fact ((0 : ℝ) < 7.8) := ⟨by norm_num⟩
instance : Fact ((0 : ℝ) < 10.8) := ⟨by norm_num⟩

theorem exp_neg_le {x d : ℝ} (e : ℕ) (h : e * 0.6931471808 - x ≤ d) (hd : d < 1) : exp (-x) ≤ 1 / (1 - d) / 2 ^ e := by
  have h1 : (2 : ℝ) ^ e = exp (e * log 2) := by rw [exp_nat_mul, exp_log two_pos]
  have h2 : (e : ℝ) * log 2 ≤ e * 0.6931471808 := by gcongr; exact log_two_lt_d9.le
  have h3 := add_one_le_exp (-d)
  rw [le_div_iff₀ (by positivity), h1, ← exp_add, le_div_iff₀ (by linarith)]
  calc _ ≤ exp d * exp (-d) := by gcongr <;> linarith
    _ = 1 := by rw [← exp_add]; simp

theorem η_le {s t : ℝ} (ht : exp (-(π * s ^ 2)) ≤ t) (h1 : t < 1) : η s ≤ 2 * t / (1 - t) := by
  have t0 : 0 ≤ t := (exp_pos _).le.trans ht
  have hs := (hasSum_geometric_of_lt_one t0 h1).mul_left t
  have le : ∀ n : ℕ, exp (-π * s ^ 2 * (n + 1) ^ 2) ≤ t * t ^ n := fun n =>
    calc _ ≤ exp (((n + 1 : ℕ) : ℝ) * -(π * s ^ 2)) := by
          have : 0 ≤ π * s ^ 2 * ((n + 1) * n) := by positivity
          rw [exp_le_exp]; push_cast; linarith
      _ ≤ _ := by rw [exp_nat_mul, ← pow_succ']; gcongr
  have := (Summable.of_nonneg_of_le (fun _ => (exp_pos _).le) le hs.summable).tsum_le_tsum le hs.summable
  rw [hs.tsum_eq] at this
  rw [η, mul_div_assoc, div_eq_mul_inv]; linarith

theorem η_smaller : η (7.8 / √2) ≤ 2.2 / 2 ^ 138 := by
  refine (η_le (t := 1 / (1 - 0.088) / 2 ^ 138) (exp_neg_le 138 ?_ (by norm_num)) (by norm_num)).trans (by norm_num)
  rw [div_pow, sq_sqrt zero_le_two]; have := pi_gt_d6; push_cast; linarith

theorem η_larger : η (10.8 / √2) ≤ 1.632 / 2 ^ 264 := by
  refine (η_le (t := 1 / (1 - -0.226) / 2 ^ 264) (exp_neg_le 264 ?_ (by norm_num)) (by norm_num)).trans (by norm_num)
  rw [div_pow, sq_sqrt zero_le_two]; have := pi_gt_d6; push_cast; linarith

theorem η_smaller' : η 7.8 ≤ 1 / 2 ^ 200 := by
  refine (η_le (t := 1 / (1 - 0) / 2 ^ 250) (exp_neg_le 250 ?_ (by norm_num)) (by norm_num)).trans (by norm_num)
  have := pi_gt_d6; push_cast; linarith

theorem η_larger' : η 10.8 ≤ 1 / 2 ^ 300 := by
  refine (η_le (t := 1 / (1 - 0) / 2 ^ 400) (exp_neg_le 400 ?_ (by norm_num)) (by norm_num)).trans (by norm_num)
  have := pi_gt_d6; push_cast; linarith

/-- 27 / 2^139 is below 2^(-134.2). -/
theorem γ_smaller : γ 7.8 ≤ 27 / 2 ^ 139 := by
  have := η_smaller; have := η_smaller'; unfold γ; linarith

/-- 157 / 2^268 is below 2^(-260.7). -/
theorem γ_larger : γ 10.8 ≤ 157 / 2 ^ 268 := by
  have := η_larger; have := η_larger'; unfold γ; linarith

theorem τ₀_le {σ a : ℝ} (h0 : 0 < σ) (h1 : η σ ≤ 0.01) (h2 : exp (-256 * π / σ ^ 2) ≤ 1 / 64) (h3 : ρ σ 128 ≤ a) :
    τ₀ σ ≤ 6 * a / (σ * 0.99 * (63 / 64)) := by
  have : 0 ≤ a := (exp_pos _).le.trans h3
  have : 0.99 ≤ 1 - η σ := by linarith
  have : 63 / 64 ≤ 1 - exp (-256 * π / σ ^ 2) := by linarith
  unfold τ₀; gcongr

theorem τ₀_smaller : τ₀ 7.8 ≤ 1 / 2 ^ 1220 := by
  have := pi_gt_d6
  refine (τ₀_le (a := 1 / (1 - 0) / 2 ^ 1220) (by norm_num) (η_smaller'.trans (by norm_num)) ?_ ?_).trans ?_
  · rw [neg_mul, neg_div]; exact (exp_neg_le (d := 0) 6 (by norm_num; linarith) (by norm_num)).trans (by norm_num)
  · rw [ρ, neg_mul, neg_div]; exact exp_neg_le 1220 (by norm_num; linarith) (by norm_num)
  · rw [← mul_div_assoc, div_right_comm]; gcongr; norm_num

theorem τ₀_larger : τ₀ 10.8 ≤ 1 / 2 ^ 637 := by
  have := pi_gt_d6
  refine (τ₀_le (a := 1 / (1 - 0.27) / 2 ^ 637) (by norm_num) (η_larger'.trans (by norm_num)) ?_ ?_).trans ?_
  · rw [neg_mul, neg_div]; exact (exp_neg_le (d := 0) 6 (by norm_num; linarith) (by norm_num)).trans (by norm_num)
  · rw [ρ, neg_mul, neg_div]; exact exp_neg_le 637 (by norm_num; linarith) (by norm_num)
  · rw [← mul_div_assoc, div_right_comm]; gcongr; norm_num

/-- In the smaller set, δ(K) ≤ 2^(-133) for all but a fraction 2^(-63) of keys. -/
theorem δ_smaller : prob (fun Kh : Key q₀ 2 173 => ¬ δ (keyMap Kh) 7.8 ≤ 1 / 2 ^ 133) ≤ 1 / 2 ^ 63 := by
  refine (prob_mono fun Kh => mt fun ⟨h1, h2⟩ => ?_).trans leftover_smaller.2
  have : (1 : ℝ) / 2 ^ 3000 ≤ 1 / 2 ^ 140 := by gcongr <;> norm_num
  have := γ_smaller
  show eps1 (hash Kh) + 2 * eps2 (hash Kh) + _ ≤ _
  linarith

/-- In the larger set, δ(K) ≤ 2^(-260) for all but a fraction 2^(-63) of keys. -/
theorem δ_larger : prob (fun Kh : Key q₀ 3 261 => ¬ δ (keyMap Kh) 10.8 ≤ 1 / 2 ^ 260) ≤ 1 / 2 ^ 63 := by
  refine (prob_mono fun Kh => mt fun ⟨h1, h2⟩ => ?_).trans leftover_larger.2
  have : (1 : ℝ) / 2 ^ 3000 ≤ 1 / 2 ^ 270 := by gcongr <;> norm_num
  have := γ_larger
  show eps1 (hash Kh) + 2 * eps2 (hash Kh) + _ ≤ _
  linarith

/-- Samplers exist at both widths, with the errors τ₀ of the table. -/
theorem samplers : (∃ samp, IsSampler 7.8 (τ₀ 7.8) samp) ∧ ∃ samp, IsSampler 10.8 (τ₀ 10.8) samp :=
  ⟨exists_sampler (η_smaller'.trans_lt (by norm_num)), exists_sampler (η_larger'.trans_lt (by norm_num))⟩

/-- In the smaller set, a closer who sees the commitments and the part sum cannot tell 10 - 7 from 1000 - 997. -/
theorem alice_smaller {τ : ℝ} {samp} (hs : IsSampler 7.8 τ samp) (h0 : 0 ≤ τ) :
    prob (fun Kh : Key q₀ 2 173 => ¬ Near (4 * (1 / 2 ^ 133 + τ)) (partLaw (keyMap Kh) ([10, -7].map samp))
      (partLaw (keyMap Kh) ([1000, -997].map samp))) ≤ 1 / 2 ^ 63 := by
  refine (prob_mono fun Kh => mt fun h => ?_).trans δ_smaller
  refine (same_net (keyMap Kh) (vs := [10, -7]) (vs' := [1000, -997]) (η_smaller.trans_lt (by norm_num)) hs h0 (by simp) (by simp) (by simp) (by simp)).mono ?_
  simp only [List.length_cons, List.length_nil]; push_cast; linarith

/-- In the smaller set, h honest commitments cost at most h (2^(-133) + τ), for all but a fraction 2^(-63) of keys. -/
theorem hiding_smaller {τ : ℝ} {samp} (hs : IsSampler 7.8 τ samp) (h0 : 0 ≤ τ) :
    prob (fun Kh : Key q₀ 2 173 => ¬ ∀ κ : ℕ → ℤ → _, (∀ u v, IsConditional (netLaw (keyMap Kh) 7.8 u v) (κ u v)) →
      ∀ (St : Type) (G : Process St _) n s, Near (G.budget s * (1 / 2 ^ 133 + τ))
        (G.run (fun vs => partLaw (keyMap Kh) (vs.map samp)) n s)
        (G.run (fun vs => attach (uniformList _ vs.length) (κ vs.length vs.sum)) n s)) ≤ 1 / 2 ^ 63 :=
  (prob_mono fun Kh => mt fun h κ hκ St G n s =>
    (hiding_parts _ (η_smaller.trans_lt (by norm_num)) hs h0 hκ G n s).mono (by gcongr)).trans δ_smaller

/-- In the larger set, they cost at most h (2^(-260) + τ). -/
theorem hiding_larger {τ : ℝ} {samp} (hs : IsSampler 10.8 τ samp) (h0 : 0 ≤ τ) :
    prob (fun Kh : Key q₀ 3 261 => ¬ ∀ κ : ℕ → ℤ → _, (∀ u v, IsConditional (netLaw (keyMap Kh) 10.8 u v) (κ u v)) →
      ∀ (St : Type) (G : Process St _) n s, Near (G.budget s * (1 / 2 ^ 260 + τ))
        (G.run (fun vs => partLaw (keyMap Kh) (vs.map samp)) n s)
        (G.run (fun vs => attach (uniformList _ vs.length) (κ vs.length vs.sum)) n s)) ≤ 1 / 2 ^ 63 :=
  (prob_mono fun Kh => mt fun h κ hκ St G n s =>
    (hiding_parts _ (η_larger.trans_lt (by norm_num)) hs h0 hκ G n s).mono (by gcongr)).trans δ_larger

/-- A uniform matrix over Z_q with l rows, applied to m random bits. -/
def matrixHash {l m : ℕ} (M : Fin l → Fin m → ZMod q₀) (r : Fin m → Fin 2) (i : Fin l) : ZMod q₀ := ∑ c, M i c * bits r c

theorem matrix_tail {l m b e : ℕ} (h : q₀ ^ l ≤ 2 ^ b) (he : 62 + b + 2 * e ≤ m) :
    prob (fun M : Fin l → Fin m → ZMod q₀ => ¬ eps1 (matrixHash M) ≤ 1 / 2 ^ e) ≤ 1 / 2 ^ 63 := by
  have hc : (Fintype.card (Fin l → ZMod q₀) : ℝ) = q₀ ^ l := by simp
  have hL : (Fintype.card (Fin l → ZMod q₀) : ℝ) = 2 ^ logb 2 ((q₀ : ℝ) ^ l) := by
    rw [hc, rpow_logb two_pos (by norm_num) (by positivity)]
  have hb : logb 2 ((q₀ : ℝ) ^ l) ≤ b := by
    rw [logb_le_iff_le_rpow one_lt_two (by positivity), rpow_natCast]; exact_mod_cast h
  have he' : (62 : ℝ) + b + 2 * e ≤ m := by exact_mod_cast he
  generalize logb 2 ((q₀ : ℝ) ^ l) = L at hL hb
  refine (prob_mono fun M hM => ?_).trans ((eps1_tail (h := matrixHash) (fun r r' hr => by
    rw [hc]; exact (universal_matrix hr).le) hL 64).trans (rpow_le (by norm_num)))
  exact (rpow_le (by rw [Fintype.card_fin]; linarith)).trans_lt (not_le.1 hM)

/-- The commitment of Section H with 47 rows and 2,076 random bits. -/
theorem matrix_47 : prob (fun M : Fin 47 → Fin 2076 → ZMod q₀ => ¬ eps1 (matrixHash M) ≤ 1 / 2 ^ 161) ≤ 1 / 2 ^ 63 :=
  matrix_tail (b := 1691) (by decide +kernel) (by norm_num)

/-- That commitment meets the hypotheses of pads_one_part, whatever the message adds. -/
theorem pads_47 : prob (fun M : Fin 47 → Fin 2076 → ZMod q₀ => ¬ ∀ w, Near (1 / 2 ^ 161)
    ((PMF.uniformOfFintype _).map fun r => matrixHash M r + w) (PMF.uniformOfFintype _)) ≤ 1 / 2 ^ 63 :=
  (prob_mono fun M => mt fun h w => (Pads.shifted_hash_near _ w).mono h).trans matrix_47

variable {P : Type*} {h : ℕ}

theorem atomicity_smaller (Kh : Key q₀ 2 173) (𝒜 : _ → Strategy (Fin h) P (Pos 173)) :
    prob (fun r => (play (keyMap Kh) 𝒜 r).Breaks (keyMap Kh) 7 r) ≤ h * (1 / 2 ^ 6000 + 1 / 2 ^ 166) := by
  refine (atomicity _ card_out_eq 7 𝒜).trans ?_
  rw [show Fintype.card (Pos 173) = 11072 by simp]
  gcongr
  exacts [rpow_le (by have := L_smaller; push_cast; linarith), g_smaller]

theorem atomicity_larger (Kh : Key q₀ 3 261) (𝒜 : _ → Strategy (Fin h) P (Pos 261)) :
    prob (fun r => (play (keyMap Kh) 𝒜 r).Breaks (keyMap Kh) 15 r) ≤ h * (1 / 2 ^ 6000 + 1 / 2 ^ 298) := by
  refine (atomicity _ card_out_eq 15 𝒜).trans ?_
  rw [show Fintype.card (Pos 261) = 16704 by simp]
  gcongr
  exacts [rpow_le (by have := L_larger; push_cast; linarith), g_larger]

/-- In the narrow set, a closer of unbounded time splits a shown part of two, except with probability 2^(-1790) over the
key and the randomness. -/
theorem narrow_splits : prob (fun x : Key q₀ 2 79 × (Pos 79 → Fin 2) × (Pos 79 → Fin 2) =>
    ¬ (play (keyMap x.1) (splitter (keyMap x.1)) ![x.2.1, x.2.2]).Breaks (keyMap x.1) 7 ![x.2.1, x.2.2]) ≤ 1 / 2 ^ 1790 := by
  have := splitter_wins (keyMap : Key q₀ 2 79 → _) (hash_universal (by norm_num)) (N := 7) (by norm_num)
  exact this.trans narrow_count

#print axioms γ_smaller
#print axioms γ_larger
#print axioms τ₀_smaller
#print axioms τ₀_larger
#print axioms δ_smaller
#print axioms δ_larger
#print axioms samplers
#print axioms alice_smaller
#print axioms hiding_smaller
#print axioms hiding_larger
#print axioms matrix_47
#print axioms pads_47
#print axioms narrow_splits
#print axioms atomicity_smaller
#print axioms atomicity_larger
end LatticeCommitment
