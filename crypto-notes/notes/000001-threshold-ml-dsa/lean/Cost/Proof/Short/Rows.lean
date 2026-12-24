import Cost.Proof.Short.Top
import Cost.Proof.Short.CodeRounded
/-! # The rows -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Short
open Classical Common ShortLived Val Cost.Mldsa Cost.Ladder Finset Function
open Data (code)
variable {c : Code}

theorem computes_of {α β : Type} [Data α] [Data β] {O : Oracles} {f : α → β} {n t z : ℕ} (h : ∀ x, Ev O.library (code x) (f x) (sized z) c n)
    (e : n ≤ t) (e' : z ≤ 2 ^ 16) : Computes O c f t := fun x => let ⟨_, k, a, b, d⟩ := (h x).out; ⟨b.1 ▸ b.2.trans e', k, d.trans e, b.1 ▸ a⟩
theorem spread_le {l : List ℕ} {lo hi : ℕ} (h : 25 * lo ^ 2 ≤ 4096 * Draw.norm2 l ∧ 4096 * Draw.norm2 l ≤ 25 * hi ^ 2) :
    (lo : ℝ) ≤ Draw.spread l ∧ Draw.spread l ≤ hi := by
  have p : 0 ≤ Draw.spread l := by unfold Draw.spread; positivity
  have e := Draw.spread_sq l
  obtain ⟨a, b⟩ := h
  have a : (25 * lo ^ 2 : ℝ) ≤ 4096 * Draw.norm2 l := by exact_mod_cast a
  have b : (4096 * Draw.norm2 l : ℝ) ≤ 25 * hi ^ 2 := by exact_mod_cast b
  exact ⟨abs_le_abs_of_sq (by linarith) p, abs_le_abs_of_sq (by linarith) (Nat.cast_nonneg _)⟩
where abs_le_abs_of_sq {x y : ℝ} (h : x ^ 2 ≤ y ^ 2) (hy : 0 ≤ y) : x ≤ y := le_of_sq_le_sq h hy
theorem rows_small : ∀ r ∈ rows, r.b ≤ 16 ∧ |r.R| < 2 ^ 18 ∧ r.B ≤ 2 ^ 20 ∧ r.cap ≤ 4640 ∧
    (25 * 0 ^ 2 ≤ 4096 * Draw.norm2 r.s1 ∧ 4096 * Draw.norm2 r.s1 ≤ 25 * 128 ^ 2) ∧ (25 * 0 ^ 2 ≤ 4096 * Draw.norm2 r.s2 ∧ 4096 * Draw.norm2 r.s2 ≤ 25 * 128 ^ 2) ∧
    (25 * 800 ^ 2 ≤ 4096 * Draw.norm2 r.y1 ∧ 4096 * Draw.norm2 r.y1 ≤ 25 * 16384 ^ 2) ∧
    (25 * 800 ^ 2 ≤ 4096 * Draw.norm2 r.y2 ∧ 4096 * Draw.norm2 r.y2 ≤ 25 * 16384 ^ 2) := by decide +kernel
theorem row_sizes {r : Row} (hr : r ∈ rows) {cap : ℕ} (h : cap ≤ r.cap) : Sizes r.widths r.B cap := by
  obtain ⟨-, -, hB, hc, s1, s2, y1, y2⟩ := rows_small r hr
  obtain ⟨-, p1, p2, -⟩ := rowsFit r hr cap
  have a := (spread_le s1).2; have b := (spread_le s2).2; have c := spread_le y1; have d := spread_le y2
  exact ⟨by exact_mod_cast a, by exact_mod_cast b, by exact_mod_cast c.1, c.2.trans (by norm_num), by exact_mod_cast d.1, d.2.trans (by norm_num),
    le_trans (by norm_num) p1, p2, hB, by omega⟩
theorem atRows_of (h : OneSigner) : AtRows := fun r hr cap hc => by
  obtain ⟨hb, hR, -, few, -⟩ := rows_small r hr
  obtain ⟨M₁, M₂, s₁, s₂, H⟩ := h r.widths r.B cap (enc_made hb).code (Short.point_made hb hR).code (row_sizes hr hc)
  have := Sized.out (c := (enc_made hb).code); have := Sized.out (c := (Short.point_made hb hR).code)
  refine ⟨M₁, M₂, by omega, by omega, fun O A n w u m hA => ?_⟩
  obtain ⟨a, b, d⟩ := H O (r.signer cap) _ _ (2 ^ 29) rfl rfl (rowsFit r hr cap).1 (computes_of ((enc_made hb).spec _) (by norm_num) (by norm_num))
    (computes_of ((Short.point_made hb hR).spec _) (by norm_num) (by norm_num)) A n w u m hA
  refine ⟨a, b, fun ν v hv => d ν v _ hv ?_⟩
  · have : ((1 : ℝ) + 1 / 2 ^ 77) ^ (cap + 1) ≤ Real.exp (4641 / 2 ^ 77) := by
      refine (pow_le_pow_left₀ (by positivity) ((add_comm _ _).trans_le (Real.add_one_le_exp _)) _).trans ?_
      rw [← Real.exp_nat_mul]
      have : ((cap + 1 : ℕ) : ℝ) ≤ 4641 := by exact_mod_cast (by omega : cap + 1 ≤ 4641)
      exact Real.exp_le_exp.2 (by rw [mul_one_div]; gcongr)
    have e := Real.exp_bound_div_one_sub_of_interval (x := 4641 / 2 ^ 77) (by positivity) (by norm_num)
    have f : 1 / (1 - (4641 : ℝ) / 2 ^ 77) ≤ 1.0003 := by rw [div_le_iff₀ (by norm_num)]; norm_num
    linarith
end Cost.Short
