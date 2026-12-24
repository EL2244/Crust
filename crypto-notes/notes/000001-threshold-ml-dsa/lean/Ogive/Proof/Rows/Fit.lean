import Ogive.Proof.Plan.Fit
/-! # The rows meet the conditions of Theorem 1, and the bits lost -/
namespace Ogive.Ints
open Real
open Three (Line)

/-- The plain conditions on a line, and the bits lost with a bound on the logarithm of 2. -/
def plainOk (r : Line) (Ω : ℕ) : Bool :=
  r.ρ.g ≤ 4 && 2 ^ r.ρ.g * r.ρ.a < 2 ^ r.ρ.bits && 2 * 1183 ^ 2 ≤ r.ρ.V && 2 ≤ r.α &&
  -((2 ^ r.ρ.g * r.ρ.a : ℕ) : ℤ) ≤ r.low && r.high ≤ (2 ^ r.ρ.bits - 1 - 2 ^ r.ρ.g * r.ρ.a : ℕ) &&
  1500 * r.ρ.V < 1183 ^ 2 * r.ρ.bnd ^ 2 && r.ρ.bnd < 1400 &&
  204 / r.α + 1 / r.α * (1.2221 * Ω / 64 / 0.6931471803) + 0.033 ≤ ((r.lost + 0.5) / 100 : ℚ)
theorem plain : lines.all (fun x => plainOk x.1 x.2.omega) = true := by decide +kernel
theorem mem_lines {r : Line} (h : r ∈ Three.rows ++ Three.wider) : ∃ t, (r, t) ∈ lines := by
  have e : lines.map Prod.fst = Three.rows ++ Three.wider := List.map_fst_zip (by decide +kernel)
  obtain ⟨x, m, rfl⟩ := List.mem_map.1 (e ▸ h)
  exact ⟨x.2, m⟩
theorem pad_le : Row.D₂ ^ 2 ≤ 1500 / 10 ^ 8 := by
  have a := log_two_lt_d9
  have b := log_two_gt_d9
  rw [Row.D₂, mul_pow, sq_sqrt (by positivity), div_pow]
  have : log 2 ^ 2 ≤ 0.481 := by nlinarith
  calc _ ≤ (2 ^ 31 * (1 + 2 ^ 28 + 2 ^ 56 + 2 ^ 84)) * (0.481 / (2 ^ 65) ^ 2 : ℝ) := by gcongr
    _ ≤ _ := by norm_num
theorem toFit : ToFit := fun figures gridded => by
  have all (r) (h : r ∈ Three.rows ++ Three.wider) : ∃ Ω, Figures r Ω ∧ plainOk r Ω = true :=
    let ⟨t, m⟩ := mem_lines h; ⟨t.omega, figures _ m, List.all_eq_true.1 plain (r, t) m⟩
  constructor
  · intro r h
    obtain ⟨Ω, f, p⟩ := all r h
    simp only [plainOk, Bool.and_eq_true, decide_eq_true_eq] at p
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨p1, p2⟩, p3⟩, p4⟩, p5⟩, p6⟩, p7⟩, p8⟩, -⟩ := p
    refine ⟨⟨p1, p2, p3, by show (2 : ℝ) ≤ r.α; exact_mod_cast p4⟩, ⟨p5, p6, f.range⟩, f.tails, pad_le.trans_lt ?_, f.weights, f.rates, ?_, ?_⟩
    · have v : (0 : ℝ) < r.ρ.V := by exact_mod_cast (by omega : 0 < r.ρ.V)
      have : (1500 : ℝ) * r.ρ.V < 1183 ^ 2 * r.ρ.bnd ^ 2 := by exact_mod_cast p7
      rw [Row.ζ, Row.B, div_pow, div_mul_div_comm, div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    · have : (r.ρ.bnd : ℝ) < 1400 := by exact_mod_cast p8
      rw [Row.B, div_lt_iff₀ (by positivity)]; linarith
    · rcases List.mem_append.1 h with h | h
      · exact gridded _ (List.mem_append_left _ (List.mem_map_of_mem h))
      · exact .inl ((by decide +kernel : ∀ r ∈ Three.wider, r.ρ.L = 0) r h)
  · intro r h
    obtain ⟨Ω, f, p⟩ := all r h
    simp only [plainOk, Bool.and_eq_true, decide_eq_true_eq] at p
    have p' : 204 / r.α + 1 / r.α * (1.2221 * Ω / 64 / 0.6931471803) + 0.033 ≤ ((r.lost + 0.5) / 100 : ℝ) := by
      have := (Rat.cast_le (K := ℝ)).2 p.2
      push_cast at this; exact this
    have o := f.omega
    have o0 : 0 < r.ρ.omega r.α r.cut := lt_trans (by positivity) f.weights.2
    generalize r.ρ.omega r.α r.cut = w at o o0 ⊢
    have l : 2 ^ 70 * logb 2 (1 + 1.21 * (1.01 * w)) ≤ 1.2221 * Ω / 64 / 0.6931471803 := by
      have a := log_le_sub_one_of_pos (show 0 < 1 + 1.21 * (1.01 * w) by positivity)
      rw [logb, ← mul_div_assoc]
      exact div_le_div₀ (by positivity) (by rw [le_div_iff₀ (by positivity)] at o; nlinarith) (by norm_num) log_two_gt_d9.le
    have := mul_le_mul_of_nonneg_left l (show (0 : ℝ) ≤ 1 / r.α by positivity)
    calc _ = 204 / r.α + 1 / r.α * (2 ^ 70 * logb 2 (1 + 1.21 * (1.01 * w))) + 0.033 := by ring
      _ ≤ _ := by linarith only [this, p']
end Ogive.Ints
