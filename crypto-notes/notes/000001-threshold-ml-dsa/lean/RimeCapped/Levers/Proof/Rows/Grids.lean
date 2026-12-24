import RimeCapped.Levers.Proof.Rows.Plan
/-! # The normalisers of the three grids -/
namespace RimeCapped.Levers.Rows
open Real Finset Common Common.Gauss Num RimeCapped.Rows

/-- One coarse grid of L steps to a cell, at the variance v = 2^40/b, with the constant c and the bound s at the variance v' that the simulator uses. -/
def GridOk (L c : ℕ) (v v' s x : ℚ) : Prop := let d := 523776 / L
  0 < c ∧ 0 < d ∧ d ∣ 8380416 ∧ 16 * L * d = 8380416 ∧ 0 < v ∧ wave d v < 1 ∧ 0 < v' ∧ wave d v' < 1 ∧
    lattice d v / d * invUp c v ≤ 1 ∧ x ≤ 16 * L / 8380417 * invDown c v ∧ lattice d v' ≤ s ∧ 0 < s ∧ x * s ≤ 8380416 / 8380417
instance (L c : ℕ) (v v' s x : ℚ) : Decidable (GridOk L c v v' s x) := by unfold GridOk; infer_instance
theorem GridOk.sound {L c : ℕ} {v v' s x : ℚ} (h : GridOk L c v v' s x) : let N : ℝ := 2 ^ 64 / (c * √(2 * π * v)); let N' : ℝ := s / (523776 / L : ℕ)
    ((∀ a, normaliser (523776 / L) v a ≤ N) ∧ x ≤ 16 * L / (q * N)) ∧ (∀ a, normaliser (523776 / L) v' a ≤ N') ∧ x ≤ 16 * L / (q * N') := by
  obtain ⟨c0, d0, dv, dL, v0, w, v0', w', h1, h2, h3, s0, h4⟩ := h
  have qq : ((q : ℕ) : ℝ) = 8380417 := by norm_num [q]
  have d0' : (0 : ℝ) < (523776 / L : ℕ) := by exact_mod_cast d0
  have dL' : (16 * L * (523776 / L : ℕ) : ℝ) = 8380416 := by exact_mod_cast dL
  generalize 523776 / L = d at *
  have v1 : (0 : ℝ) < v := by exact_mod_cast v0
  have c1 : (0 : ℝ) < c := by exact_mod_cast c0
  have s1 : (0 : ℝ) < s := by exact_mod_cast s0
  have a := le_invUp c v0; have b := invDown_le c v0
  have p : 0 < c * √(2 * π * v) / 2 ^ 64 := by positivity
  have h1' := (Rat.cast_le (K := ℝ)).2 h1; have h2' := (Rat.cast_le (K := ℝ)).2 h2
  have h3' := (Rat.cast_le (K := ℝ)).2 h3; have h4' := (Rat.cast_le (K := ℝ)).2 h4
  push_cast at h1' h2' h4'
  intro N N'
  have eN : N = (c * √(2 * π * v) / 2 ^ 64)⁻¹ := (inv_div _ _).symm
  rw [qq, eN]
  generalize (c * √(2 * π * v) / 2 ^ 64 : ℝ) = y at a b p
  refine ⟨⟨fun a' => ?_, ?_⟩, fun a' => (normaliser_le_lattice d0 dv v0' w' a').trans (div_le_div_of_nonneg_right h3' d0'.le), ?_⟩
  · have n := normaliser_le_lattice d0 dv v0 w a'
    have n0 := normaliser_nonneg d v a'
    rw [← one_div, le_div_iff₀ p]
    exact (mul_le_mul n a p.le (n0.trans n)).trans h1'
  · rw [← div_div, div_inv_eq_mul]
    exact h2'.trans (mul_le_mul_of_nonneg_left b (by positivity))
  · show _ ≤ 16 * (L : ℝ) / (8380417 * (s / d))
    rw [← mul_div_assoc, div_div_eq_mul_div, dL', ← div_div, le_div_iff₀ s1]; exact h4'

def lowered (r : Ints) (b : ℕ) : ℚ := 2 ^ 40 / b - 1 / 4 * (2 ^ 40 / r.bB)
theorem coarse_ok : ∀ r ∈ rows, GridOk r.L r.cA (2 ^ 40 / r.bA) (lowered r r.bA) 1.00201 0.99799 ∧
    GridOk r.L0 r.cW (2 ^ 40 / r.bW) (lowered r r.bW) 1.00044 0.99955 := by decide +kernel
theorem kept_often {x y : ℝ} (h : ((0.99799 : ℚ) : ℝ) ≤ x) (h' : ((0.99955 : ℚ) : ℝ) ≤ y) : 0.06 ≤ x ^ 1280 * y ^ 256 := by
  have a : (6 / 100 : ℚ) ≤ 0.99799 ^ 1280 * 0.99955 ^ 256 := by decide +kernel
  have b := (Rat.cast_le (K := ℝ)).2 a
  rw [Rat.cast_mul, Rat.cast_pow, Rat.cast_pow] at b
  have x0 : (0 : ℝ) ≤ ((0.99799 : ℚ) : ℝ) := by norm_num
  have y0 : (0 : ℝ) ≤ ((0.99955 : ℚ) : ℝ) := by norm_num
  exact le_trans (by norm_num) (b.trans (by gcongr))

theorem coarse : Coarse := by
  intro r hr t ρ x hx
  obtain ⟨-, -, L1, L0, -⟩ := counts_pos r hr
  obtain ⟨A, A'⟩ := (coarse_ok r hr).1.sound
  obtain ⟨W, W'⟩ := (coarse_ok r hr).2.sound
  have eL (p) : (ρ.Ls p : ℕ) = ρ.byRow r.L r.L0 p := by
    unfold Row.Ls Row.byRow; split_ifs; exacts [PNat.toPNat'_coe L1, PNat.toPNat'_coe L0]
  have key {e : ℝ} {vA vW : ℚ} {NA NW : ℝ} (eA : ρ.VA - e * ρ.VB = vA) (eW : ρ.VW - e * ρ.VB = vW)
      (hA : (∀ a, normaliser (523776 / r.L) vA a ≤ NA) ∧ ((0.99799 : ℚ) : ℝ) ≤ 16 * r.L / (q * NA))
      (hW : (∀ a, normaliser (523776 / r.L0) vW a ≤ NW) ∧ ((0.99955 : ℚ) : ℝ) ≤ 16 * r.L0 / (q * NW)) :
      (∀ p a, normaliser (ρ.dA p) (ρ.byRow ρ.VA ρ.VW p - e * ρ.VB) a ≤ ρ.byRow NA NW p) ∧ 0.06 ≤ ∏ p, 16 * ρ.Ls p / (q * ρ.byRow NA NW p) := by
    refine ⟨fun p a => ?_, (kept_often hA.2 hW.2).trans_eq ((prod_byRow t _ _).symm.trans (prod_congr rfl fun p _ => ?_))⟩
    · rw [Row.dA, eL]; unfold Row.byRow; split_ifs
      exacts [eA ▸ hA.1 a, eW ▸ hW.1 a]
    · rw [eL]; unfold Row.byRow; split_ifs <;> rfl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · have e (b : ℕ) : (2 ^ 40 / b : ℝ) = ((2 ^ 40 / b : ℚ) : ℝ) := by push_cast; rfl
    exact key (vA := 2 ^ 40 / r.bA) (vW := 2 ^ 40 / r.bW) ((by rw [zero_mul, sub_zero] : ρ.VA - 0 * ρ.VB = ρ.VA).trans (e _))
      ((by rw [zero_mul, sub_zero] : ρ.VW - 0 * ρ.VB = ρ.VW).trans (e _)) (by rw [← e] at A ⊢; exact A) (by rw [← e] at W ⊢; exact W)
  · have eA : ((1.00201 : ℚ) : ℝ) = 1.00201 := by norm_num
    have eW : ((1.00044 : ℚ) : ℝ) = 1.00044 := by norm_num
    exact key (vA := lowered r r.bA) (vW := lowered r r.bW) (by unfold lowered; push_cast; rfl) (by unfold lowered; push_cast; rfl)
      (by rw [eA] at A'; exact A') (by rw [eW] at W'; exact W')

def finerVar (r : Ints) (e : ℚ) : ℚ := (1 - e) * (2 ^ 40 / r.bB) * (2 ^ 40 / r.bA - 2 ^ 40 / r.bB) / (2 ^ 40 / r.bA - e * (2 ^ 40 / r.bB))
def baseVar (r : Ints) : ℚ := 2 ^ 40 * (r.bB - r.bA) / r.bB ^ 2
def FineOk (r : Ints) : Prop := let d := 523776 / r.L / r.L'
  0 < r.cB ∧ 0 < d ∧ d ∣ 8380416 ∧ 0 < baseVar r ∧ ∀ e ∈ [0, 1 / 4], 0 < finerVar r e ∧ wave d (finerVar r e) < 1 ∧
    (1 + 1 / 2 ^ 20) * up (lattice d (finerVar r e) / d * invUp r.cB (baseVar r)) ^ (5 * r.m) ≤ 1
instance (r : Ints) : Decidable (FineOk r) := by unfold FineOk; infer_instance
theorem fine_ok : ∀ r ∈ rows, FineOk r := by decide +kernel
theorem fine : Fine := by
  intro r hr t ρ
  obtain ⟨-, -, L0, -, L1⟩ := counts_pos r hr
  obtain ⟨c0, d0, dv, b0, hv⟩ := fine_ok r hr
  have ed : ρ.dB = 523776 / r.L / r.L' := by
    rw [Row.dB, show (ρ.L : ℕ) = r.L from PNat.toPNat'_coe L0, show (ρ.L' : ℕ) = r.L' from PNat.toPNat'_coe L1]
  have ev : ∀ e : ℚ, ρ.fineVar e = finerVar r e := fun e => by unfold finerVar Row.fineVar; push_cast; rfl
  have eN : ρ.NB = (r.cB * √(2 * π * baseVar r) / 2 ^ 64)⁻¹ := by rw [inv_div]; unfold baseVar; push_cast; rfl
  have v0 : (0 : ℝ) < baseVar r := by exact_mod_cast b0
  have c0' : (0 : ℝ) < r.cB := by exact_mod_cast c0
  have a := le_invUp r.cB b0
  have p : 0 < r.cB * √(2 * π * baseVar r) / 2 ^ 64 := by positivity
  rw [ed, eN, show ρ.nR = 5 * r.m from rfl]
  generalize (r.cB * √(2 * π * baseVar r) / 2 ^ 64 : ℝ) = y at a p
  generalize 523776 / r.L / r.L' = d at *
  have key : ∀ e ∈ [(0 : ℚ), 1 / 4], ∀ a', (1 + 1 / 2 ^ 20) * normaliser d (ρ.fineVar e) a' ^ (5 * r.m) ≤ y⁻¹ ^ (5 * r.m) := fun e he a' => by
    obtain ⟨h1, h2, h3⟩ := hv e he
    have n := normaliser_le_lattice d0 dv h1 h2 a'
    have n0 := normaliser_nonneg d (finerVar r e) a'
    have u := (Rat.cast_le (K := ℝ)).2 (le_up (lattice d (finerVar r e) / d * invUp r.cB (baseVar r)))
    have h3' := (Rat.cast_le (K := ℝ)).2 h3
    rw [Rat.cast_mul, Rat.cast_div, Rat.cast_natCast] at u
    rw [Rat.cast_mul, Rat.cast_pow, Rat.cast_add, Rat.cast_div, Rat.cast_pow, Rat.cast_one, Rat.cast_ofNat] at h3'
    rw [ev, inv_pow, ← one_div (y ^ _), le_div_iff₀ (by positivity), mul_assoc, ← mul_pow]
    exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ((mul_le_mul n a p.le (n0.trans n)).trans u) _)
      (by positivity)) h3'
  refine ⟨inv_pos.2 p, fun e he a' => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · simpa using key 0 (by simp) a'
  · have := key (1 / 4) (by simp) a'
    rwa [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at this
end RimeCapped.Levers.Rows
